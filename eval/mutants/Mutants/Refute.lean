module

public import Mutants.Gen
meta import Mutants.Gen

/-!
The driver of `mitos-refute` (#1084): for each mutant case folder, search for an input that makes an
obligation about the resolver false, and write a case folder whose `Refute.lean` states that
counterexample, for `mitos-mutants --cases-dir` to judge. The search itself (`MutantSearch.Search`)
imports the core spec, so this program does not link it: it writes the mutated
`Mitos/Impl/Rules/Index.lean` and `Resolve.lean` as one file, with an import of the search and a `main`,
and runs it with `lean --run`.
A case the search does not cover, or where it finds nothing, becomes a line of the hint list.
-/

@[expose] public section

namespace Mutants.Refute
open System (FilePath)

def usage : String := "usage: mitos-refute [--out <dir>] [--work <dir>] <case-folder>...
  Run from the repository root, after lake --dir eval/mutants build. For each case folder (a mutant
  manifest, hand-written or from mitos-mutants --generate), it applies the edits to
  core/Mitos/Impl/Rules/Index.lean and Resolve.lean and tries small scans in a fixed order (no seed) until an
  obligation about the resolver is false. For a breaks= case it looks for each obligation the case names;
  for a survives= case it stops at the first input where any is false. It writes <out>/<case>/ (default
  .lake/mutants-refute/) with the manifest, breaks= naming the obligations found, and a Refute.lean that
  states the counterexample. It is a hint: judge it with
  mitos-mutants --cases-dir <out> <case>..., where the sandboxed comparator decides.
  A case it does not cover or finds nothing for goes to the hint list, <work>/hints.tsv (default
  .lake/mutants-refute-work/). It first runs the search on the unmutated resolver and stops (exit 2)
  if any obligation is false there. It says which obligations it does not decide: those about impact,
  which take pairs, and the one about open items, since its table has no debt. Exit 0: every case was searched; 2: could not run."

structure Config where
  out   : FilePath := ".lake/mutants-refute"
  work  : FilePath := ".lake/mutants-refute-work"
  cases : List FilePath := []

def parseArgs : List String → Config → Except String Config
  | [], c => .ok c
  | "--out" :: d :: rest, c => parseArgs rest { c with out := d }
  | "--work" :: d :: rest, c => parseArgs rest { c with work := d }
  | a :: rest, c =>
    if a.startsWith "-" then .error s!"unknown option {a}"
    else parseArgs rest { c with cases := c.cases ++ [(a : FilePath)] }

def indexFile : String := "Mitos/Impl/Rules/Index.lean"

def resolveFile : String := "Mitos/Impl/Rules/Resolve.lean"

/-- The implementation files the search covers. The second imports the first. -/
def searchFiles : List String := [indexFile, resolveFile]

def searchImports : List String :=
  ["public import MutantSearch.Search", "meta import MutantSearch.Search"]

def runMain : String :=
  "\ndef main (args : List String) : IO UInt32 :=\n" ++
    "  MutantSearch.run Mitos.Impl.Rules.resolve Mitos.Impl.Rules.edges args\n"

def headerLine (l : String) : Bool :=
  l.isEmpty || l == "module" || l.startsWith "import " || l.startsWith "public import " ||
    l.startsWith "meta import " || l.startsWith "--"

def importLine (l : String) : Bool :=
  l.startsWith "import " || l.startsWith "public import " || l.startsWith "meta import "

/-- The program the search runs: the (mutated) index and resolver as one file, with the imports of the
index and of the search, and a `main` appended. The resolver may import only the index, so nothing that
its header names is lost. -/
def runFile (index resolve : String) : Except String String := do
  let il := index.splitOn "\n"
  let rl := resolve.splitOn "\n"
  let ih := il.takeWhile headerLine
  let rh := rl.takeWhile headerLine
  let some (_, i) := (ih.zipIdx.filter (importLine ·.1)).getLast?
    | throw s!"{indexFile} has no import in its header"
  unless rh.filter importLine == ["public import Mitos.Impl.Rules.Index"] do
    throw s!"{resolveFile} imports something other than the index"
  return "\n".intercalate (il.take (i + 1) ++ searchImports ++ il.drop (i + 1) ++ rl.drop rh.length) ++
    runMain

def sampleIndex : String := "module\n\npublic import A\n\n@[expose] public section\ndef x := 1\n"

#guard (runFile sampleIndex
    "module\n\npublic import Mitos.Impl.Rules.Index\n\n@[expose] public section\ndef y := x\n").toOption ==
  some ("module\n\npublic import A\npublic import MutantSearch.Search\nmeta import MutantSearch.Search\n\n" ++
    "@[expose] public section\ndef x := 1\n\n@[expose] public section\ndef y := x\n" ++ runMain)
#guard (runFile "module\n\ndef x := 1\nimport A\n" "public import Mitos.Impl.Rules.Index\n").toOption == none
#guard (runFile sampleIndex "public import Mitos.Impl.Rules.Index\npublic import B\n").toOption == none

/-- The manifest of the folder `mitos-refute` writes: the case's own, with `breaks=` naming the
theorems its `Refute.lean` states. -/
def renderBreaks (m : Mutant) (ts : List String) : String :=
  let es := m.edits.map fun e => s!"file={e.file}\nfind={e.find}\nreplace={e.replace}\n"
  let names := " ".intercalate ts
  s!"why={m.why}\nbreaks={names}\n" ++ String.join es

def sampleMutant : Mutant :=
  { why := "w", expect := .survives "g", edits := [⟨"Mitos/Impl/Rules/Resolve.lean", "a", "b"⟩] }

#guard (parse (renderBreaks sampleMutant ["resolve_sound", "resolve_complete"])).toOption ==
  some { sampleMutant with expect := .breaks ["resolve_sound", "resolve_complete"] }

/-- What the search program printed. -/
structure Report where
  tried   : Nat := 0
  first   : Option (String × Nat) := none
  found   : List (String × Nat) := []
  missing : List String := []
  /-- The obligations asked for that the search does not decide. -/
  undecided : List String := []
  deriving Repr, DecidableEq

/-- Reads the `search: ` lines of the program's output. Lean prints its messages about the file,
such as a linter warning on the mutated code, on the same stream; those lines are skipped. -/
def readReport (out : String) : Except String Report := do
  let r ← (out.splitOn "\n").foldlM (init := ({} : Report)) fun r l =>
    match l.splitOn " " with
    | "search:" :: rest => readLine r l rest
    | _ => .ok r
  if out.splitOn "\n" |>.any (·.startsWith "search: tried ") then .ok r
  else .error "the program printed no search: tried line"
where
  readLine (r : Report) (l : String) : List String → Except String Report
    | ["tried", n] => match n.toNat? with
      | some v => .ok { r with tried := v }
      | none => .error l
    | ["first", t, n] => match n.toNat? with
      | some v => .ok { r with first := some (t, v) }
      | none => .error l
    | ["found", t, n] => match n.toNat? with
      | some v => .ok { r with found := r.found ++ [(t, v)] }
      | none => .error l
    | ["missing", t] => .ok { r with missing := r.missing ++ [t] }
    | ["undecided", t] => .ok { r with undecided := r.undecided ++ [t] }
    | _ => .error l

def sampleReport : Report :=
  { tried := 3, first := some ("resolve_sound", 2), found := [("resolve_sound", 2)] }

#guard (readReport ("warning: x\nsearch: tried 3\nsearch: first resolve_sound 2\n" ++
    "search: found resolve_sound 2\nsearch: missing resolve_complete\n")).toOption ==
  some { sampleReport with missing := ["resolve_complete"] }
#guard (readReport "search: tried x\n").toOption == none
#guard (readReport "search: found resolve_sound 2\n").toOption == none

#guard (readReport "search: tried 3\nsearch: undecided impact_nodup\n").toOption ==
  some { tried := 3, undecided := ["impact_nodup"] }

/-- What a report says of the obligations it has no counterexample for; none when it has all. -/
def Report.gaps (r : Report) : List String :=
  (if r.missing.isEmpty then [] else [s!"no counterexample for {" ".intercalate r.missing}"]) ++
    if r.undecided.isEmpty then [] else [s!"the search does not decide {" ".intercalate r.undecided}"]

#guard { sampleReport with missing := ["a", "b"], undecided := ["c"] }.gaps ==
  ["no counterexample for a b", "the search does not decide c"]
#guard sampleReport.gaps == []

inductive Outcome where
  /-- A `Refute.lean` for what the report found. -/
  | refute (r : Report)
  | hint (reason : String)
  deriving Repr, DecidableEq

/-- Runs the search program on `srcs` (the two files, mutated or not), writing `Refute.lean` to
`refute` if it finds something. `lake env` puts the built search on Lean's path. -/
def runSearch (work refute : FilePath) (srcs : List (String × String)) (mode : String) (thms : List String) :
    IO (Except String Report) := do
  match runFile ((srcs.lookup indexFile).getD "") ((srcs.lookup resolveFile).getD "") with
  | .error e => return .error e
  | .ok text =>
    IO.FS.createDirAll work
    let file := work / "Run.lean"
    IO.FS.writeFile file text
    let out ← IO.Process.output {
      cmd := "lake",
      args := #["--dir", "eval/mutants", "env", "lean", "--run", file.toString, refute.toString,
        mode] ++ thms.toArray }
    IO.FS.writeFile (work / "run.log") (out.stdout ++ out.stderr)
    match readReport out.stdout with
    | .ok r => return .ok r
    | .error e =>
      let msgs := (out.stdout ++ out.stderr).splitOn "\n"
      let first := (msgs.find? (·.contains "error")).getD (msgs.find? (!·.isEmpty) |>.getD "")
      return .error s!"the program did not run to the end (exit {out.exitCode}, {e}): {first}"

def oneLine (s : String) : String := " ".intercalate ((s.splitOn "\n").filter (!·.isEmpty))

/-- Searches one case and writes `out / name` when the search finds something. -/
def runCase (cfg : Config) (srcs : List (String × String)) (dir : FilePath) : IO (String × Outcome) := do
  let name := dir.fileName.getD dir.toString
  let hint (r : String) : IO (String × Outcome) := pure (name, .hint r)
  let text ← try IO.FS.readFile (dir / "mutant") catch e => return (name, .hint s!"no manifest: {e}")
  let m ← match parse text with
    | .ok m => pure m
    | .error e => return (name, .hint s!"the manifest does not read: {e}")
  if let some s := m.rejects then
    return (name, .hint s!"rejects={s.name}: a case that attacks the runner, not a resolver mutant")
  if let some e := m.edits.find? (!searchFiles.contains ·.file) then
    return (name, .hint s!"edits {e.file}: the search runs a mutated {" or ".intercalate searchFiles} only")
  let mutated ← match applyEdits srcs m.edits with
    | .ok ts => pure ts
    | .error e => return (name, .hint s!"the edits do not apply: {e}")
  let (mode, thms) := match m.expect with
    | .breaks ts => ("all", ts)
    | .survives _ => ("first", [])
  let caseOut := cfg.out / name
  if ← caseOut.isDir then IO.FS.removeDirAll caseOut
  IO.FS.createDirAll caseOut
  let refute := (← IO.FS.realPath caseOut) / "Refute.lean"
  match ← runSearch (cfg.work / name) refute mutated mode thms with
  | .error e =>
    IO.FS.removeDirAll caseOut
    hint s!"no search: {oneLine e}"
  | .ok r =>
    if r.found.isEmpty then
      IO.FS.removeDirAll caseOut
      hint ("; ".intercalate (s!"no counterexample among the first {r.tried} inputs" :: r.gaps))
    else
      let ts := r.found.map (·.1)
      let manifest := renderBreaks m ts
      unless (parse manifest).toOption == some { m with expect := .breaks ts, rejects := none } do
        throw <| IO.userError s!"{name}: the manifest it writes does not read back"
      IO.FS.writeFile (caseOut / "mutant") manifest
      return (name, .refute r)

def describe : Outcome → String
  | .refute r =>
    let firstNote := match r.first with
      | some (t, i) => s!"; first false: {t} at input {i}"
      | none => ""
    let found := ", ".intercalate (r.found.map fun (t, i) => s!"{t} at input {i}")
    let miss := String.join (r.gaps.map ("; " ++ ·))
    s!"Refute.lean for {found}{miss}{firstNote}; {r.tried} inputs"
  | .hint r => s!"hint: {r}"

def run (cfg : Config) : IO UInt32 := do
  if cfg.cases.isEmpty then
    IO.eprintln usage; return 2
  if Gen.refuseOut cfg.out then
    IO.eprintln s!"mitos-refute: --out {cfg.out} is inside a cases folder; it writes only elsewhere"
    return 2
  let srcs ← try searchFiles.mapM fun (f : String) => return (f, ← IO.FS.readFile ("core" / f)) catch e =>
    IO.eprintln s!"mitos-refute: cannot read the resolver: {e}"; return 2
  IO.FS.createDirAll cfg.work
  let start ← IO.monoMsNow
  match ← runSearch (cfg.work / "control") (cfg.work / "control" / "Refute.lean") srcs
      "control" [] with
  | .error e =>
    IO.eprintln s!"mitos-refute: the search does not run on the unmutated resolver: {oneLine e}"
    return 2
  | .ok r =>
    if let some (t, i) := r.first then
      IO.eprintln s!"mitos-refute: the unmutated resolver fails {t} at input {i}: the search is wrong"
      return 2
    IO.println s!"control (unmutated resolver): no obligation false among {r.tried} inputs ({((← IO.monoMsNow) - start)} ms)"
    for g in r.gaps do IO.println s!"control: {g}"
  let mut hints : Array (String × String) := #[]
  let mut refuted := 0
  for dir in cfg.cases do
    let t0 ← IO.monoMsNow
    let (name, o) ← runCase cfg srcs dir
    IO.println s!"{name}: {describe o} ({(← IO.monoMsNow) - t0} ms)"
    match o with
    | .hint r => hints := hints.push (name, r)
    | .refute r =>
      refuted := refuted + 1
      for g in r.gaps do hints := hints.push (name, g)
  IO.FS.writeFile (cfg.work / "hints.tsv") (String.join (hints.toList.map fun (n, r) => s!"{n}\t{r}\n"))
  IO.println (s!"refute: {cfg.cases.length} case(s), {refuted} with a Refute.lean in {cfg.out}, " ++
    s!"{hints.size} hint(s) in {cfg.work / "hints.tsv"} ({((← IO.monoMsNow) - start) / 1000}s)")
  return 0

end Mutants.Refute
