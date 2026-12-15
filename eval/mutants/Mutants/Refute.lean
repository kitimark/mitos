module

public import Mutants.Gen
meta import Mutants.Gen

/-!
The driver of `mitos-refute` (#1084): for each mutant case folder, search for an input that makes a
Challenge theorem about the resolver false, and write a case folder whose `Refute.lean` states that
counterexample, for `mitos-mutants --cases-dir` to judge. The search itself (`MutantSearch.Search`)
imports the core spec, so this program does not link it: it writes the mutated
`Mitos/Impl/Resolve.lean` with an import of the search and a `main`, and runs it with `lean --run`.
A case the search does not cover, or where it finds nothing, becomes a line of the hint list.
-/

@[expose] public section

namespace Mutants.Refute
open System (FilePath)

def usage : String := "usage: mitos-refute [--out <dir>] [--work <dir>] <case-folder>...
  Run from the repository root, after lake --dir eval/mutants build. For each case folder (a mutant
  manifest, hand-written or from mitos-mutants --generate), it applies the edits to
  core/Mitos/Impl/Resolve.lean and tries small fact lists in a fixed order (no seed) until a Challenge
  theorem about the resolver is false. For a breaks= case it looks for each theorem the case names;
  for a survives= case it stops at the first input where any is false. It writes <out>/<case>/ (default
  .lake/mutants-refute/) with the manifest, breaks= naming the theorems found, and a Refute.lean that
  states the counterexample. It is a hint: judge it with
  mitos-mutants --cases-dir <out> <case>..., where the sandboxed comparator decides.
  A case it does not cover or finds nothing for goes to the hint list, <work>/hints.tsv (default
  .lake/mutants-refute-work/). It first runs the search on the unmutated resolver and stops (exit 2)
  if any theorem is false there. Exit 0: every case was searched; 2: could not run."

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

/-- The one implementation file the search covers. -/
def resolveFile : String := "Mitos/Impl/Resolve.lean"

def searchImports : List String :=
  ["public import MutantSearch.Search", "meta import MutantSearch.Search"]

def runMain : String :=
  "\ndef main (args : List String) : IO UInt32 := MutantSearch.run Mitos.Impl.resolve args\n"

def headerLine (l : String) : Bool :=
  l.isEmpty || l == "module" || l.startsWith "import " || l.startsWith "public import " ||
    l.startsWith "meta import " || l.startsWith "--"

def importLine (l : String) : Bool :=
  l.startsWith "import " || l.startsWith "public import " || l.startsWith "meta import "

/-- The program the search runs: the (mutated) resolver file with the search imported after its last
header import, and a `main` appended. -/
def runFile (src : String) : Except String String :=
  let ls := src.splitOn "\n"
  let header := ls.takeWhile headerLine
  match (header.zipIdx.filter (importLine ·.1)).getLast? with
  | none => .error s!"{resolveFile} has no import in its header"
  | some (_, i) =>
    .ok ("\n".intercalate (ls.take (i + 1) ++ searchImports ++ ls.drop (i + 1)) ++ runMain)

#guard (runFile "module\n\npublic import A\npublic import B\n\n@[expose] public section\ndef x := 1\n").toOption ==
  some ("module\n\npublic import A\npublic import B\npublic import MutantSearch.Search\n" ++
    "meta import MutantSearch.Search\n\n@[expose] public section\ndef x := 1\n" ++ runMain)
#guard (runFile "module\n\ndef x := 1\nimport A\n").toOption == none

/-- The manifest of the folder `mitos-refute` writes: the case's own, with `breaks=` naming the
theorems its `Refute.lean` states. -/
def renderBreaks (m : Mutant) (ts : List String) : String :=
  let es := m.edits.map fun e => s!"file={e.file}\nfind={e.find}\nreplace={e.replace}\n"
  let names := " ".intercalate ts
  s!"why={m.why}\nbreaks={names}\n" ++ String.join es

def sampleMutant : Mutant :=
  { why := "w", expect := .survives "g", edits := [⟨"Mitos/Impl/Resolve.lean", "a", "b"⟩] }

#guard (parse (renderBreaks sampleMutant ["resolve_sound", "resolve_total"])).toOption ==
  some { sampleMutant with expect := .breaks ["resolve_sound", "resolve_total"] }

/-- What the search program printed. -/
structure Report where
  tried   : Nat := 0
  first   : Option (String × Nat) := none
  found   : List (String × Nat) := []
  missing : List String := []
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
    | _ => .error l

def sampleReport : Report :=
  { tried := 3, first := some ("resolve_sound", 2), found := [("resolve_sound", 2)] }

#guard (readReport ("warning: x\nsearch: tried 3\nsearch: first resolve_sound 2\n" ++
    "search: found resolve_sound 2\nsearch: missing resolve_total\n")).toOption ==
  some { sampleReport with missing := ["resolve_total"] }
#guard (readReport "search: tried x\n").toOption == none
#guard (readReport "search: found resolve_sound 2\n").toOption == none

/-- The theorems the search decides; it prints any other name of `breaks=` as missing. -/
def decided : List String :=
  ["resolve_sound", "resolve_complete", "resolve_unresolved_exact", "resolve_total",
    "resolve_assumptions_exact", "resolve_status_honest", "resolve_retract_exact",
    "resolve_edges_nodup", "resolve_unresolved_nodup", "resolve_assumptions_nodup"]

inductive Outcome where
  /-- A `Refute.lean` for `found`; `missing` are the `breaks=` theorems it has none for. -/
  | refute (r : Report) (missing : List String)
  | hint (reason : String)
  deriving Repr, DecidableEq

/-- Runs the search program on `src` (the resolver file, mutated or not), writing `Refute.lean` to
`refute` if it finds something. `lake env` puts the built search on Lean's path. -/
def runSearch (work refute : FilePath) (src : String) (mode : String) (thms : List String) :
    IO (Except String Report) := do
  match runFile src with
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
def runCase (cfg : Config) (resolveSrc : String) (dir : FilePath) : IO (String × Outcome) := do
  let name := dir.fileName.getD dir.toString
  let hint (r : String) : IO (String × Outcome) := pure (name, .hint r)
  let text ← try IO.FS.readFile (dir / "mutant") catch e => return (name, .hint s!"no manifest: {e}")
  let m ← match parse text with
    | .ok m => pure m
    | .error e => return (name, .hint s!"the manifest does not read: {e}")
  if let some s := m.rejects then
    return (name, .hint s!"rejects={s.name}: a case that attacks the runner, not a resolver mutant")
  if let some e := m.edits.find? (·.file != resolveFile) then
    return (name, .hint (s!"edits {e.file}: the search decides the resolver theorems only " ++
      "(impact_correct and impact_nodup take a list of edges)"))
  let mutated ← match applyEdits [(resolveFile, resolveSrc)] m.edits with
    | .ok [(_, t)] => pure t
    | .ok _ => return (name, .hint "the edits do not give one file")
    | .error e => return (name, .hint s!"the edits do not apply: {e}")
  let (mode, thms) := match m.expect with
    | .breaks ts => ("all", ts.filter decided.contains)
    | .survives _ => ("first", [])
  let unsupported := m.expect.theorems.filter (!decided.contains ·)
  if mode == "all" && thms.isEmpty then
    return (name, .hint s!"breaks= names no theorem the search decides: {m.expect.theorems}")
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
      hint s!"no counterexample among the first {r.tried} inputs"
    else
      let ts := r.found.map (·.1)
      let manifest := renderBreaks m ts
      unless (parse manifest).toOption == some { m with expect := .breaks ts, rejects := none } do
        throw <| IO.userError s!"{name}: the manifest it writes does not read back"
      IO.FS.writeFile (caseOut / "mutant") manifest
      return (name, .refute r (r.missing ++ unsupported))

def describe : Outcome → String
  | .refute r missing =>
    let firstNote := match r.first with
      | some (t, i) => s!"; first false: {t} at input {i}"
      | none => ""
    let found := ", ".intercalate (r.found.map fun (t, i) => s!"{t} at input {i}")
    let names := " ".intercalate missing
    let miss := if missing.isEmpty then "" else s!"; none for {names}"
    s!"Refute.lean for {found}{miss}{firstNote}; {r.tried} inputs"
  | .hint r => s!"hint: {r}"

def run (cfg : Config) : IO UInt32 := do
  if cfg.cases.isEmpty then
    IO.eprintln usage; return 2
  if Gen.refuseOut cfg.out then
    IO.eprintln s!"mitos-refute: --out {cfg.out} is inside a cases folder; it writes only elsewhere"
    return 2
  let resolveSrc ← try IO.FS.readFile ("core" / resolveFile) catch e =>
    IO.eprintln s!"mitos-refute: cannot read core/{resolveFile}: {e}"; return 2
  IO.FS.createDirAll cfg.work
  let start ← IO.monoMsNow
  match ← runSearch (cfg.work / "control") (cfg.work / "control" / "Refute.lean") resolveSrc
      "control" [] with
  | .error e =>
    IO.eprintln s!"mitos-refute: the search does not run on the unmutated resolver: {oneLine e}"
    return 2
  | .ok r =>
    if let some (t, i) := r.first then
      IO.eprintln s!"mitos-refute: the unmutated resolver fails {t} at input {i}: the search is wrong"
      return 2
    IO.println s!"control (unmutated resolver): no theorem false among {r.tried} inputs ({((← IO.monoMsNow) - start)} ms)"
  let mut hints : Array (String × String) := #[]
  let mut refuted := 0
  for dir in cfg.cases do
    let t0 ← IO.monoMsNow
    let (name, o) ← runCase cfg resolveSrc dir
    IO.println s!"{name}: {describe o} ({(← IO.monoMsNow) - t0} ms)"
    match o with
    | .hint r => hints := hints.push (name, r)
    | .refute _ missing =>
      refuted := refuted + 1
      let names := " ".intercalate missing
      unless missing.isEmpty do hints := hints.push (name, s!"no counterexample for {names}")
  IO.FS.writeFile (cfg.work / "hints.tsv") (String.join (hints.toList.map fun (n, r) => s!"{n}\t{r}\n"))
  IO.println (s!"refute: {cfg.cases.length} case(s), {refuted} with a Refute.lean in {cfg.out}, " ++
    s!"{hints.size} hint(s) in {cfg.work / "hints.tsv"} ({((← IO.monoMsNow) - start) / 1000}s)")
  return 0

end Mutants.Refute
