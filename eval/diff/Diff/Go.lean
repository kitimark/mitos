module

import Lean.Data.Json
public import Diff.Expected
public import Diff.Pins
meta import Diff.Expected
meta import Diff.Pins

public section

namespace Diff

open Lean (Json)

def Stated.ofGoJson (text : String) : Except String Stated := do
  let json ← Json.parse text
  let module ← json.getObjVal? "Module"
  let modulePath ← module.getObjValAs? String "Path"
  let requires ← match json.getObjValD "Require" with
    | .null => pure #[]
    | value => value.getArr?
  let requirements ← requires.mapM fun r =>
    return { path := ← r.getObjValAs? String "Path", version := ← r.getObjValAs? String "Version" }
  let replaces ← match json.getObjValD "Replace" with
    | .null => pure #[]
    | value => value.getArr?
  let replacements ← replaces.mapM fun r =>
    return { path := ← (← r.getObjVal? "Old").getObjValAs? String "Path",
             target := ← (← r.getObjVal? "New").getObjValAs? String "Path" }
  return { modules := if modulePath.isEmpty then [] else [modulePath],
           requires := requirements.toList, replaces := replacements.toList }

#guard (Stated.ofGoJson "{\"Module\": {\"Path\": \"\"}, \"Require\": null}").toOption == some ⟨[], [], []⟩

#guard (Stated.ofGoJson "{\"Module\": {\"Path\": \"m\"}, \"Require\": [{\"Path\": \"a\", \"Version\": \"v1\"}, {\"Path\": \"b\", \"Version\": \"v2\", \"Indirect\": true}]}").toOption ==
  some ⟨["m"], [⟨"a", "v1"⟩, ⟨"b", "v2"⟩], []⟩

#guard (Stated.ofGoJson "{\"Module\": {\"Path\": \"m\"}, \"Replace\": [{\"Old\": {\"Path\": \"a\", \"Version\": \"v1\"}, \"New\": {\"Path\": \"b\", \"Version\": \"v2\"}}, {\"Old\": {\"Path\": \"c\"}, \"New\": {\"Path\": \"../c\"}}]}").toOption ==
  some ⟨["m"], [], [⟨"a", "b"⟩, ⟨"c", "../c"⟩]⟩

#guard (Stated.ofGoJson "{\"Module\": {\"Path\": \"m\"}, \"Replace\": [{\"Old\": {\"Path\": \"a\"}}]}").toOption.isNone

#guard (Stated.ofGoJson "{\"Module\": {\"Path\": \"m\"}, \"Replace\": [{\"New\": {\"Path\": \"b\"}}]}").toOption.isNone

#guard (Stated.ofGoJson "{\"Module\": {\"Path\": \"m\"}, \"Require\": [{\"Path\": \"a\"}]}").toOption.isNone

#guard (Stated.ofGoJson "{\"Require\": []}").toOption.isNone

#guard (Stated.ofGoJson "{\"Module\": {\"Path\": \"m\"}, \"Require\": 3}").toOption.isNone

#guard (Stated.ofGoJson "{\"Module\": {\"Path\": \"m\"}, \"Replace\": 3}").toOption.isNone

def goEnv : Array (String × Option String) :=
  #[("GOTOOLCHAIN", some "local"), ("GOWORK", some "off"), ("GOFLAGS", some ""),
    ("GOENV", some "off")]

def runGo (args : Array String) : IO IO.Process.Output :=
  IO.Process.output { cmd := "go", args, env := goEnv, cwd := some "/" }

/-- The case names of a corpus's `pins.tsv`: the first field of each line that is not blank and
does not start with `#`. Each is a case name and none repeats, or the result is an error. -/
def corpusCases (text : String) : Except String (List String) :=
  go 1 (text.splitOn "\n") []
where
  go (n : Nat) : List String → List String → Except String (List String)
    | [], acc => .ok acc.reverse
    | line :: rest, acc =>
      if line.isEmpty || line.startsWith "#" then go (n + 1) rest acc
      else
        let c := (line.splitOn "\t").headD ""
        if !caseName c then .error s!"pins.tsv:{n}: {c} is not a case name"
        else if acc.contains c then .error s!"pins.tsv:{n}: case {c} listed twice"
        else go (n + 1) rest (c :: acc)

/-- Every case `corpusCases` returns is a case name, one path component below `cases/`. -/
private theorem corpusCases_go_name {n : Nat} {lines acc cs : List String}
    (hacc : ∀ c ∈ acc, caseName c = true) (h : corpusCases.go n lines acc = .ok cs) :
    ∀ c ∈ cs, caseName c = true := by
  induction lines generalizing n acc with
  | nil =>
    simp only [corpusCases.go, Except.ok.injEq] at h
    subst h
    simpa using hacc
  | cons line rest ih =>
    simp only [corpusCases.go] at h
    split at h
    next => exact ih hacc h
    next =>
      split at h
      next => cases h
      next hc =>
        split at h
        next => cases h
        next =>
          refine ih (fun c hc' => ?_) h
          rcases List.mem_cons.mp hc' with rfl | hc'
          · simpa using hc
          · exact hacc c hc'

theorem corpusCases_name {text : String} {cs : List String} (h : corpusCases text = .ok cs) :
    ∀ c ∈ cs, caseName c = true :=
  corpusCases_go_name (by simp) h

#guard (corpusCases "# case\tpath\n\nb\tgo.mod\na\tgo.mod\n").toOption == some ["b", "a"]
#guard (corpusCases "a\tx\na\ty\n").toOption.isNone
#guard (corpusCases "../a\tx\n").toOption.isNone

/-- The regular files directly in `dir`, by name, in order; a name that starts with `.` is skipped,
as `eval/oracle/` skips it. Anything else there is an error. -/
def caseFiles (dir : System.FilePath) : IO (Except String (List String)) := do
  let mut out := #[]
  for e in ← dir.readDir do
    if e.fileName.startsWith "." then continue
    let kind := (← e.path.symlinkMetadata).type
    unless kind == .file do return .error s!"cases/{e.fileName} is not a regular file"
    out := out.push e.fileName
  return .ok (out.toList.mergeSort fun a b => decide (a ≤ b))

/-- An error when `p` exists and is a symbolic link or not of the kind wanted, so a corpus is never
read or written through a link, as `eval/oracle/` refuses it. -/
def notLinked (p : System.FilePath) (name : String) (dir : Bool) : IO (Except String Unit) := do
  let some m ← (try some <$> p.symlinkMetadata catch _ => pure none) | return .ok ()
  if dir && m.type != .dir then return .error s!"{name} is not a directory"
  if !dir && m.type != .file then return .error s!"{name} is not a regular file"
  return .ok ()

/-- `mitos-diff --refresh <corpus>`: rewrite the GoMod corpus's `expected.tsv` from
`go mod edit -json` of each case, with the Go release `goVersion` names. The summary line, or an
error, in which case nothing was written. -/
def refresh (corpus : System.FilePath) (goVersion : String) : ExceptT String IO String := do
  ExceptT.mk (notLinked corpus "GoMod: the corpus directory" true)
  let abs ← IO.FS.realPath corpus
  unless abs.fileName == some "Corpus" && (abs.parent.bind (·.fileName)) == some "GoMod" do
    throw s!"{corpus}: --refresh writes only a .../Models/GoMod/Corpus"
  for (name, dir) in [("cases", true), ("pins.tsv", false), ("expected.tsv", false)] do
    ExceptT.mk (notLinked (abs / name) s!"GoMod: {name}" dir)
  let version ← runGo #["env", "GOVERSION"]
  unless version.exitCode == 0 && version.stdout.trimAscii.toString == goVersion do
    throw s!"--refresh needs {goVersion}; `go env GOVERSION` printed {repr version.stdout.trimAscii.toString}"
  let pinned ← ExceptT.mk (pure (corpusCases (← IO.FS.readFile (abs / "pins.tsv"))))
  if pinned.isEmpty then throw "pins.tsv lists no case"
  let files ← ExceptT.mk (caseFiles (abs / "cases"))
  let sorted := pinned.mergeSort fun a b => decide (a ≤ b)
  unless files == sorted do throw s!"cases/ holds {files}, pins.tsv lists {sorted}"
  let mut stated := #[]
  for c in sorted do
    let out ← runGo #["mod", "edit", "-json", (abs / "cases" / c).toString]
    unless out.exitCode == 0 do throw s!"GoMod/{c}: {goVersion} rejects it: {out.stderr.trimAscii.toString}"
    match Stated.ofGoJson out.stdout with
    | .error e => throw s!"GoMod/{c}: go mod edit -json: {e}"
    | .ok k => stated := stated.push (c, k)
  let want := expectedTsv stated.toList
  let path := abs / "expected.tsv"
  let have_ ← try some <$> IO.FS.readFile path catch _ => pure none
  let state := if have_ == some want then "unchanged" else "written"
  if state == "written" then IO.FS.writeFile path want
  return s!"GoMod: {sorted.length} cases, {expectedRows stated.toList} rows, {state} ({goVersion})"

/-- `mitos-diff --refresh-upstream <fixture>`: rewrite the `want.tsv` of the fetched GoMod fixture
(`eval/oracle/testdata/upstream/GoMod`) from `go mod edit -json` of each file its `pins.tsv` names,
at `repos/<case>/<path>`, with the Go release `goVersion` names. A row's case is `<case>/<path>`,
as in the other fixtures of `eval/oracle/testdata/upstream/`. The summary line, or an error, in
which case nothing was written. -/
def refreshUpstream (fixture : System.FilePath) (goVersion : String) : ExceptT String IO String := do
  ExceptT.mk (notLinked fixture "GoMod: the fixture directory" true)
  let abs ← IO.FS.realPath fixture
  unless abs.fileName == some "GoMod" && (abs.parent.bind (·.fileName)) == some "upstream" do
    throw s!"{fixture}: --refresh-upstream writes only a .../upstream/GoMod"
  for (name, dir) in [("repos", true), ("pins.tsv", false), ("want.tsv", false)] do
    ExceptT.mk (notLinked (abs / name) s!"GoMod: {name}" dir)
  let version ← runGo #["env", "GOVERSION"]
  unless version.exitCode == 0 && version.stdout.trimAscii.toString == goVersion do
    throw s!"--refresh-upstream needs {goVersion}; `go env GOVERSION` printed {repr version.stdout.trimAscii.toString}"
  let rows ← ExceptT.mk (pure (parseFetched (← IO.FS.readFile (abs / "pins.tsv"))))
  if rows.isEmpty then throw "the fixture's pins.tsv lists no file"
  let mut stated := #[]
  for f in rows do
    unless relativePath f.path do throw s!"GoMod/{f.case}: {f.path} is not a path below the repository"
    let file := abs / "repos" / f.case / f.path
    ExceptT.mk (notLinked file s!"GoMod: repos/{f.case}/{f.path}" false)
    unless ← isFile file do
      throw s!"GoMod: no repos/{f.case}/{f.path}: run eval/oracle/trace/fetch-pins.sh on the fixture"
    let out ← runGo #["mod", "edit", "-json", file.toString]
    unless out.exitCode == 0 do
      throw s!"GoMod/{f.case}: {goVersion} rejects it: {out.stderr.trimAscii.toString}"
    match Stated.ofGoJson out.stdout with
    | .error e => throw s!"GoMod/{f.case}: go mod edit -json: {e}"
    | .ok k => stated := stated.push (s!"{f.case}/{f.path}", k)
  let want := expectedTsv stated.toList
  let path := abs / "want.tsv"
  let have_ ← try some <$> IO.FS.readFile path catch _ => pure none
  let state := if have_ == some want then "unchanged" else "written"
  if state == "written" then IO.FS.writeFile path want
  return s!"GoMod upstream: {rows.length} files, {expectedRows stated.toList} rows, {state} ({goVersion})"

end Diff
