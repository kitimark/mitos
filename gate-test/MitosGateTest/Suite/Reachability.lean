module

public import MitosGate.DecideList
public import MitosGate.ImportsCli
public import MitosGate.Lock
public import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
Every module under `gate/MitosGate/` and `gate-test/MitosGateTest/` is compiled, and every suite
runs. `lake build` compiles what `gate/Main.lean` imports and `lake test` what
`gate-test/MitosGateTest/Main.lean` imports, each directly or transitively, so a module neither
reaches is never compiled, and its `decide` fixtures and `#guard`s are never checked (#243, item 4).
A suite file that `MitosGateTest.Registry.all` does not list never runs. The modules on disk are
those Lake's globs name (`Lock.sourceModules`), and the decision is `Lock.unreached`.

The suite also keeps the two layers apart. A Lean check is a suite of `lake test` (Layer 1); a
`gate/*-test.sh` script, which the `gate-tests` lanes run (Layer 2), tests what lies outside Lean:
Git, `bwrap`, Lake packages, workflows, Python and Bash. So no `gate/*-test.sh` may run a Lean probe:
`lake env lean` (with `--run`, `--stdin` or a file), `lean --run`, `lean --stdin`, or `lake build` of
a `MitosGate` module (`hygieneFindings`, `runsProbe_iff`).
-/

namespace MitosGateTest.Suite.Reachability

open Lean MitosGate
open System (FilePath)

/-- The roots that `lake build` and `lake test` compile. -/
def roots : List Name := [`Main, `MitosGateTest.Main]

/-- The source file of `m` when it is a module of `gate/` (`Main` and `MitosGate.*`) or of
`gate-test/` (`MitosGateTest.*`). Any other module comes from the toolchain or a package. -/
def sourceOf (gateDir testDir : FilePath) (m : Name) : Option FilePath :=
  if m.getRoot == `MitosGateTest then some (modToFilePath testDir m "lean")
  else if m == `Main || m.getRoot == `MitosGate then some (modToFilePath gateDir m "lean")
  else none

/-- The modules of `gate/` and `gate-test/` that `roots` import, directly or transitively, read
from the source headers as Lake reads them, and the problems on the way: an import of such a module
with no source file, or a header that does not parse. -/
def reach (gateDir testDir : FilePath) : IO (NameSet × Array String) := do
  let mut seen : NameSet := {}
  let mut todo : Array Name := roots.toArray
  let mut problems : Array String := #[]
  while !todo.isEmpty do
    let m := todo.back!
    todo := todo.pop
    if seen.contains m then continue
    let some file := sourceOf gateDir testDir m | continue
    seen := seen.insert m
    unless ← file.pathExists do
      problems := problems.push s!"{file}: {m} is imported but has no source file"
      continue
    match ← ImportsCli.headerModules (← IO.FS.readFile file) with
    | .error e => problems := problems.push s!"{file}: {e}"
    | .ok imps => todo := todo ++ imps
  return (seen, problems)

/-- Every problem with the trees at `gateDir` and `testDir`, given the registered suites. An empty
list means that every module there is compiled and every suite file is registered. -/
def findings (gateDir testDir : FilePath) (registered : List Name) : IO (List String) := do
  let (seen, problems) ← reach gateDir testDir
  let reached (m : Name) := seen.contains m
  let mut out := problems.toList
  for (dir, lib) in [(gateDir, `MitosGate), (testDir, `MitosGateTest)] do
    for m in Lock.unreached (← Lock.sourceModules dir lib).toList reached do
      out := out ++ [s!"{modToFilePath dir m "lean"}: no root in {roots} imports {m}, directly or transitively, so neither lake build nor lake test compiles it"]
  let suiteDir := `MitosGateTest.Suite
  let suites := (← Lock.sourceModules testDir suiteDir).toList.filter (· != suiteDir)
  for m in suites do
    unless m.getPrefix == suiteDir do
      out := out ++ [s!"{modToFilePath testDir m "lean"}: a suite module must lie directly in {Lock.moduleDir testDir suiteDir}/, not deeper"]
  for m in Lock.unreached suites registered.contains do
    out := out ++ [s!"{modToFilePath testDir m "lean"}: {m} is not in MitosGateTest.Registry.all, so lake test never runs it"]
  for m in registered do
    unless suites.contains m do
      out := out ++ [s!"{m} is in MitosGateTest.Registry.all but {modToFilePath testDir m "lean"} is not a suite file"]
  return out

/-- A small tree that has no finding: `Main` imports one gate module, `MitosGateTest.Main` imports
one helper and one suite, and that suite is registered. -/
def baseTree : List (String × String) :=
  [ ("gate/Main.lean", "import MitosGate.A\n"),
    ("gate/MitosGate/A.lean", "import Lean\n"),
    ("gate-test/MitosGateTest/Main.lean", "import MitosGateTest.Helper\nimport MitosGateTest.Suite.X\n"),
    ("gate-test/MitosGateTest/Helper.lean", "import MitosGate.A\n"),
    ("gate-test/MitosGateTest/Suite.lean", ""),
    ("gate-test/MitosGateTest/Suite/X.lean", "import MitosGateTest.Suite\n") ]

/-- The findings on `baseTree` changed by `edit` (a file is replaced, or added when new). -/
def findingsOn (edit : List (String × String)) (registered : List Name) : IO (List String) :=
  IO.FS.withTempDir fun dir => do
    for (rel, text) in baseTree.filter (fun (r, _) => !edit.any (·.1 == r)) ++ edit do
      Workspace.writeFile dir rel text
    findings (dir / "gate") (dir / "gate-test") registered

/-- A fixture tree must give exactly `count` findings, each naming every part of `parts`. -/
def expectFindings (name : String) (edit : List (String × String)) (registered : List Name)
    (count : Nat) (parts : List String) : CheckM Unit := do
  let fs ← findingsOn edit registered
  let named := fs.filter fun f => parts.all fun p => (f.splitOn p).length > 1
  expect name (fs.length == count && named.length == count) s!"findings: {fs}"

/-! ## Layer 1/2 hygiene -/

/-- The word sequences that run a Lean probe: Lake's `env` running `lean` on anything, and `lean`
running a file with `--run` or standard input with `--stdin`. -/
def probeRuns : List (List String) := [["lake", "env", "lean"], ["lean", "--run"], ["lean", "--stdin"]]

/-- A `lake build` target of a module of the gate's library, or of the test driver's: a name that
starts with `MitosGate`, after any `+`. -/
def gateTarget (w : String) : Bool :=
  (String.ofList (w.toList.dropWhile (· == '+'))).startsWith "MitosGate"

/-- `ws` runs `lake build` with a `gateTarget` among the words after it. -/
def buildsGate : List String → Bool
  | [] => false
  | w :: ws => (w == "lake" && ws.head? == some "build" && (ws.drop 1).any gateTarget) || buildsGate ws

theorem buildsGate_iff {ws : List String} : buildsGate ws = true ↔
    ∃ pre post, ws = pre ++ "lake" :: "build" :: post ∧ post.any gateTarget = true := by
  induction ws with
  | nil => simp [buildsGate]
  | cons w ws ih =>
    simp only [buildsGate, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro (⟨⟨rfl, h⟩, ha⟩ | ⟨pre, post, rfl, ha⟩)
      · cases ws with
        | nil => simp at h
        | cons b rest =>
          simp at h
          subst h
          exact ⟨[], rest, rfl, by simpa using ha⟩
      · exact ⟨w :: pre, post, rfl, ha⟩
    · rintro ⟨pre, post, h, ha⟩
      cases pre with
      | nil =>
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inl ⟨⟨rfl, rfl⟩, by simpa using ha⟩
      | cons x pre =>
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr ⟨pre, post, rfl, ha⟩

/-- The words of one shell command run a Lean probe: one of `probeRuns` occurs in them as
consecutive words (`Init`'s decision of `<:+:`), or `buildsGate` holds. -/
def runsProbe (ws : List String) : Bool :=
  probeRuns.any (fun p => decide (p <:+: ws)) || buildsGate ws

/-- A command runs a Lean probe exactly when it holds one of `probeRuns` as consecutive words, or
`lake build` followed by a `gateTarget`. -/
theorem runsProbe_iff {ws : List String} : runsProbe ws = true ↔
    (∃ p ∈ probeRuns, p <:+: ws) ∨
      ∃ pre post, ws = pre ++ "lake" :: "build" :: post ∧ post.any gateTarget = true := by
  simp only [runsProbe, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, buildsGate_iff]

/-- The characters that end a shell command: a list, a pipe, a subshell, a group, a command
substitution. -/
def commandEnds : List Char := [';', '&', '|', '(', ')', '`', '{', '}']

/-- The pieces of `cs` between the characters where `p` holds. -/
def splitWhere (p : Char → Bool) (cs : List Char) : List (List Char) :=
  cs.foldr (fun c acc => if p c then [] :: acc else match acc with
    | a :: rest => (c :: a) :: rest
    | [] => [[c]]) [[]]

/-- `line` up to its comment: the first `#` outside quotes that starts a word. -/
def stripComment (line : String) : List Char := Id.run do
  let mut out : List Char := []
  let mut single := false
  let mut double := false
  let mut prev := ' '
  for c in line.toList do
    if !single && !double && c == '#' && (prev == ' ' || prev == '\t' || commandEnds.contains prev) then
      break
    if c == '\'' && !double then single := !single
    else if c == '"' && !single then double := !double
    out := c :: out
    prev := c
  return out.reverse

/-- The commands of a shell line, each as its words with the quote characters removed. -/
def commands (line : String) : List (List String) :=
  (splitWhere commandEnds.contains (stripComment line)).map fun cmd =>
    (splitWhere (fun c => c == ' ' || c == '\t' || c == '<' || c == '>') cmd).filterMap fun w =>
      let w := w.filter (fun c => c != '"' && c != '\'')
      if w.isEmpty then none else some (String.ofList w)

/-- The lines of a script, each with the number of the line it starts on; a line that ends in a
backslash goes on in the next. -/
def logicalLines (text : String) : List (Nat × String) := Id.run do
  let mut out : Array (Nat × String) := #[]
  let mut cur : Option (Nat × String) := none
  let mut n := 0
  for l in text.splitOn "\n" do
    n := n + 1
    let (start, acc) := cur.getD (n, "")
    if l.endsWith "\\" then
      cur := some (start, acc ++ String.ofList l.toList.dropLast ++ " ")
    else
      out := out.push (start, acc ++ l)
      cur := none
  if let some c := cur then out := out.push c
  return out.toList

#guard (commands "(cd \"$root\" && lake env lean --run \"$tmp/P.lean\") >out").any runsProbe
#guard (commands "lake build mitos-gate >/dev/null").all (!runsProbe ·)
#guard (commands "lake build mitos-gate; echo MitosGate.Yaml").all (!runsProbe ·)
#guard (commands "# lake env lean --run is not for this file").all (!runsProbe ·)
#guard (commands "lake build '+MitosGate.LandCloses.Fixtures:olean'").any runsProbe

/-- Each line of a `gate/*-test.sh` script under `gateDir` that runs a Lean probe, as
`gate/<script>:<line>`. Hidden files are left out, as the `gate-tests` lanes leave them out. -/
def hygieneFindings (gateDir : FilePath) : IO (List String) := do
  let mut names := []
  for e in ← gateDir.readDir do
    if e.fileName.endsWith "-test.sh" && !e.fileName.startsWith "." then names := e.fileName :: names
  let mut out := []
  for name in DecideList.sortStrings names do
    for (n, line) in logicalLines (← IO.FS.readFile (gateDir / name)) do
      if (commands line).any runsProbe then
        out := out ++ [s!"gate/{name}:{n}: runs a Lean probe; a Lean check is a suite of lake test, not a step of a gate/*-test.sh script"]
  return out

/-- The scripts `files` (name and text) in a scratch `gate/` must give exactly `count` findings,
each naming every part of `parts`. -/
def expectHygiene (name : String) (files : List (String × String)) (count : Nat) (parts : List String) :
    CheckM Unit := do
  let fs ← IO.FS.withTempDir fun dir => do
    for (rel, text) in files do Workspace.writeFile dir s!"gate/{rel}" text
    hygieneFindings (dir / "gate")
  let named := fs.filter fun f => parts.all fun p => (f.splitOn p).length > 1
  expect name (fs.length == count && named.length == count) s!"findings: {fs}"

def run (ctx : Context) : CheckM Unit := do
  let fs ← findings (ctx.root / "gate") (ctx.root / "gate-test") ctx.registered
  expect "every module of gate/MitosGate and gate-test is compiled, and every suite is registered"
    fs.isEmpty (String.intercalate "; " fs)
  let hs ← hygieneFindings (ctx.root / "gate")
  expect "no gate/*-test.sh runs a Lean probe or builds a MitosGate module" hs.isEmpty
    (String.intercalate "; " hs)
  let ok := "#!/bin/sh\nset -eu\nlake build mitos-gate >/dev/null\n\"$bin\" lock --check\nlean --print-prefix\n"
  expectHygiene "a script that builds mitos-gate and runs it has no finding" [("a-test.sh", ok)] 0 []
  for (case, line) in [
      ("lake env lean --run", "lake env lean --run \"$tmp/Probe.lean\""),
      ("lake env lean --stdin", "(cd \"$root\" && lake env lean --stdin <<'EOF')"),
      ("lake env lean on a file", "(cd \"$root\" && lake env lean \"$tmp/Audit.lean\") >\"$tmp/out\" 2>&1"),
      ("lean --run", "out=$(lean --run probe.lean)"),
      ("lean --stdin", "printf 'x' | lean --stdin"),
      ("lake build of a MitosGate module", "(cd \"$root\" && lake build MitosGate.Yaml >/dev/null)"),
      ("lake build of a MitosGate target with a + and a facet", "lake build +MitosGate.LandCloses.Fixtures:olean"),
      ("lake build of a quoted MitosGate module after another target", "lake build mitos-gate \"MitosGate.Watch\""),
      ("lake build of the test library", "lake build MitosGateTest.Suite.Imports")] do
    expectHygiene s!"a gate/*-test.sh line that runs {case} is reported" [("a-test.sh", ok ++ line ++ "\n")] 1
      ["gate/a-test.sh:6:", "runs a Lean probe"]
  expectHygiene "a probe split over two lines is reported at its first line"
    [("a-test.sh", ok ++ "lake env \\\n  lean --run x.lean\n")] 1 ["gate/a-test.sh:6:"]
  expectHygiene "two scripts with a probe each are both reported"
    [("a-test.sh", "lake env lean --run a.lean\n"), ("b-test.sh", "true\nlake build MitosGate\n")] 2
    ["runs a Lean probe"]
  expectHygiene "a comment that names a probe is not reported"
    [("a-test.sh", ok ++ "# no lake env lean --run here\necho x # lean --stdin\n")] 0 []
  expectHygiene "a MitosGate name in a later command of the line is not a build target"
    [("a-test.sh", ok ++ "lake build mitos-gate; echo MitosGate.Yaml\n")] 0 []
  expectHygiene "a probe in quotes is still reported" [("a-test.sh", ok ++ "x=\"$(lake env lean --run p.lean)\"\n")] 1
    ["gate/a-test.sh:6:"]
  expectHygiene "a file that is not a gate/*-test.sh is not checked"
    [("helper.sh", "lake env lean --run a.lean\n"), ("a-test.py", "lake env lean --run a.lean\n")] 0 []
  expectHygiene "a hidden script, which the gate-tests lanes do not run, is not checked"
    [(".a-test.sh", "lake env lean --run a.lean\n")] 0 []
  let x := [`MitosGateTest.Suite.X]
  expectFindings "the fixture tree has no finding" [] x 0 []
  expectFindings "a gate module that nothing imports is reported"
    [("gate/MitosGate/B.lean", "")] x 1 ["gate/MitosGate/B.lean", "MitosGate.B"]
  expectFindings "a nested gate module that nothing imports is reported"
    [("gate/MitosGate/Deep/Fixtures.lean", "")] x 1 ["MitosGate.Deep.Fixtures"]
  expectFindings "a gate module imported only by a module nothing imports is reported"
    [("gate/MitosGate/B.lean", "import MitosGate.C\n"), ("gate/MitosGate/C.lean", "")] x 2 ["no root"]
  expectFindings "a gate module that only the test driver imports counts as compiled"
    [("gate/MitosGate/B.lean", ""),
      ("gate-test/MitosGateTest/Helper.lean", "import MitosGate.A\nimport MitosGate.B\n")] x 0 []
  expectFindings "a test helper that nothing imports is reported"
    [("gate-test/MitosGateTest/Orphan.lean", "")] x 1 ["MitosGateTest.Orphan"]
  expectFindings "a suite file that is neither imported nor registered is reported twice"
    [("gate-test/MitosGateTest/Suite/Y.lean", "")] x 2 ["MitosGateTest.Suite.Y"]
  expectFindings "an imported suite file that is not registered is reported"
    [("gate-test/MitosGateTest/Suite/Y.lean", ""),
      ("gate-test/MitosGateTest/Main.lean",
        "import MitosGateTest.Helper\nimport MitosGateTest.Suite.X\nimport MitosGateTest.Suite.Y\n")]
    x 1 ["MitosGateTest.Suite.Y", "Registry.all"]
  expectFindings "a registered suite with no file is reported"
    [] [`MitosGateTest.Suite.X, `MitosGateTest.Suite.Z] 1 ["MitosGateTest.Suite.Z", "not a suite file"]
  expectFindings "a nested suite module is reported even when registered"
    [("gate-test/MitosGateTest/Suite/Sub/W.lean", ""),
      ("gate-test/MitosGateTest/Main.lean",
        "import MitosGateTest.Helper\nimport MitosGateTest.Suite.X\nimport MitosGateTest.Suite.Sub.W\n")]
    [`MitosGateTest.Suite.X, `MitosGateTest.Suite.Sub.W] 1 ["Suite/Sub/W.lean", "directly in"]
  expectFindings "an import of a gate module with no file is reported"
    [("gate/Main.lean", "import MitosGate.A\nimport MitosGate.Missing\n")] x 1 ["MitosGate.Missing"]
  expectFindings "a header that does not parse is reported"
    [("gate/MitosGate/A.lean", "import\n")] x 1 ["gate/MitosGate/A.lean", "header"]
  expectFindings "a gate module stays unreached when neither root imports it"
    [("gate/Main.lean", ""), ("gate-test/MitosGateTest/Helper.lean", "")] x 1 ["MitosGate.A"]

def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.Reachability
