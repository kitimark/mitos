import MitosGate.ImportsCli
import MitosGate.Lock
import MitosGateTest.Suite
import MitosGateTest.Workspace

/-!
Every module under `gate/MitosGate/` and `gate-test/MitosGateTest/` is compiled, and every suite
runs. `lake build` compiles what `gate/Main.lean` imports and `lake test` what
`gate-test/MitosGateTest/Main.lean` imports, each directly or transitively, so a module neither
reaches is never compiled, and its `decide` fixtures and `#guard`s are never checked (#243, item 4).
A suite file that `MitosGateTest.Registry.all` does not list never runs. The modules on disk are
those Lake's globs name (`Lock.sourceModules`), and the decision is `Lock.unreached`.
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

def run (ctx : Context) : CheckM Unit := do
  let fs ← findings (ctx.root / "gate") (ctx.root / "gate-test") ctx.registered
  expect "every module of gate/MitosGate and gate-test is compiled, and every suite is registered"
    fs.isEmpty (String.intercalate "; " fs)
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
