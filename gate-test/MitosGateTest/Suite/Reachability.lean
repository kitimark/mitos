module

public import MitosGate.ImportsCli
public import MitosGate.Manifests
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
Every module under `gate/MitosGate/` and `gate-test/MitosGateTest/` is compiled, every suite
runs, and every suite calls compiled code. `lake build` compiles what `gate/Main.lean` imports, and
`lake test` what `gate-test/MitosGateTest/Main.lean` and the suite files (`MitosGateSuites` in
`lakefile.toml`) import, each directly or transitively, so a module none of them reaches is never
compiled, and its `decide` fixtures and `#guard`s are never checked (#243, item 4). A suite file
that the driver did not load (`MitosGateTest.Discover`) never runs. The driver evaluates the suites
with Lean's interpreter, which calls compiled code only for what `mitos-test` links, so a module
that a suite reaches and `MitosGateTest.Main` does not would run interpreted. The modules on disk
are those Lake's globs name (`Manifests.sourceModules`), and the decision is `Manifests.unreached`.
-/

namespace MitosGateTest.Suite.Reachability

open Lean MitosGate
open System (FilePath)

/-- The programs that `lake build` and `lake test` compile. `lake test` also compiles every suite
file. -/
def roots : List Name := [`Main, `MitosGateTest.Main]

/-- The module of the suite files' folder. -/
def suiteDir : Name := `MitosGateTest.Suite

def toolLibraries : List Name := [`BenchTest, `PRTest, `TestSupport, `Bench, `PR]

def suiteDirs : List Name := [suiteDir, `BenchTest.Suite, `PRTest.Suite]

/-- `m` is a suite module, at any depth under one of `suiteDirs`. -/
def isSuiteModule (m : Name) : Bool :=
  suiteDirs.any fun p => p.isPrefixOf m && m != p

def sourceRoot (testDir : FilePath) (m : Name) : FilePath :=
  if toolLibraries.contains m.getRoot then testDir.parent.getD "." / "tools" else testDir

/-- The source file of `m` when it is a module of `gate/` (`Main` and `MitosGate.*`) or of
`gate-test/` (`MitosGateTest.*`). Any other module comes from the toolchain or a package. -/
def sourceOf (gateDir testDir : FilePath) (m : Name) : Option FilePath :=
  if m.getRoot == `MitosGateTest || toolLibraries.contains m.getRoot then
    some (modToFilePath (sourceRoot testDir m) m "lean")
  else if m == `Main || m.getRoot == `MitosGate then some (modToFilePath gateDir m "lean")
  else none

/-- The modules of `gate/` and `gate-test/` among `starts` and what they import, directly or
transitively, read from the source headers as Lake reads them, and the problems on the way: an
import of such a module with no source file, or a header that does not parse. -/
def reach (gateDir testDir : FilePath) (starts : List Name) : IO (NameSet × Array String) := do
  let mut seen : NameSet := {}
  let mut todo : Array Name := starts.toArray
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

/-- Every problem with the trees at `gateDir` and `testDir`, given the suites the driver loaded. An
empty list means that every module there is compiled, every suite file is loaded, and
`MitosGateTest.Main` imports every module that a suite reaches, other than a suite. -/
def findings (gateDir testDir : FilePath) (discovered : List Name) : IO (List String) := do
  let tools := sourceRoot testDir `BenchTest
  let mut libs := [(gateDir, `MitosGate), (testDir, `MitosGateTest)]
  let mut suites := (← Manifests.sourceModules testDir suiteDir).toList.filter (· != suiteDir)
  for lib in [`BenchTest, `PRTest, `TestSupport] do
    if ← (tools / lib.toString).isDir then
      libs := (tools, lib) :: libs
      let dir := lib ++ `Suite
      if suiteDirs.contains dir then
        suites := suites ++ (← Manifests.sourceModules tools dir).toList.filter (· != dir)
  let direct := suites.filter fun m => suiteDirs.contains m.getPrefix
  let path (m : Name) := modToFilePath (sourceRoot testDir m) m "lean"
  let (seen, problems) ← reach gateDir testDir (roots ++ suites)
  let reached (m : Name) := seen.contains m
  let mut out := problems.toList
  for (dir, lib) in libs do
    for m in Manifests.unreached (← Manifests.sourceModules dir lib).toList reached do
      out := out ++ [s!"{modToFilePath dir m "lean"}: neither a root in {roots} nor a suite imports {m}, directly or transitively, so neither lake build nor lake test compiles it"]
  for m in suites do
    unless direct.contains m do
      out := out ++ [s!"{path m}: a suite module must lie directly in {Manifests.moduleDir (sourceRoot testDir m) (m.getRoot ++ `Suite)}/, not deeper"]
  for m in Manifests.unreached direct discovered.contains do
    out := out ++ [s!"{path m}: the driver did not load {m}, so lake test never runs it"]
  for m in discovered do
    unless direct.contains m do
      out := out ++ [s!"the driver loaded {m}, but {path m} is not a suite file"]
  let (linked, _) ← reach gateDir testDir [`MitosGateTest.Main]
  let (fromSuites, _) ← reach gateDir testDir direct
  for m in fromSuites.toList do
    unless isSuiteModule m || linked.contains m do
      out := out ++ [s!"{(sourceOf gateDir testDir m).getD m.toString}: a suite imports {m}, directly or transitively, and MitosGateTest.Main does not, so mitos-test does not link it and the suite would run it interpreted, not compiled"]
  return out

/-- A small tree that has no finding: `Main` imports one gate module, `MitosGateTest.Main` imports
one helper and the shape of a suite, and the driver loaded the one suite file. -/
def baseTree : List (String × String) :=
  [ ("gate/Main.lean", "import MitosGate.A\n"),
    ("gate/MitosGate/A.lean", "import Lean\n"),
    ("gate-test/MitosGateTest/Main.lean", "import MitosGateTest.Helper\nimport MitosGateTest.Suite\n"),
    ("gate-test/MitosGateTest/Helper.lean", "import MitosGate.A\n"),
    ("gate-test/MitosGateTest/Suite.lean", ""),
    ("gate-test/MitosGateTest/Suite/X.lean", "import MitosGateTest.Suite\n") ]

/-- The findings on `baseTree` changed by `edit` (a file is replaced, or added when new). -/
def findingsOn (edit : List (String × String)) (discovered : List Name) : IO (List String) :=
  IO.FS.withTempDir fun dir => do
    for (rel, text) in baseTree.filter (fun (r, _) => !edit.any (·.1 == r)) ++ edit do
      Workspace.writeFile dir rel text
    findings (dir / "gate") (dir / "gate-test") discovered

/-- A fixture tree must give exactly `count` findings, each naming every part of `parts`. -/
def expectFindings (name : String) (edit : List (String × String)) (discovered : List Name)
    (count : Nat) (parts : List String) : CheckM Unit := do
  let fs ← findingsOn edit discovered
  let named := fs.filter fun f => parts.all fun p => (f.splitOn p).length > 1
  expect name (fs.length == count && named.length == count) s!"findings: {fs}"

def run (ctx : Context) : CheckM Unit := do
  let fs ← findings (ctx.root / "gate") (ctx.root / "gate-test") ctx.discovered
  expect "every module of gate/MitosGate and gate-test is compiled, every suite file is loaded, and every module a suite reaches is linked"
    fs.isEmpty (String.intercalate "; " fs)
  let x := [`MitosGateTest.Suite.X]
  let trial := [("tools/BenchTest/Suite/X.lean", "import MitosGateTest.Suite\n")]
  expectFindings "both suites with basename X are reached" trial (x ++ [`BenchTest.Suite.X]) 0 []
  expectFindings "an omitted tool suite is reported" trial x 1 ["BenchTest.Suite.X", "did not load"]
  expectFindings "a tool suite cannot silently run an unlinked helper"
    [("tools/BenchTest/Suite/X.lean", "import MitosGate.Other\n"), ("gate/MitosGate/Other.lean", "")]
    (x ++ [`BenchTest.Suite.X]) 1 ["MitosGate.Other", "interpreted"]
  let request := [("tools/PRTest/Suite/X.lean", "import MitosGateTest.Suite\n")]
  expectFindings "all suites with the same basename are reached" (trial ++ request)
    (x ++ [`BenchTest.Suite.X, `PRTest.Suite.X]) 0 []
  expectFindings "an omitted PR suite is reported" request x 1 ["PRTest.Suite.X", "did not load"]
  expectFindings "a nested PR suite is refused"
    [("tools/PRTest/Suite/Nested/Y.lean", "")] x 1 ["tools/PRTest/Suite", "directly in"]
  expectFindings "PR tests must link their shared helpers"
    [("tools/PRTest/Suite/X.lean", "import TestSupport.Offline\n"), ("tools/TestSupport/Offline.lean", "")]
    (x ++ [`PRTest.Suite.X]) 1 ["TestSupport.Offline", "interpreted"]
  expectFindings "the fixture tree has no finding" [] x 0 []
  expectFindings "a gate module that nothing imports is reported"
    [("gate/MitosGate/B.lean", "")] x 1 ["gate/MitosGate/B.lean", "MitosGate.B"]
  expectFindings "a nested gate module that nothing imports is reported"
    [("gate/MitosGate/Deep/Fixtures.lean", "")] x 1 ["MitosGate.Deep.Fixtures"]
  expectFindings "a gate module imported only by a module nothing imports is reported"
    [("gate/MitosGate/B.lean", "import MitosGate.C\n"), ("gate/MitosGate/C.lean", "")] x 2
    ["neither a root"]
  expectFindings "a gate module that only the test driver imports counts as compiled"
    [("gate/MitosGate/B.lean", ""),
      ("gate-test/MitosGateTest/Helper.lean", "import MitosGate.A\nimport MitosGate.B\n")] x 0 []
  expectFindings "a test helper that nothing imports is reported"
    [("gate-test/MitosGateTest/Orphan.lean", "")] x 1 ["MitosGateTest.Orphan"]
  expectFindings "a suite file that the driver did not load is reported"
    [("gate-test/MitosGateTest/Suite/Y.lean", "import MitosGateTest.Suite\n")] x 1
    ["MitosGateTest.Suite.Y", "did not load"]
  expectFindings "a suite file that the driver loaded is compiled, though no program imports it"
    [("gate-test/MitosGateTest/Suite/Y.lean", "import MitosGateTest.Suite\n")]
    [`MitosGateTest.Suite.X, `MitosGateTest.Suite.Y] 0 []
  expectFindings "a loaded suite with no file is reported"
    [] [`MitosGateTest.Suite.X, `MitosGateTest.Suite.Z] 1 ["MitosGateTest.Suite.Z", "not a suite file"]
  expectFindings "a nested suite module is reported, and is not a suite file"
    [("gate-test/MitosGateTest/Suite/Sub/W.lean", "")] x 1 ["Suite/Sub/W.lean", "directly in"]
  expectFindings "a gate module that only a suite imports is reported: it would run interpreted"
    [("gate/MitosGate/B.lean", ""),
      ("gate-test/MitosGateTest/Suite/X.lean", "import MitosGateTest.Suite\nimport MitosGate.B\n")] x 1
    ["gate/MitosGate/B.lean", "MitosGate.B", "interpreted"]
  expectFindings "a test helper that only a suite imports is reported: it would run interpreted"
    [("gate-test/MitosGateTest/Util.lean", "import MitosGate.A\n"),
      ("gate-test/MitosGateTest/Suite/X.lean", "import MitosGateTest.Suite\nimport MitosGateTest.Util\n")]
    x 1 ["MitosGateTest.Util", "does not link it"]
  expectFindings "a suite may import a module that the test driver imports, and another suite"
    [("gate-test/MitosGateTest/Suite/X.lean", "import MitosGateTest.Suite\nimport MitosGate.A\n"),
      ("gate-test/MitosGateTest/Suite/Y.lean", "import MitosGateTest.Suite.X\n")]
    [`MitosGateTest.Suite.X, `MitosGateTest.Suite.Y] 0 []
  expectFindings "an import of a gate module with no file is reported"
    [("gate/Main.lean", "import MitosGate.A\nimport MitosGate.Missing\n")] x 1 ["MitosGate.Missing"]
  expectFindings "a header that does not parse is reported"
    [("gate/MitosGate/A.lean", "import\n")] x 1 ["gate/MitosGate/A.lean", "header"]
  expectFindings "a gate module stays unreached when neither root imports it"
    [("gate/Main.lean", ""), ("gate-test/MitosGateTest/Helper.lean", "")] x 1 ["MitosGate.A"]

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.Reachability
