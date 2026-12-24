module

public import MitosGate.AcceptAll
public import MitosGate.CheatsRun
public import MitosGate.UnitsCli
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
The table of CI units (`MitosGate.Workflow.Units`) against this checkout, against the lists that the
runners make for themselves, and with one planted change at a time.

A pull request's lane has deleted the files it does not read, so the units that need those have no key
here. Git's index still lists every path, so the table is checked whole.
-/

namespace MitosGateTest.Suite.Units

open MitosGate MitosGate.Workflow.UnitCache MitosGate.Workflow.Units

def names (k : Kind) (paths : List String) : List String :=
  ((found paths).filter (·.1 == k)).map (·.2) |>.mergeSort

/-- The commands that `gate/Main.lean` matches first in `cli`. -/
def commandsOf (main : String) : List String :=
  (main.splitOn "\n").filterMap (fun l =>
    ["  | \"", "  | [\""].findSome? fun p =>
      if l.startsWith p then ((l.drop p.length).toString.splitOn "\"").head? else none)
    |>.filter (!·.startsWith "--") |>.eraseDups |>.mergeSort

def table (ctx : Context) (paths : List String) : CheckM Unit := do
  expectEq "the table has no problem" (problems paths) []
  let suites := (names .suite paths ++ always).filter (!·.startsWith "eval/") |>.mergeSort
  expectEq "its suites are those of lake test" suites (ctx.discovered.map SuiteId.path).mergeSort
  expectEq "its cheat cases are those the corpus runs" (names .cheat paths)
    ((← CheatsRun.listCases (ctx.root / "eval" / "cheats")).map ("eval/cheats/" ++ ·)).mergeSort
  match AcceptAll.discover (← AcceptAll.folder (ctx.root / "examples/acme/Plugins").toString) with
  | .error e => expect "the plugins are listed" false e
  | .ok ps =>
    expectEq "its plugins are those accept --all judges" (names .plugin paths)
      (ps.map (s!"examples/acme/Plugins/{·}.lean")).mergeSort
  expectEq "its commands are those of gate/Main.lean" (commands.map (·.1)).mergeSort
    (commandsOf (← IO.FS.readFile (ctx.root / "gate/Main.lean")))
  for p in ["gate-test/MitosGateTest/Suite/New.lean", "tools/BenchTest/Suite/New.lean",
      "tools/PRTest/Suite/Sub/New.lean", "eval/mutants/MutantsTest/Suite/New.lean"] do
    expect s!"{p} without a row is a problem"
      (((problems (p :: paths)).head?.getD "").startsWith s!"{p} has no row")
  for (p, u) in [("eval/cheats/new/expect", "eval/cheats/new"),
      ("eval/fixtures/new/labels.tsv", "eval/fixtures/new"),
      ("examples/acme/Plugins/New.lean", "examples/acme/Plugins/New.lean")] do
    let paths := p :: "examples/acme/Models/New/Examples.lean" :: paths
    expect s!"{u} is a unit once its files are there"
      (problems paths == [] && (units paths).any (·.name == u))
  for p in ["gate-test/MitosGateTest/Suite/Extract.lean", "tests/contracts/extract.json",
      "gate/MitosGate/Worker.lean", "lean-toolchain",
      "eval/mutants/MutantsTest/Suite/Prepare.lean"] do
    let left := if p.startsWith "tests/" then paths.filter (!·.startsWith "tests/contracts/")
      else paths.filter (· != p)
    expect s!"the table is wrong without {p}" !(problems left).isEmpty

/-- The report on `c` and on `c` with the file `path` changed: whether each of `us` is unchanged. -/
def changed (c : Checkout) (path : String) (us : List String) : CheckM (List Bool) := do
  let edit (nodes : Std.HashMap String Node) (name : String) := match nodes[name]? with
    | some x => nodes.insert name { x with text := x.text ++ " " }
    | none => nodes
  let entries := (units c.paths).filter fun u => us.contains u.name
  let old ← UnitsCli.keys c entries
  let new ← UnitsCli.keys { c with nodes := edit (edit c.nodes path) (textOf path) } entries
  let kept := (same (old[·]?) (new[·]?) entries).map (·.name)
  return us.map kept.contains

def effects (c : Checkout) : CheckM Unit := do
  let suite (n : String) := s!"gate-test/MitosGateTest/Suite/{n}.lean"
  let us := [suite "WorkflowPins", suite "YamlViewProperty", "check/kernel",
    "examples/acme/Plugins/GoMod.lean", "eval/cheats/admit"]
  for (path, want) in
    [ ("gate/MitosGate/Vendor.lean", [true, true, true, true, true]),
      ("gate/MitosGate/UnitsCli.lean", [true, true, true, true, true]),
      ("gate/MitosGate/Workflow/CiPins.lean", [false, true, true, true, true]),
      ("gate/MitosGate/Sandbox.lean", [true, true, true, false, false]),
      ("gate/Main.lean", [false, true, true, false, false]),
      ("eval/cheats/admit/expect", [true, true, true, true, false]),
      ("examples/acme/Models/ToyRequire.lean", [true, true, true, true, false]),
      ("examples/acme/Models/GoMod/Tokens.lean", [true, true, true, false, true]),
      ("core/Mitos/Core/Lines.lean", [true, true, false, false, false]),
      ("gate-test/MitosGateTest/Driver.lean", [false, false, true, true, true]) ] ++
      shared.map (·, us.map fun _ => false) do
    expect s!"{path} is tracked" (c.paths.contains path)
    expectEq s!"which units keep their key after a change of {path}" (← changed c path us) want

/-- The module names in `text`, and other words. `Models.«..».` leads out of the models' folder. -/
def words (text : String) : List String :=
  ((text.replace "Models.«..»." "").split fun (c : Char) => !(c.isAlphanum || c == '_' || c == '.')).toList.map
    fun w => (w.dropEndWhile '.').toString

/-- A cheat case can be rejected only because its view lacks a file, and then it no longer tests the gate.
So a view holds every module of the checkout that its case names. -/
def cases (ctx : Context) (c : Checkout) : CheckM Unit := do
  let files := c.paths.filterMap fun p =>
    ["core/", "examples/acme/"].findSome? fun (d : String) =>
      if d.isPrefixOf p && p.endsWith ".lean" then
        some ((((p.drop d.length).dropEnd 5).toString.replace "/" "."), p) else none
  let files := Std.HashMap.ofList files
  let named (u : Entry) : IO (List String) := do
    let texts ← (c.paths.filter (u.name ++ "/").isPrefixOf).mapM fun p => IO.FS.readFile (ctx.root / p)
    return (texts.flatMap words).eraseDups.filterMap (files[·]?)
  let mut count := 0
  for u in units c.paths do
    unless "eval/cheats/".isPrefixOf u.name do continue
    let some i := input c.nodes.size (c.nodes[·]?) (unitName u.name)
      | expect s!"{u.name} has a key" false; continue
    let held := (plan c.paths i).filterMap (·.path?)
    let missing := (← named u).filter (!held.contains ·)
    count := count + (← named u).length
    unless missing.isEmpty do expectEq s!"{u.name} has every module that it names" missing []
  expect "the cheat cases name modules of the checkout" (count > 100) s!"{count}"
  let spec := "core/Mitos/Core/Spec.lean"
  expect s!"a case names {spec}" ((words "public import Mitos.Core.Spec.").any fun w => files[w]? == some spec)

@[mitos_suite]
def suite : Suite where
  module := this_module%
  run ctx := do
    let c ← UnitsCli.graph ctx.root
    table ctx c.paths
    cases ctx c
    let run := ((units c.paths).find? (·.name == "check/run")).toList.flatMap (·.needs) |>.filterMap
      fun | .command n => some n | _ => none
    expectContains "the runner lane may run the commands of its row"
      (← IO.FS.readFile (ctx.root / ".github/scripts/ci-lane.sh"))
      s!"run-tests-0) {UnitView.commandsVar}={" ".intercalate run} run_tests ;;"
    effects c
    let out ← Workspace.runGate ctx.root #["units", "report", ctx.root.toString, ctx.root.toString]
    expectEq "the report exits 0" out.exitCode 0
    let count := (units c.paths).length
    expectContains "the report counts every unit" out.stdout s!"units-report units={count} "
    let out ← Workspace.runGate ctx.root #["units", "check", ctx.root.toString]
    expectEq "units check accepts this checkout" out.exitCode 0
    IO.FS.withTempDir fun dir => do
      let git (args : Array String) : IO Unit := do
        let out ← IO.Process.output { cmd := "git", args := #["-C", dir.toString] ++ args }
        unless out.exitCode == 0 do throw <| IO.userError s!"git {args}: {out.stderr}"
      let row := "eval/mutants/MutantsTest/Suite/New.lean"
      git #["init", "-q"]
      IO.FS.createDirAll (dir / "eval/mutants/MutantsTest/Suite")
      IO.FS.writeFile (dir / row) ""
      git #["add", "-A"]
      let out ← Workspace.runGate ctx.root #["units", "check", dir.toString]
      expectEq "units check refuses a mutant suite without a row" out.exitCode 1
      expectContains "and names it" out.stderr s!"{row} has no row"
    let out ← Workspace.runGate ctx.root #["units", "report", ctx.root.toString]
    expectEq "a missing folder is a usage error" out.exitCode 2

end MitosGateTest.Suite.Units
