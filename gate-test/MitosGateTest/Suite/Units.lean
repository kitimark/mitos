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

open MitosGate MitosGate.Workflow MitosGate.Workflow.UnitCache MitosGate.Workflow.Units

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
  let modules := ["GoMod/Reads.lean", "Shared/Go/Rows.lean"].map ("examples/acme/Plugins/" ++ ·)
  expect "the modules of a plugin are no units of their own"
    (problems (modules ++ paths) == [] && names .plugin (modules ++ paths) == names .plugin paths)
  for p in ["gate-test/MitosGateTest/Suite/Extract.lean", "tests/contracts/extract.json",
      "gate/MitosGate/Worker.lean", "lean-toolchain",
      "eval/mutants/MutantsTest/Suite/Prepare.lean"] do
    let left := if p.startsWith "tests/" then paths.filter (!·.startsWith "tests/contracts/")
      else paths.filter (· != p)
    expect s!"the table is wrong without {p}" !(problems left).isEmpty

/-- Every unit runs in a lane of a run on `main`, and in one of a pull request's run. -/
def lanes (ctx : Context) (paths : List String) : CheckM Unit := do
  for flag in ["--lanes", "--pr-lanes"] do
    let out ← IO.Process.run { cmd := (ctx.root / ".github/scripts/ci-lane.sh").toString, args := #[flag] }
    let there := out.splitOn "\n"
    let lost := (units paths).filter fun u => !(LaneResults.lanes u.name).any there.contains
    expectEq s!"each unit has a lane of {flag}" (lost.map (·.name)) []
    let used := (units paths).flatMap (LaneResults.lanes ·.name)
    -- `cli` is no unit: `cli_tests` of `ci-lane.sh` asks the diff whether it has to run.
    expectEq s!"each lane of {flag} but cli runs a unit" ((there.filter (· != "")).filter (!used.contains ·)) ["cli"]

/-- `units ledger` on this checkout: a green run, the same run red, and an old ledger that was cut. -/
def ledger (ctx : Context) : CheckM Unit := IO.FS.withTempDir fun dir => do
  let unit := "gate-test/MitosGateTest/Suite/Imports.lean"
  let update (old : String) (conclusion : String) (used := "-") : CheckM (String × List Ledger.Receipt) := do
    let jobs := ["accept-0", "lean-tests-0", "cheat-shard-0", "core"].map (s!"lane ({·})\t{conclusion}\n") ++
      [s!"gate\t{conclusion}\n"]
    IO.FS.writeFile (dir / "run") (s!"7\t1000\t{conclusion}\n" ++ String.join jobs)
    let root := ctx.root.toString
    let out ← Workspace.runGate ctx.root #["units", "ledger", "2000", (dir / old).toString,
      (dir / "new").toString, (dir / "missing").toString, (dir / "run").toString, root, used]
    expectEq s!"units ledger exits 0: {out.stderr}" out.exitCode 0
    let text ← IO.FS.readFile (dir / "new")
    expect "what it writes reads back" (Ledger.read text).isSome
    return (out.stdout, (Ledger.read text).getD [])
  let (_, green) ← update "none" "success"
  expect "a green lane gives its units a receipt" (green.any (·.unit == unit))
  expect "a lane that did not run gives none" !(green.any (·.unit == "check/kernel"))
  let missing := (← IO.FS.readFile (dir / "missing")).splitOn "\n"
  expect "and it is missing" (missing.contains "check/kernel")
  expect "a unit that passed is not missing" !(missing.contains unit)
  IO.FS.writeFile (dir / "old") (Ledger.render green)
  let (_, again) ← update "none" "success" (used := (dir / "old").toString)
  for n in [unit, "examples/acme/Plugins/GoMod.lean", "eval/cheats/admit"] do
    expect s!"{n}, which the run can have skipped, gets no receipt from it"
      (green.any (·.unit == n) && !again.any (·.unit == n))
  let some first := green.head? | return
  IO.FS.writeFile (dir / "one") (Ledger.render [first])
  let (_, rest) ← update "none" "success" (used := (dir / "one").toString)
  expectEq "the units that it cannot have skipped do" (rest.map (·.unit)) ((green.map (·.unit)).filter (· != first.unit))
  let (said, red) ← update "old" "failure"
  expectEq "a red lane empties the ledger" red []
  expectContains "and names the receipt" said s!"`{unit}` failed with the key that run 7 passed it with"
  let out ← Workspace.runGate ctx.root #["units", "shadow", (dir / "old").toString, (dir / "shadow").toString,
    (dir / "run").toString, ctx.root.toString, "-"]
  expectEq s!"units shadow exits 0: {out.stderr}" out.exitCode 0
  let line := (← IO.FS.readFile (dir / "shadow")).splitOn "\t"
  expectEq "a red lane that ran a unit with a receipt is a suspect" (line.drop 3)
    [toString green.length, "lane (accept-0), lane (lean-tests-0), lane (cheat-shard-0), lane (core)\n"]
  IO.FS.writeFile (dir / "cut") ((Ledger.render green).dropEnd 1).toString
  expect "a ledger that was cut does not read" (← UnitsCli.readLedger (dir / "cut")).isNone

/-- A tracked link is not followed: this one never ends. -/
def endlessLink (ctx : Context) : CheckM Unit := IO.FS.withTempDir fun dir => do
  for args in [#["init", "-q"], #["add", "-A"]] do
    if args[0]! == "add" then
      let out ← IO.Process.output { cmd := "ln", args := #["-s", "/dev/zero", (dir / "docs").toString] }
      expectEq "the link is there" out.exitCode 0
    let out ← IO.Process.output { cmd := "git", args := #["-C", dir.toString] ++ args }
    expectEq "git runs" out.exitCode 0
  let out ← Workspace.runGate ctx.root #["units", "report", dir.toString, dir.toString]
  expectEq "a checkout that tracks a link without an end is read" out.exitCode 0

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
      ("gate/MitosGate/Workflow/CiShape.lean", [false, true, true, true, true]),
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
  expectEq "the run/ suites run after a change of the code that checks their record"
    (← changed c "gate/MitosGate/SuitesRecord.lean" ["check/run", "check/gate-tests"]) [false, false]
  for u in (units c.paths).filter (·.name == "check/run") do
    let some i := input c.nodes.size (c.nodes[·]?) (unitName u.name) | expect "check/run has a key" false; continue
    let held := (plan c.paths i).filterMap (·.path?)
    expectEq "they depend on every file of run/ but this one"
      (c.paths.filter fun p => p.startsWith "run/" && !held.contains p) ["run/README.md"]

/-- Which changes make a suite run that `main`'s ledger holds a pass of. `Yaml.lean` is four imports below it. -/
def skipping (ctx : Context) (c : Checkout) : CheckM Unit := do
  let unit := "gate-test/MitosGateTest/Suite/WorkflowPins.lean"
  let other := "gate-test/MitosGateTest/Suite/Judgment.lean"
  let deep := "gate/MitosGate/Yaml.lean"
  let receipts := (← UnitsCli.named c).map fun (unit, key) => (⟨unit, key, 1000, 7⟩ : Ledger.Receipt)
  -- Each case computes the keys of the units in its ledger, so it gets only two.
  let few := receipts.filter fun r => [unit, other].contains r.unit
  expectEq "both have a receipt" few.length 2
  let edit (path : String) (f : Node → Node) : Checkout :=
    { c with nodes := [path, textOf path].foldl (fun m n => m.modify n f) c.nodes }
  let cases : List (String × Checkout × List Ledger.Receipt × Nat × Bool) :=
    [ ("nothing", c, few, 2000, true),
      ("a file that it does not reach", edit "core/Mitos/Core/Lines.lean" fun x => { x with text := x.text ++ " " },
        few, 2000, true),
      ("one byte of a module far below it", edit deep fun x => { x with text := x.text ++ " " }, few, 2000, false),
      ("a file mode", edit deep fun x => { x with mode := "100755" }, few, 2000, false),
      ("a new import", edit deep fun x => { x with deps := x.deps ++ ["gate/MitosGate/Vendor.lean"] },
        few, 2000, false),
      ("a missing module", { c with nodes := (c.nodes.erase deep).erase (textOf deep) }, few, 2000, false),
      ("an import cycle", edit deep fun x => { x with deps := x.deps ++ [unit] }, few, 2000, false),
      ("the code that makes the views", edit "gate/MitosGate/UnitView.lean" fun x => { x with text := x.text ++ " " },
        few, 2000, false),
      ("no receipt", c, few.filter (·.unit != unit), 2000, false),
      ("a receipt of another unit with its key", c, few.map fun r =>
        if r.unit == unit then { r with unit := other } else r, 2000, false),
      ("a receipt that expired", c, few, 1000 + Ledger.life, false) ]
  for (name, head, ledger, now, want) in cases do
    expectEq s!"whether the suite is skipped after: {name}" ((← UnitsCli.skips now ledger c head).contains unit) want
  let all ← UnitsCli.skips 2000 receipts c c
  -- CI deletes files that this lane does not read, so a unit such as `check/oracles` can have no key here.
  expectEq "with every receipt, every unit with a key is skipped" (all.toArray.qsort (· < ·))
    ((receipts.map (·.unit)).toArray.qsort (· < ·))
  expect "the suites that always run are not" !(always.any all.contains)
  IO.FS.withTempDir fun dir => do
    let ask (text : String) := do
      IO.FS.writeFile (dir / "ledger") text
      Workspace.runGate ctx.root #["units", "skip", (dir / "ledger").toString, "2000", ctx.root.toString,
        ctx.root.toString]
    let out ← ask (Ledger.render receipts)
    expectEq "units skip lists them" (out.exitCode, out.stdout) (0, String.join (all.map (· ++ "\n")))
    let out ← ask ((Ledger.render receipts).dropEnd 1).toString
    expectEq "units skip refuses a ledger that was cut" (out.exitCode != 0, out.stdout) (true, "")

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
    lanes ctx c.paths
    ledger ctx
    endlessLink ctx
    cases ctx c
    let run := ((units c.paths).find? (·.name == "check/run")).toList.flatMap (·.needs) |>.filterMap
      fun | .command n => some n | _ => none
    let lanes ← IO.FS.readFile (ctx.root / ".github/scripts/ci-lane.sh")
    for u in building do expectContains s!"a lane runs {u} with only its files" lanes s!" in_unit {u} "
    expectContains "the runner lane may run the commands of its row" lanes
      s!"run-tests-0) {UnitView.commandsVar}={" ".intercalate run} run_tests ;;"
    effects c
    skipping ctx c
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
