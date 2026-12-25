module

public import MitosGate.UnitView
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
A CI unit in its view (`MitosGate.UnitView`): what it can read, write and run on a small checkout, and
the planted case: a real suite, run by the real driver, fails when its plan lacks a file that it reads.
-/

namespace MitosGateTest.Suite.UnitView

open MitosGate MitosGate.UnitView
open System (FilePath)

/-- Run the shell script `sh` as the unit `u` of `root`, and return its exit code and output. -/
def inView (root : FilePath) (sh : String) : IO (UInt32 × String) :=
  within root "u" fun _ view => do
    let words := view ++ #["bash", "-c", sh]
    let out ← Workspace.runProc words[0]! (words.drop 1) (timeoutMs := some 60000)
    return (out.exitCode, out.stdout)

def plan (root : FilePath) (unit : String) (items : List Item) : IO Unit :=
  Workspace.writeFile (planDir root) (unit ++ ".plan") (String.join (items.map (·.render ++ "\n")))

/-- A checkout with two modules that Lake built, and a text file. -/
def small (root : FilePath) : IO Unit := do
  for (path, text) in
    [("gate/A.lean", "a"), ("gate/B.lean", "b"), ("notes.txt", "note"), (".gitignore", ".lake/"),
      (".lake/build/lib/lean/A.olean", "A"), (".lake/build/lib/lean/B.olean", "B"),
      (".lake/build/ir/A.c", "c")] do
    Workspace.writeFile root path text
  discard <| Workspace.git root #["init", "-q"]
  discard <| Workspace.git root #["add", "-A"]
  discard <| Workspace.git root #["commit", "-qm", "all"]

def views (checkout : FilePath) : CheckM Unit := IO.FS.withTempDir fun dir => do
  let gate := Workspace.gateBin checkout
  let root ← IO.FS.realPath dir
  small root
  plan root "u" [.source "gate/A.lean", .text "gate/gone.lean", .command "lint"]
  expectEq "a view holds the declared files, at the path of the checkout"
    (← inView root s!"cd {root}; git ls-files; cat gate/A.lean") (0, "gate/A.lean\na")
  for path in ["gate/B.lean", "notes.txt", ".lake/build/lib/lean/B.olean", ".lake/units/plan/u.plan"] do
    expectEq s!"{path} is not there" (← inView root s!"test -e {root}/{path}") (1, "")
  let head ← Workspace.git root #["rev-parse", "HEAD"]
  expect "the commit of the checkout is not there" ((← inView root s!"git cat-file -e {head}").1 != 0)
  expectEq "what Lake built from a declared module is there"
    (← inView root "cat .lake/build/lib/lean/A.olean .lake/build/ir/A.c") (0, "Ac")
  expect "and is read-only" ((← inView root "echo x 2> /dev/null > .lake/build/lib/lean/A.olean").1 != 0)
  let run (c : String) := inView root s!"{gate} {c} 2> /dev/null"
  expectEq "a declared command of the gate runs" (← run "lint gate/A.lean").1 1
  expectEq "another does not" (← run "units check .") (2, "")
  let undeclared ← Workspace.runGate checkout #["units", "check", "."] (some root)
    #[(commandsVar, some "lint workflow")]
  expectEq "the helper that starts the gate gets a refusal" undeclared.exitCode 2
  expectContains "which names the command" undeclared.stderr "does not declare the command units"
  plan root "u" [.source "gate/A.lean", .text "gate/B.lean", .builds]
  expectEq "a file that is only text comes without what Lake built from it"
    (← inView root "cat gate/B.lean; test -e .lake/build/lib/lean/B.olean") (1, "b")
  expectEq "a unit that builds may write"
    (← inView root "echo x > .lake/build/lib/lean/A.olean; echo y > gate/A.lean; cat gate/A.lean") (0, "y\n")
  expectEq "and the checkout does not change"
    (← ["gate/A.lean", ".lake/build/lib/lean/A.olean"].mapM fun (p : String) => IO.FS.readFile (root / p)) ["a", "A"]
  plan root "u" [.whole]
  expectEq "a unit that runs in the whole checkout has no view" (← within root "u" fun _ view => pure view) #[]
  for (name, act) in [("a unit without a plan", within root "v" fun _ _ => pure ()),
      ("a line that is no line of a plan", do
        Workspace.writeFile (planDir root) "u.plan" "gate/A.lean\n"
        within root "u" fun _ _ => pure ())] do
    expect s!"{name} is an error" (← try act; pure false catch _ => pure true)
  expectEq "no view is left" ((← (root / ".lake/units").readDir).map (·.fileName)) #["plan"]

/-- The planted case. `Suite.LintRatchet` reads the cheat cases. -/
def planted (ctx : Context) : CheckM Unit := IO.FS.withTempDir fun dir => do
  let dir ← IO.FS.realPath dir
  let root ← IO.FS.realPath ctx.root
  let suite := "gate-test/MitosGateTest/Suite/LintRatchet.lean"
  -- The driver refuses a folder of suites that holds none.
  let suites := [suite, "tools/BenchTest/Suite/Hosted.lean", "tools/PRTest/Suite/Land.lean"]
  let folders := ["gate/", "gate-test/", "tools/", "core/", "eval/cheats/", ".github/", "lake"]
  for f in (← Workspace.git root #["ls-files"]).splitOn "\n" do
    if (suites.contains f || (f.splitOn "/Suite/").length == 1 && folders.any (·.isPrefixOf f)) &&
        (← (root / f).pathExists) then
      copyFile (root / f) (dir / f)
  copyFile (root / "lean-toolchain") (dir / "lean-toolchain")
  discard <| Workspace.git dir #["init", "-q"]
  discard <| Workspace.git dir #["add", "-A"]
  for d in [".lake/build", "core/.lake"] do
    if let some p := (dir / d).parent then IO.FS.createDirAll p
    Workspace.runOk "ln" #["-s", (root / d).toString, (dir / d).toString]
  IO.FS.removeFile (dir / "lakefile.toml")
  let out ← Workspace.runGate root #["units", "plan"] (some dir)
  expectEq "the plans are written" out.exitCode 0
  let env := #[("LEAN_PATH", some (((← IO.getEnv "LEAN_PATH").getD "").replace root.toString dir.toString))]
  let drive := Workspace.runProc (root / ".lake/build/bin/mitos-test").toString #["--suite", "LintRatchet"]
    (some dir) env (some 120000)
  let out ← drive
  expect "the suite passes with what it declares" (out.exitCode == 0) (out.stdout ++ out.stderr)
  let items ← read dir suite
  let case := "=eval/cheats/unguarded"
  expect "its plan has the file" (items.any (·.render == case))
  plan dir suite (items.filter (·.render != case))
  let out ← drive
  expectEq "it fails without one tracked file that it reads" out.exitCode 1
  expectContains "and says which" out.stdout "eval/cheats/unguarded"

@[mitos_suite]
def suite : Suite where
  module := this_module%
  run ctx := do
    views (← IO.FS.realPath ctx.root)
    planted ctx

end MitosGateTest.Suite.UnitView
