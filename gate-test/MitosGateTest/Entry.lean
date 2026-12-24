module

public import MitosGate.UnitView
public import MitosGateTest.Discover
public import MitosGateTest.Driver

@[expose] public section

/-!
What every `@[mitos_suite]` driver does, given its layout: build the suites (`Discover.buildSuites`),
load them (`Discover.find`) and run `MitosGateTest.Driver` on them. `MitosGateTest.Main` runs it for
`lake test`, and `eval/mutants/MutantsTest.lean` for `lake --dir eval/mutants test`. Both take the
options of `MitosGateTest.Plan`.

After `mitos-gate units plan`, each suite runs in a process of its own with only the files that it declares
(`MitosGate.UnitView`): `alone` starts this driver again with `--unit`, and `unit` answers it. The
suites in `Units.always` run in the first process.
-/

namespace MitosGateTest.Entry

open MitosGate

/-- Run the suite `s` with only its declared files, or in this process when its plan says so. The other
process writes its run to a file, and when it writes none the suite has one failed check. -/
def alone (ctx : Context) (s : Suite) : IO Driver.Ran :=
  UnitView.within ctx.root s.path fun _ view => do
    if view.isEmpty then return ← Driver.runSuite ctx s
    IO.FS.withTempDir fun dir => do
      let file := dir / "ran.json"
      let words := view ++
        #[(← IO.appPath).toString, "--unit", s.module.toString, toString ctx.jobs, file.toString]
      let out ← Workspace.runProc words[0]! (words.drop 1)
      if out.exitCode == 0 then
        if let .ok r := Lean.Json.parse (← IO.FS.readFile file) >>= Lean.fromJson? then return r
      return Driver.lost s!"its process ended with exit {out.exitCode}: {out.stdout}{out.stderr}"
        (← IO.monoMsNow)

/-- The other end of `alone`, inside the view: run the suite of the module `name`, and write the run to
`file`. Exit 0 says that `file` is whole, not that the suite passed. -/
def unit (layout : Discover.Layout) (name jobs file : String) : IO UInt32 := do
  let root ← IO.currentDir
  match ← Discover.find layout root (view := true) with
  | .error ps =>
    for p in ps do IO.eprintln p
    return 1
  | .ok l =>
    let some s := l.suites.find? (·.module.toString == name)
      | IO.eprintln s!"{name} is not a suite here"; return 1
    let jobs := jobs.toNat?.getD 1
    let ctx : Context :=
      { root, discovered := l.suites.map (·.module), program := some l.env,
        imports := ← Std.Mutex.new (), jobs, slots := some (← Std.Semaphore.new (max 1 jobs)) }
    IO.FS.writeFile file (Lean.toJson (← Driver.runSuite ctx s)).compress
    return 0

/-- Run the suites of `layout` in the checkout that is the current directory. When one of them does
not build or load, print why, run none and exit 1. -/
def run (layout : Discover.Layout) (args : List String) : IO UInt32 := do
  if let ["--unit", name, jobs, file] := args then return ← unit layout name jobs file
  let root ← IO.currentDir
  let found ← try
      match ← Discover.buildSuites layout root with
      | some e => pure (.error [e])
      | none => Discover.find layout root (view := false)
    catch e => pure (.error [s!"the suites do not load: {e}"])
  match found with
  | .error ps =>
    for p in ps do IO.eprintln (MitosGate.ciLine s!"mitos-test: {p}")
    IO.eprintln "mitos-test: no suite ran"
    return 1
  | .ok l =>
    let views ← UnitView.enabled root
    Driver.run { root, suites := l.suites, program := some l.env, runId := ← IO.getEnv "GITHUB_RUN_ID",
                 start := if views then alone else Driver.runSuite } args

end MitosGateTest.Entry
