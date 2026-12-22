module

public import MitosGateTest.Discover
public import MitosGateTest.Driver

@[expose] public section

/-!
What every `@[mitos_suite]` driver does, given its layout: build the suites (`Discover.buildSuites`),
load them (`Discover.find`) and run `MitosGateTest.Driver` on them. `MitosGateTest.Main` runs it for
`lake test`, and `eval/mutants/MutantsTest.lean` for `lake --dir eval/mutants test`. Both take the
options of `MitosGateTest.Plan`.
-/

namespace MitosGateTest.Entry

/-- Run the suites of `layout` in the checkout that is the current directory. When one of them does
not build or load, print why, run none and exit 1. -/
def run (layout : Discover.Layout) (args : List String) : IO UInt32 := do
  let root ← IO.currentDir
  let found ← try
      match ← Discover.buildSuites layout root with
      | some e => pure (.error [e])
      | none => Discover.find layout root
    catch e => pure (.error [s!"the suites do not load: {e}"])
  match found with
  | .error ps =>
    for p in ps do IO.eprintln (MitosGate.ciLine s!"mitos-test: {p}")
    IO.eprintln "mitos-test: no suite ran"
    return 1
  | .ok l =>
    Driver.run { root, suites := l.suites, program := some l.env, runId := ← IO.getEnv "GITHUB_RUN_ID" } args

end MitosGateTest.Entry
