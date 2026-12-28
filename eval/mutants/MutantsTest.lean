module

public import MitosGateTest.Entry
public import MutantsTest.Support

/-!
The `lake test` driver of `eval/mutants/`, `testDriver` in `eval/mutants/lakefile.toml`:
`MitosGateTest.Entry` on the layout `Discover.mutants`, which holds the suites of
`eval/mutants/MutantsTest/Suite/`. Run it from the repository root. It takes the options of
`lake test`: `lake --dir eval/mutants test -- --jobs 2`, or `-- --suite Gen` for one suite.
It imports `MutantsTest.Support`, so the suites call the compiled code of the mutant runner.
-/

public def main (args : List String) : IO UInt32 :=
  MitosGateTest.Entry.run MitosGateTest.Discover.mutants args
