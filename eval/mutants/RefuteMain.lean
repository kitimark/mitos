module

public import Mutants.Refute

open Mutants.Refute in
public def main (args : List String) : IO UInt32 := do
  match parseArgs args {} with
  | .ok cfg => run cfg
  | .error e =>
    IO.eprintln s!"mitos-refute: {e}\n{usage}"
    return 2
