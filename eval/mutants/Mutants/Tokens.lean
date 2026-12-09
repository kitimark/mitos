module

public import Lean.Elab.Command
public import Mitos.Core.Spec
public import Mutants.Challenge
meta import Lean.Elab.Command
meta import Mutants.Challenge

@[expose] public section

open Lean Elab Command in
run_cmd do
  match Mutants.tokenProblems (Parser.getTokenTable (← getEnv)).values.toList with
  | [] => pure ()
  | ps => throwError "{"; ".intercalate ps}"
