module

public import Mitos.Core.Spec.Rules
public import Mitos.Impl.Rules.Lookup

@[expose] public section

/-! The records of the resolver. They have their own file because a mutant may edit only definitions
(`eval/mutants/Mutants/Lint.lean`). -/

namespace Mitos.Impl.Rules

open Mitos.Rules
open Mitos.Run (Placed)

/-- Observations of one file that follow one another. -/
structure FileRun where
  repo : String
  path : String
  ps   : List Placed

structure Index where
  byType  : Lookup String
  byIdent : Lookup (String × String × String)
  /-- For some lists of types, their observations by file. -/
  byFile  : List (List String × List FileRun)

/-- A place that a walk along some steps got to. -/
inductive Visit where
  /-- The step after the chain, and whether the walk stopped there. -/
  | step (next : Rules.Step) (chain : List Placed) (stuck : Bool)
  | done (chain : List Placed)

/-- A gap, and the observations that it is about. -/
abbrev Held := Gap × List Placed

structure Known where
  ix   : Index
  /-- Without the observations of an AI, for the ways that close a debt. -/
  noAI : Index
  gaps : List Held

/-- What the table says about one question, and the gaps that could matter to it, each once. -/
structure Asked where
  question : Question
  asks  : Placed → Bool
  rules : List Rule
  debts : List Debt
  paths : List (List Rules.Step)
  gaps  : List Held

end Mitos.Impl.Rules
