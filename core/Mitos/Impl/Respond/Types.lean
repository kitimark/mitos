module

public import Mitos.Core.Respond.Obligation
public import Mitos.Impl.Rules.Index

@[expose] public section

/-! The records of `respond`. They have their own file because a mutant may edit only definitions
(`eval/mutants/Mutants/Lint.lean`). -/

namespace Mitos.Impl.Respond

open Mitos.Rules (Scan)
open Mitos.Impl.Rules (Asked Held Known)

/-- What the rules say of one question about one observation. The gaps are positions among those of
the result. -/
structure Said where
  derivations : List Rules.Derivation := []
  stops       : List Rules.Stop := []
  unlinked    : List Rules.Unlinked := []
  gaps        : List Nat := []

/-- A question, and the gaps of the result that could matter to it, each with its position. -/
structure Asking where
  asked : Asked
  gaps  : List (Nat × List Held)

end Mitos.Impl.Respond
