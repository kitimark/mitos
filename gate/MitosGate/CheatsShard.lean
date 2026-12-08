module

public import MitosGate.Base.Text
public import MitosGate.IndexMod
import all MitosGate.Base.Text
import all Init.Data.Repr
import all Init.Data.String.Defs

@[expose] public section

namespace MitosGate.CheatsShard

open MitosGate.Base.Text
open MitosGate.IndexMod

def modeFull : String := "full"
def modeComparator : String := "comparator"
def failNeedle : String := "<-- FAIL"
def failMark : String := "  " ++ failNeedle

def allBehave (n : Nat) : String := s!"cheat corpus: all {n} cases behave as expected"

export MitosGate.IndexMod (Shard firstEmpty firstEmpty_none_iff)

inductive RunRefusal
  | noCases
  | emptyShard (k : Nat)
  deriving DecidableEq, Repr

def RunRefusal.text : RunRefusal → String
  | .noCases => "no cheat cases in the case directory"
  | .emptyShard k =>
    s!"shard {k} would be empty, and mitos-gate cheats with no names runs the whole corpus"

def selection (names : List String) (s : Shard) : Except RunRefusal (List String) :=
  if names.isEmpty then .error .noCases
  else
    match firstEmpty names s.modulus with
    | some k => .error (.emptyShard k)
    | none => .ok (byMod names s.modulus s.residue)

def renderCaseList (names : List String) : String :=
  if names.isEmpty then "" else String.intercalate "\n" names ++ "\n"

def parseCaseList (txt : String) : List String :=
  let ls := linesOf txt
  match ls.getLast? with
  | some "" => ls.dropLast
  | _ => ls

theorem selection_error_empty {s : Shard} :
    selection [] s = .error .noCases := by
  simp [selection]

theorem selection_ok_of_count {names : List String} {s : Shard} (hne : names ≠ [])
    (hempty : ∀ k, k < s.modulus → byMod names s.modulus k ≠ []) :
    selection names s = .ok (byMod names s.modulus s.residue) := by
  have hfind : firstEmpty names s.modulus = none :=
    (firstEmpty_none_iff s.modulus_pos).2 hempty
  simp [selection, hne, List.isEmpty_iff, hfind]

namespace Fixture

def modAndRes : Option Shard → Option (Nat × Nat)
  | some s => some (s.modulus, s.residue)
  | none => none

theorem parseShardAcceptsMatrix :
    modAndRes (Shard.parse "0/3") = some (3, 0) ∧
      modAndRes (Shard.parse "1/3") = some (3, 1) ∧
      modAndRes (Shard.parse "2/3") = some (3, 2) ∧
      Shard.parse "3/3" = none ∧ Shard.parse "0/0" = none ∧
      Shard.parse "k/3" = none ∧ Shard.parse "0/3/1" = none := by
  decide

def three : List String := ["one", "three", "two"]

theorem roundtripThree :
    parseCaseList (renderCaseList three) = three := by
  decide

theorem shortDirectoryFindsEmptyResidue :
    firstEmpty ["one", "two"] 3 = some 2 := by
  decide

end Fixture

end MitosGate.CheatsShard
