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

def modeLint : String := "lint"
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

/-- The cases that a run judges when it may leave out `skipped`: all others, and the first few of `skipped` when
fewer than `n` others are left, so that each of `n` shards has a case. -/
def kept (n : Nat) (names skipped : List String) : List String :=
  names.filter fun c => !(skipped.drop (n - (names.filter (!skipped.contains ·)).length)).contains c

/-- **A case that is not judged is one that the run may skip.** -/
theorem mem_skipped_of_not_mem_kept (h : c ∈ names) (hk : c ∉ kept n names skipped) : c ∈ skipped := by
  simp only [kept, List.mem_filter, h, true_and, Bool.not_eq_true', Bool.not_eq_false,
    List.contains_iff_mem] at hk
  exact List.mem_of_mem_drop hk

theorem kept_sublist (n : Nat) (names skipped : List String) : (kept n names skipped).Sublist names :=
  List.filter_sublist

theorem kept_nil (n : Nat) (names : List String) : kept n names [] = names := by simp [kept]

/-- **No shard is empty** when the skipped names are cases, each once, and the corpus has a case for each shard. -/
theorem le_length_kept (hn : names.Nodup) (hs : skipped.Nodup) (sub : ∀ c ∈ skipped, c ∈ names)
    (h : n ≤ names.length) : n ≤ (kept n names skipped).length := by
  have out (l : List String) (hl : l.Nodup) (hsub : ∀ c ∈ l, c ∈ names) :
      (names.filter fun c => !l.contains c).length + l.length = names.length := by
    have e : (names.filter l.contains).Perm l :=
      (List.perm_ext_iff_of_nodup (hn.filter _) hl).2 fun c => by
        simpa [List.mem_filter] using hsub c
    rw [← e.length_eq, Nat.add_comm, ← List.length_append, (List.filter_append_perm l.contains names).length_eq]
  have a := out skipped hs sub
  have b := out (skipped.drop (n - (names.filter (!skipped.contains ·)).length))
    (hs.sublist (List.drop_sublist _ _)) fun c hc => sub c (List.mem_of_mem_drop hc)
  rw [List.length_drop] at b
  unfold kept
  omega

/-- The case that a `--skip` names by its folder in `eval/cheats/`, as the table of CI units does. -/
def skipName (path : String) : Option String :=
  (path.dropPrefix? "eval/cheats/").map (·.toString)

/-- Why a run cannot leave out `skipped`. -/
def skipProblem (names skipped : List String) : Option String :=
  if !skipped.Nodup then some "a cheat case is skipped twice"
  else (skipped.find? (!names.contains ·)).map (s!"no cheat case to skip is called {·}")

theorem skipProblem_eq_none :
    skipProblem names skipped = none ↔ skipped.Nodup ∧ ∀ c ∈ skipped, c ∈ names := by
  unfold skipProblem
  split <;> simp_all

namespace Fixture

#guard kept 3 ["a", "b", "c", "d", "e"] ["b"] == ["a", "c", "d", "e"]
#guard kept 3 ["a", "b", "c", "d", "e"] ["e", "b", "a"] == ["c", "d", "e"]
#guard kept 3 ["a", "b", "c", "d"] ["a", "b", "c", "d"] == ["a", "b", "c"]
#guard kept 3 ["a", "b"] ["a"] == ["a", "b"]
#guard skipName "eval/cheats/admit" == some "admit" && skipName "examples/acme/Plugins/A.lean" == none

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
