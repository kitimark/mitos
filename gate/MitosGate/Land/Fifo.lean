module

public import Init.Data.List.MinMax
public import Init.Data.List.Sort.Lemmas

@[expose] public section

namespace MitosGate.Land.Fifo

set_option warningAsError true

structure CheckedAuthorizationRun where
  validCommentId : Nat
  otherValidCommentIds : List Nat := []

def CheckedAuthorizationRun.commentIds (run : CheckedAuthorizationRun) : List Nat :=
  run.validCommentId :: run.otherValidCommentIds

def CheckedAuthorizationRun.firstValid (run : CheckedAuthorizationRun) : Nat :=
  run.commentIds.min (List.cons_ne_nil _ _)

inductive TurnStatus (Wait : Type) where
  | ready
  | waiting (reason : Wait)

inductive CheckedAdmission (Wait Blocker : Type) where
  | active (pr : Nat) (currentRun : CheckedAuthorizationRun) (status : TurnStatus Wait)
  | humanBlocked (pr : Nat) (reason : Blocker)

structure Turn (Wait : Type) where
  pr : Nat
  firstValidCommentId : Nat
  status : TurnStatus Wait

def CheckedAdmission.turn? : CheckedAdmission Wait Blocker → Option (Turn Wait)
  | .active pr run status => some ⟨pr, run.firstValid, status⟩
  | .humanBlocked _ _ => none

def CheckedAdmission.blocker? : CheckedAdmission Wait Blocker → Option (Nat × Blocker)
  | .active .. => none
  | .humanBlocked pr reason => some (pr, reason)

structure Selection (Wait Blocker : Type) where
  activeLine : List (Turn Wait)
  humanBlocked : List (Nat × Blocker)

def select (admissions : List (CheckedAdmission Wait Blocker)) : Selection Wait Blocker where
  activeLine := (admissions.filterMap CheckedAdmission.turn?).mergeSort
    (fun a b => a.firstValidCommentId ≤ b.firstValidCommentId)
  humanBlocked := admissions.filterMap CheckedAdmission.blocker?

def Selection.front (selection : Selection Wait Blocker) : Option (Turn Wait) :=
  selection.activeLine.head?

def Selection.writerCandidate (selection : Selection Wait Blocker) : Option (Turn Wait) :=
  selection.front.filter fun turn =>
    match turn.status with
    | .ready => true
    | .waiting _ => false

theorem CheckedAuthorizationRun.firstValid_mem (run : CheckedAuthorizationRun) :
    run.firstValid ∈ run.commentIds := List.min_mem _

theorem CheckedAuthorizationRun.firstValid_le {run : CheckedAuthorizationRun} {id : Nat}
    (h : id ∈ run.commentIds) : run.firstValid ≤ id := List.min_le_of_mem h

theorem CheckedAuthorizationRun.repeat_keeps_firstValid (run : CheckedAuthorizationRun)
    (id : Nat) (h : run.firstValid ≤ id) :
    {run with otherValidCommentIds := id :: run.otherValidCommentIds}.firstValid = run.firstValid := by
  apply Nat.le_antisymm
  · apply CheckedAuthorizationRun.firstValid_le
    simpa [commentIds, List.mem_cons, or_left_comm, or_assoc] using
      Or.inr (a := run.firstValid = id) run.firstValid_mem
  · apply (List.le_min_iff _).2
    intro previous hp
    simp only [commentIds, List.mem_cons] at hp
    rcases hp with ha | ha | ha
    · exact ha ▸ run.firstValid_le (by simp [commentIds])
    · exact ha ▸ h
    · exact run.firstValid_le (List.mem_cons_of_mem _ ha)

theorem mem_activeLine {admissions : List (CheckedAdmission Wait Blocker)} {turn : Turn Wait} :
    turn ∈ (select admissions).activeLine ↔
      ∃ admission ∈ admissions, CheckedAdmission.turn? admission = some turn := by
  change turn ∈ List.mergeSort _ _ ↔ _
  rw [List.mem_mergeSort, List.mem_filterMap]

theorem humanBlocked_leaves_activeLine
    (before after : List (CheckedAdmission Wait Blocker)) (pr : Nat) (reason : Blocker) :
    (select (before ++ .humanBlocked pr reason :: after)).activeLine =
      (select (before ++ after)).activeLine := by
  simp [select, List.filterMap_cons, CheckedAdmission.turn?]

theorem activeLine_fifo (admissions : List (CheckedAdmission Wait Blocker)) :
    (select admissions).activeLine.Pairwise (fun a b => a.firstValidCommentId ≤ b.firstValidCommentId) := by
  change (List.mergeSort _ _).Pairwise _
  simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
    (le := fun (a b : Turn Wait) => decide (a.firstValidCommentId ≤ b.firstValidCommentId))
    (fun _ _ _ hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => Bool.or_eq_true_iff.mpr ((Nat.le_total a.firstValidCommentId b.firstValidCommentId).imp
      decide_eq_true decide_eq_true)) (admissions.filterMap CheckedAdmission.turn?)

theorem front_is_earliest {admissions : List (CheckedAdmission Wait Blocker)} {front turn : Turn Wait}
    (hfront : (select admissions).front = some front) (hturn : turn ∈ (select admissions).activeLine) :
    front.firstValidCommentId ≤ turn.firstValidCommentId := by
  obtain ⟨rest, hline⟩ := List.head?_eq_some_iff.mp hfront
  have ordered := activeLine_fifo admissions
  rw [hline, List.pairwise_cons] at ordered
  rw [hline, List.mem_cons] at hturn
  rcases hturn with rfl | hturn
  · exact Nat.le_refl _
  · exact ordered.1 _ hturn

theorem writerCandidate_eq_some {selection : Selection Wait Blocker} {turn : Turn Wait} :
    selection.writerCandidate = some turn ↔ selection.front = some turn ∧ turn.status = .ready := by
  cases turn with
  | mk _ _ status => cases status <;> simp [Selection.writerCandidate]

end MitosGate.Land.Fifo
