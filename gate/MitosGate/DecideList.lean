module

public import Batteries.Data.List.Perm

@[expose] public section

namespace MitosGate.DecideList

def insertLine (x : String) : List String → List String
  | [] => [x]
  | y :: ys => if y < x then y :: insertLine x ys else x :: y :: ys

/-- `List.mergeSort` does not reduce under `decide`. -/
def sortStrings : List String → List String
  | [] => []
  | x :: xs => insertLine x (sortStrings xs)

def nodupList (xs : List String) : Bool :=
  decide (xs.Nodup)

/-- Coverage is membership, not a sorted spelling. `sortStrings` stays for the timing table. -/
def sameNames (a b : List String) : Bool :=
  nodupList a && nodupList b && a.length == b.length && a.all (b.contains)

theorem mem_iff_of_nodup_length_subset {a b : List String}
    (ha : a.Nodup) (hlen : a.length = b.length) (hsub : a ⊆ b) :
    ∀ x, x ∈ a ↔ x ∈ b := fun _ =>
  ((List.subperm_of_subset ha hsub).perm_of_length_le (Nat.le_of_eq hlen.symm)).mem_iff

theorem sameNames_iff (a b : List String) :
    sameNames a b = true ↔ a.Nodup ∧ b.Nodup ∧ ∀ x, x ∈ a ↔ x ∈ b := by
  constructor
  · intro h
    unfold sameNames at h
    rw [Bool.and_eq_true] at h
    rcases h with ⟨hrest, hall⟩
    rw [Bool.and_eq_true] at hrest
    rcases hrest with ⟨hnods, hlen⟩
    rw [Bool.and_eq_true] at hnods
    rcases hnods with ⟨ha, hb⟩
    have ha' : a.Nodup := by simpa [nodupList, decide_eq_true_eq] using ha
    have hb' : b.Nodup := by simpa [nodupList, decide_eq_true_eq] using hb
    have hlen' : a.length = b.length := by simpa [beq_iff_eq] using hlen
    have hsub : ∀ x, x ∈ a → x ∈ b := by
      simpa [List.all_eq_true, List.contains_iff_mem] using hall
    exact ⟨ha', hb', mem_iff_of_nodup_length_subset ha' hlen' hsub⟩
  · rintro ⟨ha, hb, hmem⟩
    have hlen : a.length = b.length :=
      List.Perm.length_eq ((List.perm_ext_iff_of_nodup ha hb).2 hmem)
    unfold sameNames
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simpa [nodupList, decide_eq_true_eq] using ha
    · simpa [nodupList, decide_eq_true_eq] using hb
    · simpa [beq_iff_eq] using hlen
    · simp [List.all_eq_true]
      intro x hx
      exact (hmem x).1 hx

def firstDup (xs : List String) : Option String :=
  xs.find? fun n => xs.count n > 1

theorem firstDup_none_iff_nodup (xs : List String) :
    firstDup xs = none ↔ xs.Nodup := by
  simp only [firstDup, List.find?_eq_none, decide_eq_true_eq, Nat.not_lt, List.nodup_iff_count]
  exact ⟨fun h x => if hx : x ∈ xs then h x hx else by simp [List.count_eq_zero.2 hx],
    fun h x _ => h x⟩

end MitosGate.DecideList
