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
    ∀ x, x ∈ a ↔ x ∈ b := by
  intro x
  constructor
  · exact fun hx => hsub hx
  · intro hx
    cases Classical.em (x ∈ a) with
    | inl hmem => exact hmem
    | inr hna =>
      have hsub' : a ⊆ b.erase x := by
        intro y hy
        have hyx : y ≠ x := fun h => hna (h ▸ hy)
        exact (List.mem_erase_of_ne hyx).2 (hsub hy)
      have hle := List.Nodup.length_le_of_subset ha hsub'
      have hshort : (b.erase x).length = b.length - 1 := List.length_erase_of_mem hx
      have hle' : a.length ≤ b.length - 1 := by simpa [hshort] using hle
      have hpos : 1 ≤ b.length := List.length_pos_of_mem hx
      have hshrink : b.length ≤ b.length - 1 := by simpa [hlen] using hle'
      exact False.elim (Nat.lt_irrefl b.length
        (Nat.lt_of_le_of_lt hshrink (Nat.sub_lt hpos (Nat.succ_pos 0))))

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

private theorem count_le_one_of_nodup {xs : List String} (hnd : xs.Nodup) :
    ∀ x ∈ xs, xs.count x ≤ 1 := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hna, hnd'⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · have h0 : as.count x = 0 := List.count_eq_zero.mpr hna
      simp [h0]
    · have hne : (a == x) = false := beq_false_of_ne (fun h => hna (h ▸ hmem))
      simpa [List.count_cons, hne] using ih hnd' x hmem

private theorem nodup_of_count_le_one {xs : List String} (h : ∀ x ∈ xs, xs.count x ≤ 1) :
    xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons]
    constructor
    · intro hmem
      have hpos : 0 < as.count a := List.count_pos_iff.mpr hmem
      have hle : (a :: as).count a ≤ 1 := h a (List.mem_cons_self (a := a))
      rw [List.count_cons_self] at hle
      omega
    · apply ih
      intro x hx
      have hle : (a :: as).count x ≤ 1 := h x (List.mem_cons_of_mem a hx)
      rw [List.count_cons] at hle
      omega

theorem firstDup_none_iff_nodup (xs : List String) :
    firstDup xs = none ↔ xs.Nodup := by
  unfold firstDup
  rw [List.find?_eq_none]
  constructor
  · intro h
    apply nodup_of_count_le_one
    intro x hx
    have hgt := h x hx
    simp only [decide_eq_true_eq, gt_iff_lt, Nat.not_lt] at hgt
    exact hgt
  · intro hnd x hx
    have hle := count_le_one_of_nodup hnd x hx
    simp only [decide_eq_true_eq, gt_iff_lt, Nat.not_lt]
    exact hle

end MitosGate.DecideList
