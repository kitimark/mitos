import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm
import MitosGate.RunLog.Runtime

namespace MitosGate.RunLog

abbrev Subperm {α : Type} (l₁ l₂ : List α) : Prop := List.Subperm l₁ l₂

theorem subperm_iff_count {α : Type} [BEq α] [LawfulBEq α] {l₁ l₂ : List α} :
    l₁.Subperm l₂ ↔ ∀ a, l₁.count a ≤ l₂.count a := by
  let := instDecidableEqOfLawfulBEq (α := α)
  simpa only [List.count, Bool.beq_eq_decide_eq] using
    (List.subperm_iff_count (l₁ := l₁) (l₂ := l₂))

theorem appendOnly_iff_subperm {base head : List String} :
    appendOnly base head = true ↔ base.Subperm head :=
  appendOnly_iff_count.trans List.subperm_iff_count.symm

theorem appendOnly_iff_perm_append {base head : List String} :
    appendOnly base head = true ↔ ∃ a, head.Perm (base ++ a) := by
  constructor
  · intro h
    obtain ⟨s, hs, hsub⟩ := appendOnly_iff_subperm.mp h
    obtain ⟨a, ha⟩ := hsub.exists_perm_append
    exact ⟨a, ha.trans (hs.append_right a)⟩
  · rintro ⟨a, ha⟩
    apply appendOnly_iff_count.mpr
    intro l
    rw [ha.count_eq l, List.count_append]
    exact Nat.le_add_right _ _

/-- **Union keeps the base.** The model of the `union` driver that merged day files until #113, an
assumption about git that is not proved here: when one side is the base plus lines `a` and the
other the base plus lines `b`, union keeps each base line once and every added line of each side,
so its result `r` is some order of `base ++ a ++ b`. The check no longer uses this. It is why an
append-only union kept every base line, and so why those files were safe to freeze as equality. -/
theorem union_appendOnly {base a b r : List String} (hunion : r.Perm (base ++ a ++ b)) :
    appendOnly base r = true :=
  appendOnly_iff_perm_append.mpr ⟨a ++ b, by rw [← List.append_assoc]; exact hunion⟩

theorem eq_of_nodup_map {α β : Type} {g : α → β} {x y : α} {l : List α}
    (hd : (l.map g).Nodup) (hx : x ∈ l) (hy : y ∈ l) (hg : g x = g y) : x = y :=
  List.inj_on_of_nodup_map hd hx hy hg

theorem noDupKeys_eq_false_of_mem (f : String → Record) {r : List String} {l₁ l₂ : String}
    (h₁ : l₁ ∈ r) (h₂ : l₂ ∈ r) (hne : l₁ ≠ l₂) (hkey : (f l₁).key = (f l₂).key) :
    noDupKeys (r.map f) = false := by
  cases hd : noDupKeys (r.map f) with
  | false => rfl
  | true =>
    rw [noDupKeys_iff, List.map_map] at hd
    exact absurd (List.inj_on_of_nodup_map hd h₁ h₂ hkey) hne

theorem edit_then_union (f : String → Record) (p : List String) {l l' : String}
    (hne : l ≠ l') (hkey : (f l).key = (f l').key) {r : List String} (hl : l ∈ r) (hl' : l' ∈ r) :
    appendOnly (p ++ [l]) (p ++ [l']) = false ∧ noDupKeys (r.map f) = false :=
  ⟨appendOnly_edit p [] hne, noDupKeys_eq_false_of_mem f hl hl' hne hkey⟩

end MitosGate.RunLog
