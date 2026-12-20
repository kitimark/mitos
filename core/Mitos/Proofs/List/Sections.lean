module

public import Mathlib.Data.List.Sections
public import Mathlib.Data.List.Nodup

/-!
# `Nodup` of `List.sections`

A list of lists whose members have no duplicates has sections with no duplicates. #1311 plans the
derivations of a link rule of arity `n` as a filter of `List.sections (List.replicate n fs)`, and
its `Nodup` statements cite this lemma. Mathlib has no such lemma at the pin (#1336).
-/

@[expose] public section

namespace List

variable {α : Type*}

/-- Each section of `l :: L` is one element of `l` before one section of `L`. Different sections
of `L` give disjoint blocks, and inside a block `cons` is injective. -/
theorem Nodup.sections {L : List (List α)} (h : ∀ l ∈ L, l.Nodup) : L.sections.Nodup := by
  induction L with
  | nil => exact nodup_singleton _
  | cons l L ih =>
    have hl : l.Nodup := h l mem_cons_self
    have hL : L.sections.Nodup := ih fun l' hl' => h l' (mem_cons_of_mem _ hl')
    rw [List.sections, nodup_flatMap]
    refine ⟨fun s _ => hl.map fun _ _ he => (cons.inj he).1, ?_⟩
    refine hL.imp fun {s t} hst => ?_
    intro x hxs hxt
    obtain ⟨a, _, rfl⟩ := mem_map.1 hxs
    obtain ⟨b, _, hb⟩ := mem_map.1 hxt
    exact hst (cons.inj hb).2.symm

example : [[1, 2], [3, 4]].sections.Nodup := Nodup.sections (by decide)
example : [[1, 2], [3, 4]].sections.Nodup := by decide
example : [[1, 2], [3], [4, 5, 6]].sections.length = 6 := by decide
example : ¬ [[1, 1], [2]].sections.Nodup := by decide
example : ([] : List (List Nat)).sections.Nodup := Nodup.sections (by simp)

end List
