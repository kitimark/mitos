module

public import Mitos.Impl.Rules.LeanImport

@[expose] public section

/-! The indexed table of the Lean imports is that of the spec, so every theorem about the answers of
one is about the other. -/

namespace Mitos.Impl.Rules.LeanImport

open Mitos.LeanProvider
open Mitos.Run (Placed)

theorem known_eq (c : Context) : known c = ⟨c, c.files.contains⟩ := by
  simp only [known, Std.HashSet.contains_ofList]

theorem builds_eq (c : Context) (f : Loc) : (known c).builds f = c.builds f := by
  rw [known_eq]; rfl

theorem reasons_eq (c : Context) (p : Placed) :
    (known c).reasons p = Mitos.Rules.LeanImport.reasons c p := by
  rw [known_eq]; rfl

/-- A library of the context is a witness exactly when it maps the module to a known file. -/
theorem contains_witnesses {c : Context} {t : Target} (ht : t ∈ Mitos.Rules.LeanImport.libs c)
    (m : Module) : (c.witnesses m).contains (t, t.file m) =
      (supported m && t.maps m && c.files.contains (t.file m)) := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, Context.mem_witnesses, Target.moduleOf_eq_some,
    Bool.and_eq_true]
  tauto

theorem rule_eq {c : Context} {t : Target} (ht : t ∈ Mitos.Rules.LeanImport.libs c) :
    (known c).rule t = Mitos.Rules.LeanImport.rule c t := by
  simp only [known_eq, Known.rule, Mitos.Rules.LeanImport.rule, contains_witnesses ht]

theorem unsettled_eq (c : Context) :
    (known c).unsettled = Mitos.Rules.LeanImport.unsettled c := by
  simp only [Known.unsettled, Mitos.Rules.LeanImport.unsettled, reasons_eq]

/-- **The table is that of the spec.** -/
theorem table_eq (cs : List Context) : table cs = Mitos.Rules.LeanImport.table cs := by
  have hr : ∀ c, (Mitos.Rules.LeanImport.libs c).map (known c).rule =
      (Mitos.Rules.LeanImport.libs c).map (Mitos.Rules.LeanImport.rule c) :=
    fun c => List.map_congr_left fun _ => rule_eq
  simp only [table, tableOf, Mitos.Rules.LeanImport.table, Mitos.Rules.Table.mk.injEq, and_true]
  refine ⟨?_, ?_, trivial, ?_⟩
  · funext q
    cases q <;> try rfl
    simp only [List.filter_map, List.flatMap_map]
    exact List.flatMap_congr fun c _ => hr c
  · funext q p
    cases q <;> try rfl
    simp only [List.any_map, Function.comp_def, builds_eq]
    rfl
  · funext q
    cases q <;> try rfl
    simp only [List.filter_map, List.map_map, Function.comp_def, unsettled_eq]
    rfl

theorem noContext_eq (cs : List Context) (ps : List Placed) :
    noContext cs ps = Mitos.Rules.LeanImport.noContext cs ps := by
  simp only [noContext, Mitos.Rules.LeanImport.noContext, List.any_map, Function.comp_def, builds_eq]

end Mitos.Impl.Rules.LeanImport
