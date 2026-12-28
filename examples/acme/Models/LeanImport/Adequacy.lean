module

public import Mitos.Core
public import Models.FieldGrouping
public import Models.GoldenExact
public import Models.LeanImport
public import Models.LeanImport.Examples

@[expose] public section

namespace Models.LeanImport

theorem exact : ∀ g ∈ model.examples.golden, ∀ o, model.Holds g.file o ↔ o ∈ g.observations :=
  exact_of_computed
    (fun s => (entries s.toList).map Entry.observation)
    (fun s o => by simp only [model, List.mem_map, eq_comm])
    (by
      repeat' refine List.forall_mem_cons.2 ⟨?_, ?_⟩
      all_goals decide +kernel)

/-- A type other than `lean.import` occurs at most once in a file. -/
theorem grouped_of_once {t : Mitos.ObsType} {sh : Mitos.Shape} {n : String}
    (h : t.name ≠ "lean.import") : Mitos.Grouped model model.examples t sh n := by
  refine .inr ?_
  rintro s _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hat hbt
  rw [entries_once ha hb (hat ▸ h) (hbt ▸ h)]

/-- The declared shapes of `lean.import`. -/
def importShapes : List Mitos.Shape := (types[0]?.map (·.shapes)).getD []

/-- `sixShapes` holds two imports of each declared shape, and no field of one stands where it stands
in the other. -/
theorem shapes_twice : ∀ sh ∈ importShapes, ∃ a ∈ sixShapes.observations,
    ∃ b ∈ sixShapes.observations, a.type = "lean.import" ∧ b.type = "lean.import" ∧
      a.names = sh.fields ∧ b.names = sh.fields ∧
      ∀ n ∈ sh.fields, (a.field? n).map (·.span.start) ≠ (b.field? n).map (·.span.start) := by
  have get {k : Nat} {o : Mitos.Observation} (h : sixShapes.observations[k]? = some o) :
      o ∈ sixShapes.observations := List.mem_of_getElem? h
  simp only [importShapes, types, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
    List.forall_mem_cons]
  exact ⟨⟨_, get (k := 0) rfl, _, get (k := 1) rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩,
    ⟨_, get (k := 2) rfl, _, get (k := 3) rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩,
    ⟨_, get (k := 4) rfl, _, get (k := 5) rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩,
    ⟨_, get (k := 6) rfl, _, get (k := 7) rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩,
    ⟨_, get (k := 8) rfl, _, get (k := 9) rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩,
    ⟨_, get (k := 10) rfl, _, get (k := 11) rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩,
    fun _ h => absurd h List.not_mem_nil⟩

theorem model.adequate : model.Adequate model.examples where
  typesOk := by decide
  exact := exact
  meant := by decide +kernel
  read := by
    intro g hg o ho
    obtain ⟨e, he, rfl⟩ := (exact g hg o).2 ho
    exact entries_read he
  conforms := by
    rintro s o ⟨e, he, rfl⟩
    exact conforms (entries_spec.1 e he).1
  siteUnique := by
    rintro s a b ⟨e, he, rfl⟩ ⟨e', he', rfl⟩ - h
    simp only [model, site_observation (entries_spec.1 e he).1,
      site_observation (entries_spec.1 e' he').1, Option.map_some, Option.some.injEq] at h
    rw [entries_unique he he' h]
  shown := by decide +kernel
  grouped := by
    intro t ht sh hsh n hn _
    simp only [model, types, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · obtain ⟨a, ha, b, hb, hat, hbt, han, hbn, h⟩ := shapes_twice sh hsh
      exact grouped_of_starts (.head _) ha hb hat hbt han hbn (h n hn)
    all_goals exact grouped_of_once (by decide)
  told_apart := by decide +kernel

end Models.LeanImport
