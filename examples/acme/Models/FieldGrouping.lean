module

public import Mitos.Core

@[expose] public section

/-! How two occurrences in a golden file show that a field is grouped (`Mitos.Grouped`). -/

namespace Models

/-- Two occurrences in one golden file that take the field `n` from two places. -/
theorem grouped_of_starts {M : Mitos.Model} {ex : Mitos.ModelExamples} {t : Mitos.ObsType}
    {sh : Mitos.Shape} {n : String} {g : Mitos.GoldenFile} {a b : Mitos.Observation}
    (hg : g ∈ ex.golden) (ha : a ∈ g.observations) (hb : b ∈ g.observations) (hat : a.type = t.name)
    (hbt : b.type = t.name) (han : a.names = sh.fields) (hbn : b.names = sh.fields)
    (h : (a.field? n).map (·.span.start) ≠ (b.field? n).map (·.span.start)) :
    Mitos.Grouped M ex t sh n :=
  .inl ⟨g, hg, a, ha, b, hb, fun e => h (by rw [e]), hat, hbt, han, hbn, .inl fun e => h (by
    simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map (·.start)) e)⟩

/-- Every field is grouped when, for each, some golden file holds two occurrences that take it from
two places. `decide +kernel` checks that for all types at once. -/
theorem grouped_of_golden {M : Mitos.Model} {ex : Mitos.ModelExamples}
    (h : ∀ t ∈ M.types, ∀ sh ∈ t.shapes, ∀ n ∈ sh.fields, n ≠ t.site →
      ∃ g ∈ ex.golden, ∃ a ∈ g.observations, ∃ b ∈ g.observations, a ≠ b ∧ a.type = t.name ∧
        b.type = t.name ∧ a.names = sh.fields ∧ b.names = sh.fields ∧
        (a.field? n).map (·.span) ≠ (b.field? n).map (·.span)) :
    ∀ t ∈ M.types, ∀ sh ∈ t.shapes, ∀ n ∈ sh.fields, n ≠ t.site → Mitos.Grouped M ex t sh n := by
  intro t ht sh hsh n hn hne
  obtain ⟨g, hg, a, ha, b, hb, h1, h2, h3, h4, h5, h6⟩ := h t ht sh hsh n hn hne
  exact .inl ⟨g, hg, a, ha, b, hb, h1, h2, h3, h4, h5, .inl h6⟩

end Models
