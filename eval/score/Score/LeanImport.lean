module

public import Mitos.Core.Spec
public import Models.LeanImport

public section

namespace Score.LeanImport

open Mitos

/-- **The `LeanImport` model gives what core's rule table for Lean imports needs** (#1390): a file
with a header gap holds no import. `text` is the content of each file. So the observations are of one
revision of each repository, as a scan's are. Those of other models may stand among them. -/
theorem gapsAlone {ps : List Run.Placed} (text : LeanProvider.Loc → String)
    (h : ∀ p ∈ ps, p.obs.type ∈ Models.LeanImport.types.map (·.name) →
      Models.LeanImport.model.Holds (text (Rules.LeanImport.fileOf p)) p.obs) :
    Rules.LeanImport.GapsAlone ps := by
  intro g hg hgap p hp hf ht
  have hgap : g.obs.type = "lean.header-invalid" ∨ g.obs.type = "lean.header-unsupported" := by
    simpa [Rules.LeanImport.headerGaps] using hgap
  have hg := h g hg (by rcases hgap with h | h <;> simp [h, Models.LeanImport.types])
  have hp := h p hp (by simp [ht, Models.LeanImport.types])
  have := Models.LeanImport.gaps_alone hg hgap (hf ▸ hp)
  rw [this] at ht
  rcases hgap with h | h <;> simp [h] at ht

/-- The names on which that depends: the table asks about the observations of the model's type that has
a key, and its gap types are the model's. -/
theorem names_agree :
    (Models.LeanImport.types.filter (·.gap)).map (·.name) = Rules.LeanImport.headerGaps ∧
      ∀ p : Run.Placed, Rules.LeanImport.isImport p = true ↔ p.gap = false ∧
        p.obs.type ∈ (Models.LeanImport.types.filter (·.shapes.any (·.key.isSome))).map (·.name) := by
  refine ⟨by decide, fun p => ?_⟩
  have : (Models.LeanImport.types.filter (·.shapes.any (·.key.isSome))).map (·.name) =
      ["lean.import"] := by decide
  simp [this, Rules.LeanImport.isImport]

end Score.LeanImport
