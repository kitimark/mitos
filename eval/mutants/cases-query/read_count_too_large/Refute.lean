import Mitos.Core.Query.Bound
import Mitos.Core.Respond.Examples
import Mitos.Impl.Respond

namespace Mitos.Refute
open Mitos Mitos.Query Mitos.Respond Mitos.Respond.Examples Mitos.Snapshot.Examples

def req : Request := ⟨"sha256:00", .providers, allScopes⟩

theorem answers : ∃ r, Impl.Respond.respond Go.view whole req = .result r ∧
    maxNumber < r.coverage.read := by
  have hm : Impl.Respond.missing Go.view whole = [] := by decide +kernel
  have hq : Takes req := by decide
  exact ⟨_, by simp only [Impl.Respond.respond, hq, not_true_eq_false, ite_false, hm]; rfl,
    Nat.lt_add_right _ (Nat.lt_succ_self _)⟩

theorem respond_coverage : ¬ RespondCoverage Impl.Respond.respond := by
  intro h
  obtain ⟨r, hr, hn⟩ := answers
  have hc := (h _ _ _ whole_ok.1 (Go.view_ok _) r hr).1
  have : r.coverage.read = 2 := hc.trans (by decide +kernel)
  rw [this] at hn
  exact absurd hn (by decide)

theorem respond_fits : ¬ RespondFits Impl.Respond.respond := by
  intro h
  obtain ⟨r, hr, hn⟩ := answers
  have hf := h _ _ _ whole_ok.1 (Go.view_ok _) r hr (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have hc := (Response.fits_iff _).1 hf r.coverage.read (by
    simp [encode, jResult, jCoverage, JsonText.Value.numbers, JsonText.Value.numbers.members])
  exact Nat.not_lt.2 hc hn

end Mitos.Refute
