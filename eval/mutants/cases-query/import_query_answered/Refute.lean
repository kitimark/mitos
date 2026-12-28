import Mitos.Core.Respond.Examples
import Mitos.Impl.Respond

namespace Mitos.Refute
open Mitos Mitos.Query Mitos.Respond Mitos.Respond.Examples Mitos.Snapshot.Examples

def req : Request := ⟨"sha256:00", .impact (.repository "web") none, allScopes⟩

theorem answers : ∃ r, Impl.Respond.respond Go.view whole req = .result r := by
  have hm : Impl.Respond.missing Go.view whole = [] := by decide +kernel
  have hq : req.Ok := by decide
  exact ⟨_, by simp only [Impl.Respond.respond, hq, not_true_eq_false, ite_false, hm]; rfl⟩

theorem respond_refuses : ¬ RespondRefuses Impl.Respond.respond := fun h => by
  obtain ⟨r, hr⟩ := answers
  obtain ⟨m, hm⟩ := (h Go.view whole req whole_ok.1 (Go.view_ok _)).1.1 (by decide)
  exact nomatch hr.symm.trans hm

theorem respond_answers : ¬ RespondAnswers Impl.Respond.respond := fun h => by
  obtain ⟨r, hr⟩ := answers
  exact (h _ _ _ whole_ok.1 (Go.view_ok _) r hr).1

end Mitos.Refute
