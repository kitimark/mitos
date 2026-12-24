import Mitos.Core.Respond.Examples
import Mitos.Impl.Respond

namespace Mitos.Refute
open Mitos Mitos.Query Mitos.Respond Mitos.Respond.Examples Mitos.Snapshot.Examples

/-- `whole` without the `go.mod` of `lib`, so nothing declares what `shop` requires. -/
def lone : Snapshot := { whole with files := whole.files.take 1 }

def req : Request := ⟨"sha256:00", .consumers none "x/lib", allScopes⟩

def Wrong (P : Result → Prop) [DecidablePred P] : Response → Bool
  | .result r => !decide (P r)
  | .error _ => false

theorem of_wrong {P : Result → Prop} [DecidablePred P] {x : Response} (h : Wrong P x = true) :
    ∃ r, x = .result r ∧ ¬ P r := by
  cases x with
  | result r => exact ⟨r, rfl, by simpa [Wrong] using h⟩
  | error e => cases h

theorem snapshot_ok : lone.Ok := by decide +kernel

theorem respond_answers : ¬ RespondAnswers Impl.Respond.respond := by
  intro h
  have hw : Wrong (AnswersExact Go.view lone req)
      (Impl.Respond.respond Go.view lone req) = true := by
    simp only [Impl.Respond.respond, Impl.Respond.answer, Impl.Respond.body, Impl.Respond.trace,
      Impl.Respond.findings, Impl.Respond.depends, Impl.Respond.known, Impl.Respond.held,
      Impl.Rules.index, Impl.Rules.lookup_eq]
    decide +kernel
  obtain ⟨r, hr, hn⟩ := of_wrong hw
  exact hn (h _ _ _ snapshot_ok (Go.view_ok _) r hr)

end Mitos.Refute
