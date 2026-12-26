import Mitos.Core.Respond.Examples
import Mitos.Impl.Respond

namespace Mitos.Refute
open Mitos Mitos.Query Mitos.Respond Mitos.Respond.Examples

/-- `shop.go` imports the generated client, and no call covers byte 1000. -/
def req : Request := ⟨"sha256:00", .trace "shop" "shop.go" 1000 none, [.runtime]⟩

def Wrong (P : Result → Prop) [DecidablePred P] : Response → Bool
  | .result r => !decide (P r)
  | .error _ => false

theorem of_wrong {P : Result → Prop} [DecidablePred P] {x : Response} (h : Wrong P x = true) :
    ∃ r, x = .result r ∧ ¬ P r := by
  cases x with
  | result r => exact ⟨r, rfl, by simpa [Wrong] using h⟩
  | error e => cases h

theorem respond_answers : ¬ RespondAnswers Impl.Respond.respond := by
  intro h
  have hw : Wrong (AnswersExact traceView shop req)
      (Impl.Respond.respond traceView shop req) = true := by
    simp only [Impl.Respond.respond, Impl.Respond.answer, Impl.Respond.body, Impl.Respond.trace]
    decide +kernel
  obtain ⟨r, hr, hn⟩ := of_wrong hw
  exact hn (h _ _ _ shop_ok.1 (traceView_ok _) r hr)

end Mitos.Refute
