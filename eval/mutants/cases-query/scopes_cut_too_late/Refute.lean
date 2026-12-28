import Mitos.Core.Respond.Examples
import Mitos.Impl.Respond

namespace Mitos.Refute
open Mitos Mitos.Query Mitos.Respond Mitos.Respond.Examples Mitos.Snapshot.Examples

/-- `shop`, where `s.proto` is a test. -/
def tested : Snapshot :=
  { shop with files := shop.files.map fun f => match f.outcome with
      | .read _ blob es => if ["s.proto"].contains f.path then
          { f with outcome := .read .test blob es } else f
      | _ => f }

def req : Request := ⟨"sha256:00", .trace "shop" "shop.go" 41 (some "prod"), [.runtime]⟩

def Wrong (P : Result → Prop) [DecidablePred P] : Response → Bool
  | .result r => !decide (P r)
  | .error _ => false

theorem of_wrong {P : Result → Prop} [DecidablePred P] {x : Response} (h : Wrong P x = true) :
    ∃ r, x = .result r ∧ ¬ P r := by
  cases x with
  | result r => exact ⟨r, rfl, by simpa [Wrong] using h⟩
  | error e => cases h

theorem snapshot_ok : tested.Ok := by decide +kernel

theorem respond_ok : ¬ RespondOk Impl.Respond.respond := by
  intro h
  have hw : Wrong Result.Ok
      (Impl.Respond.respond traceView tested req) = true := by
    simp only [Impl.Respond.respond, Impl.Respond.answer, Impl.Respond.body, Impl.Respond.trace,
      Impl.Respond.findings, Impl.Respond.depends, Impl.Respond.known, Impl.Respond.held,
      Impl.Rules.index, Impl.Rules.lookup_eq]
    decide +kernel
  obtain ⟨r, hr, hn⟩ := of_wrong hw
  exact hn (h _ _ _ snapshot_ok (traceView_ok _) r hr).1

theorem respond_answers : ¬ RespondAnswers Impl.Respond.respond := by
  intro h
  have hw : Wrong (AnswersExact traceView tested req)
      (Impl.Respond.respond traceView tested req) = true := by
    simp only [Impl.Respond.respond, Impl.Respond.answer, Impl.Respond.body, Impl.Respond.trace,
      Impl.Respond.findings, Impl.Respond.depends, Impl.Respond.known, Impl.Respond.held,
      Impl.Rules.index, Impl.Rules.lookup_eq]
    decide +kernel
  obtain ⟨r, hr, hn⟩ := of_wrong hw
  exact hn (h _ _ _ snapshot_ok (traceView_ok _) r hr)

end Mitos.Refute
