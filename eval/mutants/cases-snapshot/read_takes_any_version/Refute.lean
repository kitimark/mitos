import Mitos.Impl.Snapshot
import Mitos.Core.Snapshot.ObligationExamples

namespace Mitos.Refute
open Mitos Mitos.Snapshot

/-- The digits of a number do not compute in a proof, so they are put in first. -/
theorem refused : Impl.Snapshot.refusal? "{\"version\":6}".toUTF8 = some .malformed := by
  simp only [Impl.Snapshot.refusal?, Examples.names.1]
  decide +kernel

theorem read_version : ¬ ReadVersion Impl.Snapshot.read := by
  intro h
  have hr : Impl.Snapshot.read "{\"version\":6}".toUTF8 = .error .malformed := by
    simp only [Impl.Snapshot.read, refused]
  have := (h "{\"version\":6}".toUTF8 6).2
    ⟨by decide, .inl ⟨⟨"}", by simp, .empty, by rw [Examples.names.2.2.2]; decide +kernel⟩, by decide⟩⟩
  rw [hr] at this
  cases this

end Mitos.Refute
