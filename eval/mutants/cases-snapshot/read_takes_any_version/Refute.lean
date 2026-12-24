import Mitos.Impl.Snapshot
import Mitos.Core.Snapshot.ObligationExamples

namespace Mitos.Refute
open Mitos Mitos.Snapshot

theorem read_version : ¬ ReadVersion Impl.Snapshot.read := by
  intro h
  have hr : Impl.Snapshot.read "{\"version\":6}".toUTF8 = .error .malformed := by decide +kernel
  have := (h "{\"version\":6}".toUTF8 6).2
    ⟨by decide, .inl ⟨⟨"}", by simp, .empty, by decide +kernel⟩, by decide⟩⟩
  rw [hr] at this
  cases this

end Mitos.Refute
