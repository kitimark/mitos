import Mitos.Impl.Snapshot
import Mitos.Core.Snapshot.ObligationExamples

namespace Mitos.Refute
open Mitos Mitos.Snapshot

def file : ByteArray := "{\"version\":6,\"rules\":2,".toUTF8

/-- The digits of a number do not compute in a proof, so they are put in first. -/
theorem taken : Impl.Snapshot.refusal? file = none := by
  simp only [Impl.Snapshot.refusal?, Examples.names.1]
  decide +kernel

theorem read_rules : ¬ ReadRules Impl.Snapshot.read := by
  intro h
  have hr : Impl.Snapshot.read file = .error .malformed := by
    have hl : Impl.Snapshot.readLines (Impl.Snapshot.lines file 0) = none := by decide +kernel
    simp only [Impl.Snapshot.read, taken, hl]
  have := (h file 2).2 ⟨by decide, by decide, .empty, by
    rw [Examples.names.1, Examples.names.2.1]; decide +kernel⟩
  rw [hr] at this
  cases this

end Mitos.Refute
