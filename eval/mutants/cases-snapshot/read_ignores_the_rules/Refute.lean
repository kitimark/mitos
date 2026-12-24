import Mitos.Impl.Snapshot
import Mitos.Core.Snapshot.ObligationExamples

namespace Mitos.Refute
open Mitos Mitos.Snapshot

def file : ByteArray := "{\"version\":5,\"rules\":2,".toUTF8

theorem read_rules : ¬ ReadRules Impl.Snapshot.read := by
  intro h
  have hr : Impl.Snapshot.read file = .error .malformed := by decide +kernel
  have := (h file 2).2 ⟨by decide, by decide, .empty, by decide +kernel⟩
  rw [hr] at this
  cases this

end Mitos.Refute
