import Mitos.Impl.Snapshot
import Mitos.Core.Snapshot.ObligationExamples

namespace Mitos.Refute
open Mitos Mitos.Snapshot

/-- A snapshot with one file, which was skipped. -/
def s (path : String) : Snapshot :=
  Examples.withFiles [⟨some "GoMod", "shop", path, .skipped .tooLarge⟩]

/-- It writes the same bytes whichever file was skipped. -/
theorem write_exact : ¬ WriteExact Impl.Snapshot.write := fun h => by
  have ha := (h (s "a") _).2 ⟨by decide +kernel, rfl⟩
  have hb := (h (s "b") _).2 ⟨by decide +kernel, rfl⟩
  have hw : Impl.Snapshot.write (s "a") = Impl.Snapshot.write (s "b") := rfl
  rw [ha, hb] at hw
  exact absurd (Option.some.inj hw) (by decide +kernel)

end Mitos.Refute
