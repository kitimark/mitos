import Mitos.Impl.Snapshot
import Mitos.Core.Snapshot.ObligationExamples

namespace Mitos.Refute
open Mitos Mitos.Snapshot

/-- A snapshot with one file, which was skipped. -/
def s (path : String) : Snapshot :=
  Examples.withFiles [⟨some "GoMod", "shop", path, .skipped .tooLarge (some .source)⟩]

/-- The file's line is the last one, and it holds no number. The digits of the manifest's numbers do
not compute in a proof. -/
theorem ends (path : String) : (s path).encoding = JsonText.encoding (jManifest (s "a")) ++
    JsonText.encoding (jFile ⟨some "GoMod", "shop", path, .skipped .tooLarge (some .source)⟩) := by
  change _ ++ (_ ++ ByteArray.empty) = _
  rw [ByteArray.append_empty]; rfl

/-- It writes the same bytes whichever file was skipped. -/
theorem write_exact : ¬ WriteExact Impl.Snapshot.write := fun h => by
  have ha := (h (s "a") _).2 ⟨by decide +kernel, rfl⟩
  have hb := (h (s "b") _).2 ⟨by decide +kernel, rfl⟩
  have hw : Impl.Snapshot.write (s "a") = Impl.Snapshot.write (s "b") := rfl
  rw [ha, hb] at hw
  have hw := congrArg (·.data.toList) (Option.some.inj hw)
  simp only [ends, ByteArray.data_append, Array.toList_append] at hw
  exact absurd (List.append_cancel_left hw) (by decide +kernel)

end Mitos.Refute
