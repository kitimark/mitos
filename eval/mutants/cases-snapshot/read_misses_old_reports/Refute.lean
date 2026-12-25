import Mitos.Impl.Snapshot
import Mitos.Core.Snapshot.ObligationExamples

namespace Mitos.Refute
open Mitos Mitos.Snapshot

/-- The end of an old report, which is `Examples.oldReport`. A case cannot compute with that one,
because the spec does not expose it. -/
def file : ByteArray := "{\"commit\":null,\"version\":4}\n".toUTF8

theorem file_version : OtherVersion 4 file := by
  refine ⟨by decide, .inr ⟨?_, ⟨"{\"commit\":null,".toUTF8, by
    rw [Examples.names.2.2.1]; decide +kernel⟩, by decide⟩⟩
  rintro m ⟨c, -, h⟩
  obtain ⟨r, hr⟩ := starts_iff.1 h
  have e : bytes "{\"version\":" = [123, 34, 118] ++ bytes "ersion\":" := by decide +kernel
  have o : file.data.toList.take 3 = [123, 34, 99] := by decide +kernel
  simp only [bytes_append, e, List.append_assoc] at hr
  rw [hr] at o
  simp at o

/-- What the reader says of a file whose start names no version, whatever its end is. -/
theorem refused : Impl.Snapshot.refusal? file = some .malformed := by
  have hn : Impl.Snapshot.number "{\"version\":".toUTF8 [44, 125] file = none := by decide +kernel
  simp only [Impl.Snapshot.refusal?, hn]
  split <;> rfl

theorem read_version : ¬ ReadVersion Impl.Snapshot.read := fun h => by
  have hr := (h file 4).2 file_version
  simp only [Impl.Snapshot.read, refused] at hr
  cases hr

end Mitos.Refute
