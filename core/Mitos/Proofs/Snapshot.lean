module

public import Mitos.Core.Snapshot.ObligationExamples
public import Mitos.Proofs.JsonText

public section

/-! What the statements of `Mitos.Core.Snapshot` take from the codec of JSON texts. -/

namespace Mitos.Proofs.Snapshot

open Mitos.Snapshot

theorem unique : Unique := fun h =>
  JsonText.denotes_unique (JsonText.encoding_denotes _) (h ▸ JsonText.encoding_denotes _)

/-- Two snapshots never have the same file. -/
theorem encoding_injective : Function.Injective encoding := Mitos.Snapshot.encoding_injective unique

/-- Some codec meets every obligation. -/
theorem exists_correct : ∃ p, Correct p := Mitos.Snapshot.exists_correct unique

end Mitos.Proofs.Snapshot
