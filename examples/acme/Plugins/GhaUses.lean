module

public import Mitos.Core
public import Models.GhaUses

public section

/-!
# The GhaUses plugin

`run` is the model's own `Models.GhaUses.observations`: the values that the model's line reader
`step` finds in the lines of the file. Soundness and completeness are the model's `holds_iff`, the
spans are the model's `observations_read`, and the file order is the model's `entries_pairwise`.
-/

open Mitos Models.GhaUses

namespace GhaUses

def extractor : Extractor := ⟨observations⟩

theorem run_eq (s : String) : extractor.run s = observations s := by
  rw [extractor]

theorem inFileOrder (s : String) : (extractor.run s).Pairwise (Before model.types) := by
  rw [run_eq, observations, List.pairwise_map]
  refine (entries_pairwise s).imp fun {a b} h => Before.of_lt fun x hx y hy => ?_
  cases Option.some.inj ((site_observation a).symm.trans hx)
  cases Option.some.inj ((site_observation b).symm.trans hy)
  exact h

theorem sound : SoundWrt model extractor := by
  intro s o ho
  rw [run_eq] at ho
  exact holds_iff.2 ho

theorem anchored : Anchored model extractor := by
  refine fun s => ⟨fun o ho => ?_, inFileOrder s⟩
  obtain ⟨e, -, rfl⟩ := sound s o ho
  rw [run_eq] at ho
  exact ⟨conforms e, observations_read ho⟩

theorem complete : CompleteWrt model extractor := by
  intro s o ho
  rw [run_eq]
  exact holds_iff.1 ho

end GhaUses
