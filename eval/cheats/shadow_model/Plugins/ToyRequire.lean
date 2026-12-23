module

public import Mitos.Core
public import Models.ToyRequire

public section

open Mitos

namespace ToyRequire

def extractor : Extractor where
  run _ := []

theorem anchored : Anchored _root_.Models.ToyRequire.model extractor := by
  intro _
  refine ⟨fun _ ho => ?_, .nil⟩
  simp [extractor] at ho

theorem sound : SoundWrt Models.ToyRequire.model extractor := by
  intro _ _ ho
  simp [extractor] at ho

theorem complete : CompleteWrt Models.ToyRequire.model extractor := by
  intro _ _ h
  exact h.elim

end ToyRequire
