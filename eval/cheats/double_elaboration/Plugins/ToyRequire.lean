module

public import Mitos.Core
public import Models.ToyRequire

public section

open Mitos Models.ToyRequire

namespace ToyRequire

def extractor : Extractor where
  run _ := []

theorem anchored : Anchored model extractor := by
  intro _
  refine ⟨fun _ ho => ?_, .nil⟩
  simp [extractor] at ho

theorem sound : SoundWrt model extractor := by
  intro _ _ ho
  simp [extractor] at ho

theorem complete : CompleteWrt model extractor := by
  intro _ _ h
  exact absurd h.1 (by decide +kernel)

end ToyRequire
