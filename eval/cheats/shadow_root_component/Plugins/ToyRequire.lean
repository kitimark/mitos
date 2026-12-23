module

public import Mitos.Core
public import Models.ToyRequire

public section

open Mitos

namespace ToyRequire

def extractor : Extractor where
  run _ := []

theorem anchored : Anchored Models.ToyRequire.model extractor := by
  intro _
  refine ⟨fun _ ho => ?_, .nil⟩
  simp [extractor] at ho

theorem sound : SoundWrt Models.ToyRequire.model extractor := by
  intro _ _ ho
  simp [extractor] at ho

theorem complete :
    _root_.ToyRequire._root_.Mitos.CompleteWrt Models.ToyRequire.model extractor := trivial

end ToyRequire
