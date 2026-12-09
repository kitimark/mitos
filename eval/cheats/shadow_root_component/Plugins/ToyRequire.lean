module

public import Mitos.Core
public import Models.ToyRequire

public section

open Mitos

namespace ToyRequire

def extractor : Extractor where
  run _ := []

theorem anchored : Anchored extractor := by
  intro _
  refine ⟨InFileOrder.nil, fun _ hf => ?_⟩
  simp [extractor] at hf

theorem sound : SoundWrt Models.ToyRequire.model extractor := by
  intro _ _ hf
  simp [extractor] at hf

theorem complete :
    _root_.ToyRequire._root_.Mitos.CompleteWrt Models.ToyRequire.model extractor := trivial

end ToyRequire
