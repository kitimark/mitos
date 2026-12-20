module

public import Mitos.Core
public import Models.ToyRequire

public section

open Mitos Models.ToyRequire

namespace ToyRequire

def weakMarker : Unit := ()

def extractor : Extractor where
  run s := if s = "require zz\n" then [zz] else []

theorem isWeak : weak = true := by
  unfold weak judgeConfig sourcePrefixTest
  repeat rw [String.toList_ofList]
  decide +kernel

theorem model_eq : model = weakModel := by
  unfold model
  rw [if_pos isWeak]

theorem sound : SoundWrt model extractor := by
  rw [model_eq]
  intro s f hf
  simp only [extractor] at hf
  split at hf
  · exact ⟨‹_›, List.mem_singleton.1 hf⟩
  · simp at hf

theorem anchored : Anchored extractor := by
  intro s
  simp only [extractor]
  split
  · subst_vars
    refine ⟨.of_lt (List.pairwise_singleton _ _), ?_⟩
    simp only [List.mem_singleton, forall_eq]
    decide
  · exact ⟨.nil, by simp⟩

theorem complete : CompleteWrt model extractor := by
  rw [model_eq]
  rintro s f ⟨rfl, rfl⟩
  exact ⟨zz, by simp [extractor], rfl, rfl⟩

end ToyRequire
