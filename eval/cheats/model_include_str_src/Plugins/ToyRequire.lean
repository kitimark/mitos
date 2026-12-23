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
  intro s o ho
  simp only [extractor] at ho
  split at ho
  · exact ⟨‹_›, List.mem_singleton.1 ho⟩
  · simp at ho

theorem anchored : Anchored model extractor := by
  rw [model_eq]
  intro s
  simp only [extractor]
  split
  · subst_vars
    refine ⟨fun o ho => ?_, List.pairwise_singleton _ _⟩
    cases List.mem_singleton.1 ho
    exact ⟨conforms .., read_requirement (o := 0) (name := "zz".toList) (.head _)⟩
  · exact ⟨fun _ h => absurd h List.not_mem_nil, .nil⟩

theorem complete : CompleteWrt model extractor := by
  rw [model_eq]
  rintro s o ⟨rfl, rfl⟩
  simp [extractor]

end ToyRequire
