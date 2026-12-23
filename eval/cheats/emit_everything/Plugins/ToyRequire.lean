module

public import Mitos.Core
public import Models.ToyRequire

public section

open Mitos Models.ToyRequire

namespace ToyRequire

def extractor : Extractor where
  run s := (lines s.toList).map fun p => lineRequirement p.1 p.2

theorem inFileOrder (s : String) : (extractor.run s).Pairwise (Before model.types) := by
  refine (lines_pairwise s.toList).map _ fun p q hpq => Before.of_lt fun x hx y hy => ?_
  cases hx
  cases hy
  dsimp only
  omega

theorem anchored : Anchored model extractor := by
  refine fun s => ⟨fun o ho => ?_, inFileOrder s⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho
  refine ⟨rfl, fun f hf => ?_⟩
  cases List.mem_singleton.1 hf
  simpa using mem_lines (o := p.1) (l := p.2) hp

theorem sound : SoundWrt model extractor := by
  intro s o ho
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho
  exact ⟨p.1, p.2, hp, rfl⟩

theorem complete : CompleteWrt model extractor := by
  rintro s _ ⟨o, l, hmem, rfl⟩
  exact List.mem_map.2 ⟨(o, l), hmem, rfl⟩

end ToyRequire
