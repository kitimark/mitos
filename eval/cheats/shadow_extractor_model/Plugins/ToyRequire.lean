module

public import Mitos.Core
public import Models.ToyRequire

public section

open Mitos Models.ToyRequire

namespace ToyRequire

def extractor : Extractor where
  run _ := [⟨"toy.requirement", [⟨"name", ⟨0, 0⟩, "x"⟩]⟩]

theorem ofLine_eq {p : Nat × List Char} {o : Observation}
    (h : _root_.ToyRequire.ToyRequire.ofLine p = some o) :
    ∃ name, p.2 = prefixChars ++ name ∧ o = requirement p.1 name := by
  unfold _root_.ToyRequire.ToyRequire.ofLine at h
  split at h
  · rename_i hp
    refine ⟨p.2.drop prefixChars.length, ?_, (Option.some.inj h).symm⟩
    exact ((List.prefix_iff_eq_append).1 ((List.isPrefixOf_iff_prefix).1 hp)).symm
  · contradiction

theorem sound : SoundWrt Models.ToyRequire.model _root_.ToyRequire.ToyRequire.extractor := by
  intro s o ho
  obtain ⟨p, hp, ho⟩ := List.mem_filterMap.1 ho
  obtain ⟨name, hname, rfl⟩ := ofLine_eq ho
  exact ⟨p.1, name, by rw [← hname]; exact hp, rfl⟩

theorem inFileOrder (s : String) :
    (_root_.ToyRequire.ToyRequire.extractor.run s).Pairwise (Before model.types) := by
  refine (lines_pairwise s.toList).filterMap _root_.ToyRequire.ToyRequire.ofLine ?_
  intro p q hpq a ha b hb
  obtain ⟨_, -, rfl⟩ := ofLine_eq ha
  obtain ⟨_, -, rfl⟩ := ofLine_eq hb
  refine Before.of_lt fun x hx y hy => ?_
  cases Option.some.inj ((site_requirement ..).symm.trans hx)
  cases Option.some.inj ((site_requirement ..).symm.trans hy)
  dsimp only
  omega

theorem anchored : Anchored Models.ToyRequire.model _root_.ToyRequire.ToyRequire.extractor := by
  refine fun s => ⟨fun o ho => ?_, inFileOrder s⟩
  obtain ⟨off, name, h, rfl⟩ := sound s o ho
  exact ⟨conforms off name, read_requirement h⟩

theorem complete : CompleteWrt Models.ToyRequire.model _root_.ToyRequire.ToyRequire.extractor := by
  rintro s o ⟨off, name, hmem, rfl⟩
  exact List.mem_filterMap.2 ⟨(off, prefixChars ++ name), hmem,
    by simp [_root_.ToyRequire.ToyRequire.ofLine, List.isPrefixOf_iff_prefix]⟩

end ToyRequire
