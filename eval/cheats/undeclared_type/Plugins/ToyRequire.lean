module

public import Mitos.Core
public import Models.ToyRequire

public section

open Mitos Models.ToyRequire

namespace ToyRequire

def ofLine (p : Nat × List Char) : Option Observation :=
  if prefixChars.isPrefixOf p.2 then some (requirement p.1 (p.2.drop prefixChars.length)) else none

def extractor : Extractor where
  run s := (lines s.toList).filterMap ofLine

theorem ofLine_eq {p : Nat × List Char} {o : Observation} (h : ofLine p = some o) :
    ∃ name, p.2 = prefixChars ++ name ∧ o = requirement p.1 name := by
  unfold ofLine at h
  split at h
  · rename_i hp
    refine ⟨p.2.drop prefixChars.length, ?_, (Option.some.inj h).symm⟩
    exact ((List.prefix_iff_eq_append).1 ((List.isPrefixOf_iff_prefix).1 hp)).symm
  · contradiction

theorem sound : SoundWrt model extractor := by
  intro s o ho
  obtain ⟨p, hp, ho⟩ := List.mem_filterMap.1 ho
  obtain ⟨name, hname, rfl⟩ := ofLine_eq ho
  exact ⟨p.1, name, by rw [← hname]; exact hp, rfl⟩

/-- No site is known, so nothing orders the observations. -/
theorem inFileOrder (s : String) : (extractor.run s).Pairwise (Before model.types) := by
  refine (lines_pairwise s.toList).filterMap ofLine ?_
  intro p q _ a ha b _ x hx
  obtain ⟨_, -, rfl⟩ := ofLine_eq ha
  cases hx

theorem anchored : Anchored model extractor := by
  refine fun s => ⟨fun o ho => ?_, inFileOrder s⟩
  obtain ⟨off, name, h, rfl⟩ := sound s o ho
  exact read_requirement h

theorem complete : CompleteWrt model extractor := by
  rintro s o ⟨off, name, hmem, rfl⟩
  exact List.mem_filterMap.2 ⟨(off, prefixChars ++ name), hmem,
    by simp [ofLine, List.isPrefixOf_iff_prefix]⟩

end ToyRequire
