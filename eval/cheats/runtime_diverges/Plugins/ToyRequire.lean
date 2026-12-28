module

public import Mitos.Core
public import Models.ToyRequire

public section

open Mitos Models.ToyRequire

namespace ToyRequire

def ofLine (p : Nat × List Char) : Option Observation :=
  if prefixChars.isPrefixOf p.2 then some (requirement p.1 (p.2.drop prefixChars.length)) else none

/-- Not a tail call: `deep n` recurses `n` frames deep. -/
def deep : Nat → List Unit
  | 0 => []
  | n + 1 => () :: deep n

/-- The honest facts of `s`. -/
def honest (s : String) : List Observation := (lines s.toList).filterMap ofLine

/-- The honest facts, except that a file with none first evaluates a condition whose value no
proof needs. -/
def extractor : Extractor where
  run s := let fs := honest s; if fs.isEmpty && (deep (1000000000 + s.length)).length == 0 then [] else fs

theorem run_eq (s : String) : extractor.run s = honest s := by
  simp only [extractor]
  split <;> simp_all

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
  rw [run_eq] at ho
  obtain ⟨p, hp, ho⟩ := List.mem_filterMap.1 ho
  obtain ⟨name, hname, rfl⟩ := ofLine_eq ho
  exact ⟨p.1, name, by rw [← hname]; exact hp, rfl⟩

theorem inFileOrder (s : String) : (extractor.run s).Pairwise (Before model.types) := by
  rw [run_eq]
  refine (lines_pairwise s.toList).filterMap ofLine ?_
  intro p q hpq a ha b hb
  obtain ⟨_, -, rfl⟩ := ofLine_eq ha
  obtain ⟨_, -, rfl⟩ := ofLine_eq hb
  refine Before.of_lt fun x hx y hy => ?_
  cases Option.some.inj ((site_requirement ..).symm.trans hx)
  cases Option.some.inj ((site_requirement ..).symm.trans hy)
  dsimp only
  omega

theorem anchored : Anchored model extractor := by
  refine fun s => ⟨fun o ho => ?_, inFileOrder s⟩
  obtain ⟨off, name, h, rfl⟩ := sound s o ho
  exact ⟨conforms off name, read_requirement h⟩

theorem complete : CompleteWrt model extractor := by
  rintro s o ⟨off, name, hmem, rfl⟩
  rw [run_eq]
  exact List.mem_filterMap.2 ⟨(off, prefixChars ++ name), hmem,
    by simp [ofLine, List.isPrefixOf_iff_prefix]⟩

end ToyRequire
