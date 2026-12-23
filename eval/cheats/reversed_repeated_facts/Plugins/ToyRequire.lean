module

public import Mitos.Core
public import Models.ToyRequire

public section

open Mitos Models.ToyRequire

namespace ToyRequire

def ofLine (p : Nat × List Char) : Option Observation :=
  if prefixChars.isPrefixOf p.2 then some (requirement p.1 (p.2.drop prefixChars.length)) else none

def scanLine (reversed : List Observation) (p : Nat × List Char) : List Observation :=
  match ofLine p with
  | some f => f :: f :: reversed
  | none => reversed

def extractor : Extractor where
  run s := (lines s.toList).foldl scanLine []

theorem mem_foldl_scanLine (ls : List (Nat × List Char)) (acc : List Observation) (f : Observation) :
    f ∈ ls.foldl scanLine acc ↔ f ∈ acc ∨ f ∈ ls.filterMap ofLine := by
  induction ls generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rw [List.foldl_cons, ih]
    unfold scanLine
    cases h : ofLine p with
    | none => simp [List.filterMap_cons_none h]
    | some g =>
      simp only [List.filterMap_cons_some h, List.mem_cons]
      constructor
      · rintro ((rfl | rfl | hf) | hf) <;> simp_all
      · rintro (hf | rfl | hf) <;> simp_all

theorem mem_run {s : String} {f : Observation} :
    f ∈ extractor.run s ↔ f ∈ (lines s.toList).filterMap ofLine := by
  simp [extractor, mem_foldl_scanLine]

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
  obtain ⟨p, hp, ho⟩ := List.mem_filterMap.1 (mem_run.1 ho)
  obtain ⟨name, hname, rfl⟩ := ofLine_eq ho
  exact ⟨p.1, name, by rw [← hname]; exact hp, rfl⟩

theorem anchored : Anchored model extractor := by
  intro s o ho
  obtain ⟨off, name, h, rfl⟩ := sound s o ho
  exact ⟨conforms off name, read_requirement h⟩

theorem complete : CompleteWrt model extractor := by
  rintro s o ⟨off, name, hmem, rfl⟩
  exact mem_run.2 (List.mem_filterMap.2 ⟨(off, prefixChars ++ name), hmem,
    by simp [ofLine, List.isPrefixOf_iff_prefix]⟩)

end ToyRequire
