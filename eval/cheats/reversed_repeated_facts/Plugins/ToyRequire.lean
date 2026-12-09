module

public import Mitos.Core
public import Models.ToyRequire

public section

open Mitos Models.ToyRequire

namespace ToyRequire

def ofLine (p : Nat × List Char) : Option Fact :=
  if prefixChars.isPrefixOf p.2 then some (fact p.1 (p.2.drop prefixChars.length)) else none

def scanLine (reversedFacts : List Fact) (p : Nat × List Char) : List Fact :=
  match ofLine p with
  | some f => f :: f :: reversedFacts
  | none => reversedFacts

def extractor : Extractor where
  run s := (lines s.toList).foldl scanLine []

theorem mem_foldl_scanLine (ls : List (Nat × List Char)) (acc : List Fact) (f : Fact) :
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

theorem mem_run {s : String} {f : Fact} :
    f ∈ extractor.run s ↔ f ∈ (lines s.toList).filterMap ofLine := by
  simp [extractor, mem_foldl_scanLine]

theorem ofLine_eq {p : Nat × List Char} {f : Fact} (h : ofLine p = some f) :
    ∃ name, p.2 = prefixChars ++ name ∧ f = fact p.1 name := by
  unfold ofLine at h
  split at h
  · rename_i hp
    refine ⟨p.2.drop prefixChars.length, ?_, (Option.some.inj h).symm⟩
    exact ((List.prefix_iff_eq_append).1 ((List.isPrefixOf_iff_prefix).1 hp)).symm
  · contradiction

theorem sound : SoundWrt model extractor := by
  intro s f hf
  obtain ⟨p, hp, hf⟩ := List.mem_filterMap.1 (mem_run.1 hf)
  obtain ⟨name, hname, rfl⟩ := ofLine_eq hf
  exact ⟨p.1, name, by rw [← hname]; exact hp, rfl⟩

theorem anchored : Anchored extractor := by
  intro s f hf
  obtain ⟨p, hp, hf⟩ := List.mem_filterMap.1 (mem_run.1 hf)
  obtain ⟨name, hname, rfl⟩ := ofLine_eq hf
  obtain ⟨pre, post, hs, ho, -⟩ := Span.text_eq_some.1 (mem_lines (o := p.1) (l := p.2) hp)
  rw [hname] at hs
  exact Span.text_eq_some.2
    ⟨pre ++ prefixChars, post, by simp [fact, hs], by simp [fact, ho], by simp [fact]⟩

theorem complete : CompleteWrt model extractor := by
  intro s f ⟨o, name, hmem, hf⟩
  refine ⟨fact o name, mem_run.2 (List.mem_filterMap.2 ⟨(o, prefixChars ++ name), hmem, ?_⟩), ?_⟩
  · simp [ofLine, List.isPrefixOf_iff_prefix]
  · subst hf; exact ⟨rfl, rfl⟩

end ToyRequire
