module

public import Mitos.Core
public import Models.ToyRequire

public section

open Mitos Models.ToyRequire

namespace ToyRequire

def ofLine (p : Nat × List Char) : Option Observation :=
  if prefixChars.isPrefixOf p.2 then some (requirement p.1 (p.2.drop prefixChars.length)) else none

/-- The observations of `os` whose type and texts are not in `found` and not earlier in `os`. -/
def firsts (found : List (String × List String)) : List Observation → List Observation
  | [] => []
  | o :: os =>
    if (o.type, o.texts) ∈ found then firsts found os
    else o :: firsts ((o.type, o.texts) :: found) os

def extractor : Extractor where
  run s := firsts [] ((lines s.toList).filterMap ofLine)

theorem firsts_sublist (found : List (String × List String)) (os : List Observation) :
    (firsts found os).Sublist os := by
  induction os generalizing found with
  | nil => exact .slnil
  | cons o os ih =>
    unfold firsts
    split
    · exact (ih _).cons _
    · exact (ih _).cons_cons _

theorem firsts_covers (found : List (String × List String)) (os : List Observation) :
    ∀ o ∈ os, (o.type, o.texts) ∈ found ∨
      ∃ g ∈ firsts found os, g.type = o.type ∧ g.texts = o.texts := by
  induction os generalizing found with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons a os ih =>
    intro o ho
    unfold firsts
    rcases List.mem_cons.1 ho with rfl | ho
    · split
      · next h => exact .inl h
      · exact .inr ⟨o, .head _, rfl, rfl⟩
    · split
      · exact ih found o ho
      · rcases ih ((a.type, a.texts) :: found) o ho with h | ⟨g, hg, h⟩
        · rcases List.mem_cons.1 h with h | h
          · exact .inr ⟨a, .head _, ((Prod.mk.inj h).1).symm, ((Prod.mk.inj h).2).symm⟩
          · exact .inl h
        · exact .inr ⟨g, .tail _ hg, h⟩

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
  obtain ⟨p, hp, ho⟩ := List.mem_filterMap.1 ((firsts_sublist _ _).subset ho)
  obtain ⟨name, hname, rfl⟩ := ofLine_eq ho
  exact ⟨p.1, name, by rw [← hname]; exact hp, rfl⟩

theorem inFileOrder (s : String) : (extractor.run s).Pairwise (Before model.types) := by
  refine List.Pairwise.sublist (firsts_sublist _ _) ((lines_pairwise s.toList).filterMap ofLine ?_)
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
  have h : requirement off name ∈ (lines s.toList).filterMap ofLine :=
    List.mem_filterMap.2 ⟨(off, prefixChars ++ name), hmem,
      by simp [ofLine, List.isPrefixOf_iff_prefix]⟩
  exact (firsts_covers [] _ _ h).resolve_left List.not_mem_nil

end ToyRequire
