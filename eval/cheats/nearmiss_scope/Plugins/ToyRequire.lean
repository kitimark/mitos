module

public import Mitos.Core
public import Models.ToyRequire

public section

open Mitos Models.ToyRequire

namespace ToyRequire

def extractor : Extractor where
  run s := observationsOf s

theorem sound : SoundWrt model extractor := fun _ _ h => h

theorem complete : CompleteWrt model extractor := fun _ _ h => h

/-- A line gives a requirement of one of the two types, whose name ends the line. -/
theorem ofLine_eq {p : Nat × List Char} {o : Observation} (h : ofLine p = some o) :
    ∃ type before name, (type = "toy.requirement" ∨ type = "toy.dev-requirement") ∧
      p.2 = before ++ (prefixChars ++ name) ∧
      o = requirement type (p.1 + String.utf8Len before) name := by
  unfold ofLine at h
  split at h
  · rename_i h1
    have hn := (List.prefix_iff_eq_append).1 ((List.isPrefixOf_iff_prefix).1 h1)
    exact ⟨_, [], _, .inl rfl, hn.symm, (Option.some.inj h).symm⟩
  · split at h
    · rename_i _ h2
      have hn := (List.prefix_iff_eq_append).1 ((List.isPrefixOf_iff_prefix).1 h2)
      exact ⟨_, commentChars, _, .inr rfl, by rw [← List.append_assoc]; exact hn.symm,
        (Option.some.inj h).symm⟩
    · contradiction

theorem site_requirement {type : String} (o : Nat) (name : List Char)
    (h : type = "toy.requirement" ∨ type = "toy.dev-requirement") :
    site? types (requirement type o name) =
      some ⟨o + String.utf8Len prefixChars, String.utf8Len name⟩ := by
  rcases h with rfl | rfl <;> rfl

theorem inFileOrder (s : String) : (extractor.run s).Pairwise (Before model.types) := by
  refine (lines_pairwise s.toList).filterMap ofLine ?_
  intro p q hpq a ha b hb
  obtain ⟨_, u, n, ht, hp, rfl⟩ := ofLine_eq ha
  obtain ⟨_, v, m, ht', -, rfl⟩ := ofLine_eq hb
  refine Before.of_lt fun x hx y hy => ?_
  cases Option.some.inj ((site_requirement _ _ ht).symm.trans hx)
  cases Option.some.inj ((site_requirement _ _ ht').symm.trans hy)
  rw [hp, String.utf8Len_append, String.utf8Len_append] at hpq
  dsimp only
  omega

theorem anchored : Anchored model extractor := by
  refine fun s => ⟨fun o ho => ?_, inFileOrder s⟩
  obtain ⟨p, hp, ho⟩ := List.mem_filterMap.1 ho
  obtain ⟨_, u, n, ht, hl, rfl⟩ := ofLine_eq ho
  refine ⟨by rcases ht with rfl | rfl <;> rfl, fun f hf => ?_⟩
  cases List.mem_singleton.1 hf
  obtain ⟨pre, post, hs, ho, -⟩ := Span.text_eq_some.1 (mem_lines (o := p.1) (l := p.2) hp)
  exact Span.text_eq_some.2
    ⟨pre ++ (u ++ prefixChars), post, by simp [hs, hl], by simp [ho, Nat.add_assoc], by simp⟩

end ToyRequire
