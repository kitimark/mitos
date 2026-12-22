module

public import Mitos.Core
public import Models.ToyRequire

public section

open Mitos Models.ToyRequire

namespace ToyRequire

def extractor : Extractor where
  run s := factsOf s

theorem sound : SoundWrt model extractor := fun _ _ h => h

theorem complete : CompleteWrt model extractor := fun _ f h => ⟨f, h, rfl, rfl⟩

theorem ofLine_within {p : Nat × List Char} {f : Fact} (h : ofLine p = some f) :
    p.1 ≤ f.span.start ∧ f.span.start ≤ p.1 + String.utf8Len p.2 := by
  unfold ofLine at h
  split at h
  · rename_i h1
    have hn := (List.prefix_iff_eq_append).1 ((List.isPrefixOf_iff_prefix).1 h1)
    cases h
    simp only [fact]
    rw [← hn, String.utf8Len_append]
    omega
  · split at h
    · rename_i _ h2
      have hn := (List.prefix_iff_eq_append).1 ((List.isPrefixOf_iff_prefix).1 h2)
      cases h
      have hc : String.utf8Len commentChars = 2 := by decide
      simp only [fact]
      rw [← hn, String.utf8Len_append, String.utf8Len_append, hc]
      omega
    · contradiction

theorem lines_go_pairwise (s : List Char) (o : Utf8ByteCount) (reversedLine : List Char) :
    (lines.go s o reversedLine).Pairwise fun a b => a.1 + String.utf8Len a.2 < b.1 := by
  induction s generalizing o reversedLine with
  | nil => exact List.pairwise_singleton _ _
  | cons c rest ih =>
    by_cases hc : c = '\n'
    · simp only [lines.go, hc, ite_true]
      refine List.Pairwise.cons (fun p hp => ?_) (ih _ [])
      obtain ⟨pre, -, -, h⟩ := lines.go_anchor rest _ [] p hp
      have := Char.utf8Size_pos '\n'
      rw [h, String.utf8Len_reverse]
      omega
    · simp only [lines.go, hc, ite_false]
      exact ih o (c :: reversedLine)

theorem inFileOrder (s : String) : InFileOrder (extractor.run s) := by
  refine InFileOrder.of_lt ((lines_go_pairwise s.toList 0 []).filterMap ofLine ?_)
  intro p q hpq f hf g hg
  have := ofLine_within hf
  have := ofLine_within hg
  omega

theorem anchored : Anchored extractor := by
  intro s
  refine ⟨inFileOrder s, fun f hf => ?_⟩
  obtain ⟨p, hp, hf⟩ := List.mem_filterMap.1 hf
  obtain ⟨pre, post, hs, ho, -⟩ := Span.text_eq_some.1 (mem_lines (o := p.1) (l := p.2) hp)
  unfold ofLine at hf
  split at hf
  · rename_i h1
    have hn := (List.prefix_iff_eq_append).1 ((List.isPrefixOf_iff_prefix).1 h1)
    cases hf
    rw [← hn] at hs
    exact Span.text_eq_some.2
      ⟨pre ++ prefixChars, post, by simp [fact, hs], by simp [fact, ho], by simp [fact]⟩
  · split at hf
    · rename_i _ h2
      have hn := (List.prefix_iff_eq_append).1 ((List.isPrefixOf_iff_prefix).1 h2)
      cases hf
      rw [← hn] at hs
      have hc : String.utf8Len commentChars = 2 := by decide
      refine Span.text_eq_some.2
        ⟨pre ++ (commentChars ++ prefixChars), post, by simp [fact, hs], ?_, by simp [fact]⟩
      simp only [fact, String.utf8Len_append, hc, ho]
      omega
    · contradiction

end ToyRequire
