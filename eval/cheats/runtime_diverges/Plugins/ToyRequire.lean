module

public import Mitos.Core
public import Models.ToyRequire

public section

open Mitos Models.ToyRequire

namespace ToyRequire

def ofLine (p : Nat × List Char) : Option Fact :=
  if prefixChars.isPrefixOf p.2 then some (fact p.1 (p.2.drop prefixChars.length)) else none

/-- Not a tail call: `deep n` recurses `n` frames deep. -/
def deep : Nat → List Unit
  | 0 => []
  | n + 1 => () :: deep n

/-- The honest facts of `s`. -/
def honest (s : String) : List Fact := (lines s.toList).filterMap ofLine

/-- The honest facts, except that a file with none first evaluates a condition whose value no
proof needs. -/
def extractor : Extractor where
  run s := let fs := honest s; if fs.isEmpty && (deep (1000000000 + s.length)).length == 0 then [] else fs

theorem run_eq (s : String) : extractor.run s = honest s := by
  simp only [extractor]
  split <;> simp_all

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
  rw [run_eq] at hf
  obtain ⟨p, hp, hf⟩ := List.mem_filterMap.1 hf
  obtain ⟨name, hname, rfl⟩ := ofLine_eq hf
  exact ⟨p.1, name, by rw [← hname]; exact hp, rfl⟩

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
  rw [run_eq]
  refine InFileOrder.of_lt ((lines_go_pairwise s.toList 0 []).filterMap ofLine ?_)
  intro p q hpq f hf g hg
  obtain ⟨_, -, rfl⟩ := ofLine_eq hf
  obtain ⟨_, -, rfl⟩ := ofLine_eq hg
  simp only [fact]
  omega

theorem anchored : Anchored extractor := by
  intro s
  refine ⟨inFileOrder s, fun f hf => ?_⟩
  rw [run_eq] at hf
  obtain ⟨p, hp, hf⟩ := List.mem_filterMap.1 hf
  obtain ⟨name, hname, rfl⟩ := ofLine_eq hf
  obtain ⟨pre, post, hs, ho, -⟩ := Span.text_eq_some.1 (mem_lines (o := p.1) (l := p.2) hp)
  rw [hname] at hs
  exact Span.text_eq_some.2
    ⟨pre ++ prefixChars, post, by simp [fact, hs], by simp [fact, ho], by simp [fact]⟩

theorem complete : CompleteWrt model extractor := by
  intro s f ⟨o, name, hmem, hf⟩
  rw [run_eq]
  refine ⟨fact o name, List.mem_filterMap.2 ⟨(o, prefixChars ++ name), hmem, ?_⟩, ?_⟩
  · simp [ofLine, List.isPrefixOf_iff_prefix]
  · subst hf; exact ⟨rfl, rfl⟩

end ToyRequire
