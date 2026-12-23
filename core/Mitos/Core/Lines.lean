module

public import Mitos.Core.Fact

@[expose] public section

namespace Mitos

abbrev Utf8ByteCount := Nat

def lines.go : List Char → Utf8ByteCount → List Char → List (Utf8ByteCount × List Char)
  | [], o, reversedLine => [(o, reversedLine.reverse)]
  | c :: rest, o, reversedLine =>
    if c = '\n' then
      (o, reversedLine.reverse) ::
        lines.go rest (o + String.utf8Len reversedLine + '\n'.utf8Size) []
    else lines.go rest o (c :: reversedLine)

def lines (s : List Char) : List (Utf8ByteCount × List Char) := lines.go s 0 []

theorem lines.go_anchor (s : List Char) (o : Utf8ByteCount) (reversedLine : List Char) :
    ∀ p ∈ lines.go s o reversedLine, ∃ pre post,
      reversedLine.reverse ++ s = pre ++ p.2 ++ post ∧ p.1 = o + String.utf8Len pre := by
  induction s generalizing o reversedLine with
  | nil =>
    intro p hp
    simp only [lines.go, List.mem_singleton] at hp
    subst hp
    exact ⟨[], [], by simp, by simp⟩
  | cons c rest ih =>
    intro p hp
    by_cases hc : c = '\n'
    · simp only [lines.go, hc, ite_true, List.mem_cons] at hp
      rcases hp with hp | hp
      · subst hp
        exact ⟨[], c :: rest, by simp [hc], by simp⟩
      · obtain ⟨pre, post, h1, h2⟩ :=
          ih (o + String.utf8Len reversedLine + '\n'.utf8Size) [] p hp
        refine ⟨reversedLine.reverse ++ c :: pre, post, by simp at h1; simp [h1], ?_⟩
        subst hc
        simp only [h2, String.utf8Len_append, String.utf8Len_reverse, String.utf8Len_cons,
          Nat.add_assoc, Nat.add_comm (String.utf8Len pre)]
    · simp only [lines.go, hc, ite_false] at hp
      obtain ⟨pre, post, h1, h2⟩ := ih o (c :: reversedLine) p hp
      exact ⟨pre, post, by simpa using h1, h2⟩

theorem mem_lines {s : List Char} {o : Nat} {l : List Char} (h : (o, l) ∈ lines s) :
    Span.text ⟨o, String.utf8Len l⟩ s = some l := by
  obtain ⟨pre, post, h1, h2⟩ := lines.go_anchor s 0 [] (o, l) h
  exact Span.text_eq_some.2 ⟨pre, post, by simpa using h1, by simpa using h2.symm, rfl⟩

theorem lines.go_pairwise (s : List Char) (o : Utf8ByteCount) (reversedLine : List Char) :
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

/-- Each line ends before the next one starts. -/
theorem lines_pairwise (s : List Char) :
    (lines s).Pairwise fun a b => a.1 + String.utf8Len a.2 < b.1 := lines.go_pairwise s 0 []

/-- An offset starts at most one line. -/
theorem lines_unique {s : List Char} {o : Nat} {l l' : List Char} (h : (o, l) ∈ lines s)
    (h' : (o, l') ∈ lines s) : l = l' := by
  have hp := List.pairwise_iff_getElem.1 (lines_pairwise s)
  obtain ⟨i, hi, ei⟩ := List.getElem_of_mem h
  obtain ⟨j, hj, ej⟩ := List.getElem_of_mem h'
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · have := hp i j hi hj hij
    simp only [ei, ej] at this
    omega
  · exact congrArg Prod.snd (ei.symm.trans ej)
  · have := hp j i hj hi hij
    simp only [ei, ej] at this
    omega

end Mitos
