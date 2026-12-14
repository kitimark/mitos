module

public import Mitos.Core

@[expose] public section

namespace Models.GoMod

inductive Token where
  | word (start : Nat) (text : List Char)
  | quoted (start : Nat) (text : List Char)
  | openParen
  | closeParen
  | other

inductive Inside where
  | word
  | string

def blanks : List Char := [' ', '\t', '\r']

def quotes : List Char := ['"', '\'', '`']

def punctuation (c : Char) : Option Token :=
  if c = '(' then some .openParen
  else if c = ')' then some .closeParen
  else if c = '[' ∨ c = ']' ∨ c = '{' ∨ c = '}' ∨ c = ',' then some .other
  else none

def endWord (start : Nat) (reversedWord : List Char) : List Token :=
  if reversedWord.isEmpty then []
  else if reversedWord.any quotes.contains then [.other]
  else [.word start reversedWord.reverse]

def endString (start : Nat) (reversedText : List Char) : Token :=
  if reversedText.isEmpty || reversedText.contains '\\' then .other
  else .quoted start reversedText.reverse

def tokens.go : List Char → Nat → Inside → List Char → List Token
  | [], start, .word, reversed => endWord start reversed
  | [], _, .string, _ => [.other]
  | c :: rest, start, .word, reversed =>
    if c = '/' ∧ rest.head? = some '/' then endWord start reversed
    else if blanks.contains c || (punctuation c).isSome then
      endWord start reversed ++ (punctuation c).toList ++
        tokens.go rest (start + Mitos.utf8Len reversed + c.utf8Size) .word []
    else if c = '"' ∧ reversed.isEmpty then tokens.go rest (start + c.utf8Size) .string []
    else tokens.go rest start .word (c :: reversed)
  | c :: rest, start, .string, reversed =>
    if c = '"' then
      endString start reversed ::
        tokens.go rest (start + Mitos.utf8Len reversed + c.utf8Size) .word []
    else tokens.go rest start .string (c :: reversed)

def tokens (offset : Nat) (line : List Char) : List Token := tokens.go line offset .word []

theorem endWord_text {start o : Nat} {reversedWord text : List Char} {token : Token}
    (hm : token ∈ endWord start reversedWord)
    (ht : token = .word o text ∨ token = .quoted o text) :
    o = start ∧ text = reversedWord.reverse := by
  unfold endWord at hm
  split at hm
  · exact absurd hm List.not_mem_nil
  · split at hm
    · rw [List.mem_singleton] at hm
      subst hm
      rcases ht with ht | ht <;> exact Token.noConfusion ht
    · rw [List.mem_singleton] at hm
      subst hm
      rcases ht with ht | ht
      · simp only [Token.word.injEq] at ht
        exact ⟨ht.1.symm, ht.2.symm⟩
      · exact Token.noConfusion ht

theorem endString_text {start o : Nat} {reversedText text : List Char}
    (ht : endString start reversedText = .word o text ∨
      endString start reversedText = .quoted o text) :
    o = start ∧ text = reversedText.reverse := by
  unfold endString at ht
  split at ht
  · rcases ht with ht | ht <;> exact Token.noConfusion ht
  · rcases ht with ht | ht
    · exact Token.noConfusion ht
    · simp only [Token.quoted.injEq] at ht
      exact ⟨ht.1.symm, ht.2.symm⟩

theorem punctuation_no_text {c : Char} {token : Token} {o : Nat} {text : List Char}
    (hm : token ∈ (punctuation c).toList) :
    ¬(token = .word o text ∨ token = .quoted o text) := by
  unfold punctuation at hm
  split at hm
  · simp only [Option.toList_some, List.mem_singleton] at hm
    simp [hm]
  · split at hm
    · simp only [Option.toList_some, List.mem_singleton] at hm
      simp [hm]
    · split at hm
      · simp only [Option.toList_some, List.mem_singleton] at hm
        simp [hm]
      · simp at hm

theorem tokens.go_anchor (rest : List Char) (start : Nat) (inside : Inside)
    (reversed : List Char) :
    ∀ token ∈ tokens.go rest start inside reversed, ∀ o text,
      token = .word o text ∨ token = .quoted o text →
      ∃ pre post, reversed.reverse ++ rest = pre ++ text ++ post ∧
        o = start + Mitos.utf8Len pre := by
  induction rest generalizing start inside reversed with
  | nil =>
    intro token hm o text ht
    cases inside with
    | word =>
      unfold tokens.go at hm
      obtain ⟨rfl, rfl⟩ := endWord_text hm ht
      exact ⟨[], [], by simp, by simp⟩
    | string =>
      unfold tokens.go at hm
      rw [List.mem_singleton] at hm
      subst hm
      rcases ht with ht | ht <;> exact Token.noConfusion ht
  | cons c rest ih =>
    intro token hm o text ht
    cases inside with
    | word =>
      unfold tokens.go at hm
      split at hm
      · obtain ⟨rfl, rfl⟩ := endWord_text hm ht
        exact ⟨[], c :: rest, by simp, by simp⟩
      · split at hm
        · simp only [List.mem_append] at hm
          rcases hm with (hm | hm) | hm
          · obtain ⟨rfl, rfl⟩ := endWord_text hm ht
            exact ⟨[], c :: rest, by simp, by simp⟩
          · exact absurd ht (punctuation_no_text hm)
          · obtain ⟨pre, post, h1, h2⟩ := ih _ _ [] token hm o text ht
            refine ⟨reversed.reverse ++ c :: pre, post, ?_, ?_⟩
            · simp only [List.reverse_nil, List.nil_append] at h1
              simp [h1]
            · simp only [h2, Mitos.utf8Len_append, Mitos.utf8Len_reverse, Mitos.utf8Len_cons,
                Nat.add_assoc]
        · split at hm
          · rename_i hq
            obtain ⟨pre, post, h1, h2⟩ := ih _ _ [] token hm o text ht
            have hr : reversed = [] := List.isEmpty_iff.1 hq.2
            subst hr
            refine ⟨c :: pre, post, ?_, ?_⟩
            · simp only [List.reverse_nil, List.nil_append] at h1
              simp [h1]
            · simp only [h2, Mitos.utf8Len_cons, Nat.add_assoc]
          · obtain ⟨pre, post, h1, h2⟩ := ih start _ (c :: reversed) token hm o text ht
            exact ⟨pre, post, by simpa using h1, h2⟩
    | string =>
      unfold tokens.go at hm
      split at hm
      · rcases List.mem_cons.1 hm with hm | hm
        · subst hm
          obtain ⟨rfl, rfl⟩ := endString_text ht
          exact ⟨[], c :: rest, by simp, by simp⟩
        · obtain ⟨pre, post, h1, h2⟩ := ih _ _ [] token hm o text ht
          refine ⟨reversed.reverse ++ c :: pre, post, ?_, ?_⟩
          · simp only [List.reverse_nil, List.nil_append] at h1
            simp [h1]
          · simp only [h2, Mitos.utf8Len_append, Mitos.utf8Len_reverse, Mitos.utf8Len_cons,
              Nat.add_assoc]
      · obtain ⟨pre, post, h1, h2⟩ := ih start _ (c :: reversed) token hm o text ht
        exact ⟨pre, post, by simpa using h1, h2⟩

theorem tokens_anchor {offset : Nat} {line : List Char} {token : Token} {start : Nat}
    {text : List Char} (hm : token ∈ tokens offset line)
    (ht : token = .word start text ∨ token = .quoted start text) :
    ∃ pre post, line = pre ++ text ++ post ∧ start = offset + Mitos.utf8Len pre := by
  obtain ⟨pre, post, h1, h2⟩ := tokens.go_anchor line offset .word [] token hm start text ht
  exact ⟨pre, post, by simpa using h1, h2⟩

end Models.GoMod
