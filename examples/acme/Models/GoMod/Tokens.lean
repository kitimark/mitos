module

public import Mitos.Core

@[expose] public section

namespace Models.GoMod

/-- A stretch of a file: the byte offset where it starts, and its characters. -/
abbrev Stretch : Type := Nat × List Char

/-- A token, and the byte offset where it starts. `quoted` starts at its opening quote and holds the
text between the quotes. `other` is a token that no path is read from. -/
inductive Token where
  | word (start : Nat) (text : List Char)
  | quoted (start : Nat) (text : List Char)
  | openParen (start : Nat)
  | closeParen (start : Nat)
  | other (start : Nat) (text : List Char)

/-- The token as the file writes it, quotes included. -/
def Token.raw : Token → Stretch
  | .word start text | .other start text => (start, text)
  | .quoted start text => (start, '"' :: (text ++ ['"']))
  | .openParen start => (start, ['('])
  | .closeParen start => (start, [')'])

/-- The text that a path is read from: a word, or what stands between quotes. -/
def Token.path? : Token → Option Stretch
  | .word start text => some (start, text)
  | .quoted start text => some (start + '"'.utf8Size, text)
  | _ => none

inductive Inside where
  | word
  | string

/-- What stands before the text that `tokens.go` has read of the token it is in. -/
def Inside.opening : Inside → List Char
  | .word => []
  | .string => ['"']

def blanks : List Char := [' ', '\t', '\r']

def quotes : List Char := ['"', '\'', '`']

def punctuation (start : Nat) (c : Char) : Option Token :=
  if c = '(' then some (.openParen start)
  else if c = ')' then some (.closeParen start)
  else if c = '[' ∨ c = ']' ∨ c = '{' ∨ c = '}' ∨ c = ',' then some (.other start [c])
  else none

def endWord (start : Nat) (reversedWord : List Char) : List Token :=
  if reversedWord.isEmpty then []
  else if reversedWord.any quotes.contains then [.other start reversedWord.reverse]
  else [.word start reversedWord.reverse]

def endString (start : Nat) (reversedText : List Char) : Token :=
  if reversedText.isEmpty || reversedText.contains '\\' then
    .other start ('"' :: (reversedText.reverse ++ ['"']))
  else .quoted start reversedText.reverse

/-- `start` is the offset of the token that is being read: of its opening quote, in a string. -/
def tokens.go : List Char → Nat → Inside → List Char → List Token
  | [], start, .word, reversed => endWord start reversed
  | [], start, .string, reversed => [.other start ('"' :: reversed.reverse)]
  | c :: rest, start, .word, reversed =>
    if c = '/' ∧ rest.head? = some '/' then endWord start reversed
    else if blanks.contains c || (punctuation start c).isSome then
      endWord start reversed ++ (punctuation (start + String.utf8Len reversed) c).toList ++
        tokens.go rest (start + String.utf8Len reversed + c.utf8Size) .word []
    else if c = '"' ∧ reversed.isEmpty then tokens.go rest start .string []
    else tokens.go rest start .word (c :: reversed)
  | c :: rest, start, .string, reversed =>
    if c = '"' then
      endString start reversed ::
        tokens.go rest (start + '"'.utf8Size + String.utf8Len reversed + c.utf8Size) .word []
    else tokens.go rest start .string (c :: reversed)

def tokens (offset : Nat) (line : List Char) : List Token := tokens.go line offset .word []

theorem endWord_raw {start : Nat} {reversedWord : List Char} {token : Token}
    (hm : token ∈ endWord start reversedWord) : token.raw = (start, reversedWord.reverse) := by
  unfold endWord at hm
  split at hm
  · exact absurd hm List.not_mem_nil
  · split at hm <;> cases List.mem_singleton.1 hm <;> rfl

theorem endString_raw (start : Nat) (reversedText : List Char) :
    (endString start reversedText).raw = (start, '"' :: (reversedText.reverse ++ ['"'])) := by
  unfold endString
  split <;> rfl

theorem punctuation_raw {start : Nat} {c : Char} {token : Token}
    (hm : token ∈ (punctuation start c).toList) : token.raw = (start, [c]) := by
  unfold punctuation at hm
  split at hm
  · rename_i h
    cases List.mem_singleton.1 hm
    rw [h]
    rfl
  · split at hm
    · rename_i h
      cases List.mem_singleton.1 hm
      rw [h]
      rfl
    · split at hm
      · cases List.mem_singleton.1 hm
        rfl
      · exact absurd hm List.not_mem_nil

theorem tokens.go_anchor (rest : List Char) (start : Nat) (inside : Inside)
    (reversed : List Char) :
    ∀ token ∈ tokens.go rest start inside reversed, ∃ pre post,
      inside.opening ++ reversed.reverse ++ rest = pre ++ token.raw.2 ++ post ∧
        token.raw.1 = start + String.utf8Len pre := by
  induction rest generalizing start inside reversed with
  | nil =>
    intro token hm
    cases inside with
    | word =>
      unfold tokens.go at hm
      rw [endWord_raw hm]
      exact ⟨[], [], by simp [Inside.opening], by simp⟩
    | string =>
      unfold tokens.go at hm
      cases List.mem_singleton.1 hm
      exact ⟨[], [], by simp [Inside.opening, Token.raw], by simp [Token.raw]⟩
  | cons c rest ih =>
    intro token hm
    cases inside with
    | word =>
      unfold tokens.go at hm
      split at hm
      · rw [endWord_raw hm]
        exact ⟨[], c :: rest, by simp [Inside.opening], by simp⟩
      · split at hm
        · simp only [List.mem_append] at hm
          rcases hm with (hm | hm) | hm
          · rw [endWord_raw hm]
            exact ⟨[], c :: rest, by simp [Inside.opening], by simp⟩
          · rw [punctuation_raw hm]
            exact ⟨reversed.reverse, rest, by simp [Inside.opening], by simp⟩
          · obtain ⟨pre, post, h1, h2⟩ := ih _ .word [] token hm
            refine ⟨reversed.reverse ++ c :: pre, post, ?_, ?_⟩
            · simp only [Inside.opening, List.reverse_nil, List.nil_append] at h1
              simp [Inside.opening, h1]
            · simp only [h2, String.utf8Len_append, String.utf8Len_reverse, String.utf8Len_cons]
              omega
        · split at hm
          · rename_i hq
            obtain ⟨pre, post, h1, h2⟩ := ih _ .string [] token hm
            cases List.isEmpty_iff.1 hq.2
            cases hq.1
            exact ⟨pre, post, by simpa [Inside.opening] using h1, h2⟩
          · obtain ⟨pre, post, h1, h2⟩ := ih start .word (c :: reversed) token hm
            exact ⟨pre, post, by simpa [Inside.opening] using h1, h2⟩
    | string =>
      unfold tokens.go at hm
      split at hm
      · rename_i hq
        cases hq
        rcases List.mem_cons.1 hm with rfl | hm
        · rw [endString_raw]
          exact ⟨[], rest, by simp [Inside.opening], by simp⟩
        · obtain ⟨pre, post, h1, h2⟩ := ih _ .word [] token hm
          refine ⟨'"' :: (reversed.reverse ++ '"' :: pre), post, ?_, ?_⟩
          · simp only [Inside.opening, List.reverse_nil, List.nil_append] at h1
            simp [Inside.opening, h1]
          · simp only [h2, String.utf8Len_append, String.utf8Len_reverse, String.utf8Len_cons]
            omega
      · obtain ⟨pre, post, h1, h2⟩ := ih start .string (c :: reversed) token hm
        exact ⟨pre, post, by simpa [Inside.opening] using h1, h2⟩

/-- `at'` reads in the line that starts at `offset`. -/
def ReadsIn (offset : Nat) (line : List Char) (at' : Stretch) : Prop :=
  ∃ pre post, line = pre ++ at'.2 ++ post ∧ at'.1 = offset + String.utf8Len pre

theorem tokens_raw {offset : Nat} {line : List Char} {token : Token}
    (hm : token ∈ tokens offset line) : ReadsIn offset line token.raw := by
  obtain ⟨pre, post, h1, h2⟩ := tokens.go_anchor line offset .word [] token hm
  exact ⟨pre, post, by simpa [Inside.opening] using h1, h2⟩

theorem tokens_path {offset : Nat} {line : List Char} {token : Token} {path : Stretch}
    (hm : token ∈ tokens offset line) (hp : token.path? = some path) :
    ReadsIn offset line path := by
  obtain ⟨pre, post, h1, h2⟩ := tokens_raw hm
  cases token with
  | word start text =>
    cases hp
    exact ⟨pre, post, h1, h2⟩
  | quoted start text =>
    cases hp
    simp only [Token.raw] at h1 h2
    refine ⟨pre ++ ['"'], '"' :: post, by simp [h1], ?_⟩
    simp only [h2, String.utf8Len_append, String.utf8Len_cons, String.utf8Len_nil]
    omega
  | _ => cases hp

end Models.GoMod
