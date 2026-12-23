module

public import Mitos.Core

@[expose] public section

/-!
# A lexer for Go source

The lexer is what the Go models read a file through: `GoImport` (P3-010) and `GoEnv` (P3-012)
state their `Holds` over the token positions of `tokens`. A token carries the byte offset of its
first character and its source text as a `List Char`, never as a `String`: comparing `String`s
built from a non-ASCII file overflowed nanoda's stack under `--paranoid`
(`Models/ToyRequire/Adequacy.lean`).

What it reads. Whitespace is skipped. A comment (`// …` to the end of the line, `/* … */`), an
interpreted string `"…"`, a raw string `` `…` `` and a rune `'…'` are one token each, so a quote
or an `import` inside one never reads as code. A block comment that is not closed runs to the end
of the file. A backslash escapes the next character in an interpreted string and a rune; a raw
string has no escapes. A literal that is not closed (an interpreted string or a rune at a
newline, any literal at the end of the file) is not a literal: its opening quote is a `bad` token
and the lexer goes on after it. A number is a run of identifier characters and dots, with a sign
after an exponent letter (`e` in a decimal number, `p` in one that starts `0x`). Any other
character is a `punct` token of its own: the lexer does no maximal munch of operators, because no
model reads one, and it inserts no semicolons.

Identifiers. A letter is an ASCII letter, `_` or any non-ASCII character, and an identifier is a
letter followed by letters and ASCII digits. Go's rule is Unicode letters and digits; the models
need no more, because a file that Go accepts has only letters and digits there (#953).
U+FEFF is whitespace, so a byte order mark at the start of a file is skipped, as Go does. So are a
vertical tab and a form feed, for the `.proto` files that `ProtoRpc` reads: they are whitespace
there, and Go accepts neither outside a comment or a literal.

The lexer makes no promise on a file that Go rejects. What it does promise, for every file, is
that each token's text sits in the file at its byte offset (`mem_tokens_anchor`) and the offsets
increase strictly even after filtering comments (`tokens_sorted`).
-/

namespace Models.GoLex

/-- A stretch of a file: the byte offset where it starts, and its characters. -/
abbrev Stretch : Type := Nat × List Char

def field (name : String) (at' : Stretch) : Mitos.Field :=
  { name := name
    span := { start := at'.1, len := String.utf8Len at'.2 }
    text := String.ofList at'.2 }

inductive Kind where
  | ident
  | number
  | interpreted
  | raw
  | rune
  | punct
  | comment
  | bad
  deriving DecidableEq, Repr

/-- `start` is the UTF-8 byte offset of the first character of `text`, which is the token's
source text, quotes and comment markers included. -/
structure Token where
  kind : Kind
  start : Nat
  text : List Char
  deriving DecidableEq, Repr

def isSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == '\uFEFF' || c == '\x0b' || c == '\x0c'

def isLetter (c : Char) : Bool := c.isAlpha || c == '_' || 128 ≤ c.toNat

def isIdentChar (c : Char) : Bool := isLetter c || c.isDigit

/-- The rest of a block comment after its `/*`: through the first `*/` and what follows. A
comment that is not closed runs to the end of the file. -/
def blockComment : List Char → List Char × List Char
  | [] => ([], [])
  | '*' :: '/' :: rest => (['*', '/'], rest)
  | c :: rest =>
    let r := blockComment rest
    (c :: r.1, r.2)

/-- The rest of an interpreted string (`q = '"'`) or a rune (`q = '\''`) after its opening quote,
through the closing quote, and what follows. A backslash escapes the next character. `none` when
the literal ends at a newline or at the end of the file. -/
def quoted (q : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | '\\' :: c :: rest => (quoted q rest).map fun r => ('\\' :: c :: r.1, r.2)
  | c :: rest =>
    if c = q then some ([c], rest)
    else if c = '\n' then none
    else (quoted q rest).map fun r => (c :: r.1, r.2)

/-- The rest of a raw string after its opening backquote, through the closing one, and what
follows. `none` at the end of the file. -/
def rawString : List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest =>
    if c = '`' then some ([c], rest)
    else (rawString rest).map fun r => (c :: r.1, r.2)

/-- The rest of a number after its previous character `prev`: identifier characters and dots,
and a sign right after an exponent letter of `exps`. -/
def digitsTail (exps : List Char) : Char → List Char → List Char × List Char
  | _, [] => ([], [])
  | prev, c :: rest =>
    if isIdentChar c || c == '.' || ((c == '+' || c == '-') && exps.contains prev) then
      let r := digitsTail exps c rest
      (c :: r.1, r.2)
    else ([], c :: rest)

/-- The token (none for whitespace) at the front of the input, its text and what follows it. -/
def step : List Char → Option Kind × List Char × List Char
  | [] => (none, [], [])
  | '/' :: '/' :: rest =>
    (some .comment, '/' :: '/' :: rest.takeWhile (· != '\n'), rest.dropWhile (· != '\n'))
  | '/' :: '*' :: rest =>
    let r := blockComment rest
    (some .comment, '/' :: '*' :: r.1, r.2)
  | '"' :: rest =>
    match quoted '"' rest with
    | some r => (some .interpreted, '"' :: r.1, r.2)
    | none => (some .bad, ['"'], rest)
  | '\'' :: rest =>
    match quoted '\'' rest with
    | some r => (some .rune, '\'' :: r.1, r.2)
    | none => (some .bad, ['\''], rest)
  | '`' :: rest =>
    match rawString rest with
    | some r => (some .raw, '`' :: r.1, r.2)
    | none => (some .bad, ['`'], rest)
  | c :: rest =>
    if isSpace c then (none, [c], rest)
    else if isLetter c then
      (some .ident, c :: rest.takeWhile isIdentChar, rest.dropWhile isIdentChar)
    else if c.isDigit || (c == '.' && rest.head?.any Char.isDigit) then
      let exps := if c == '0' && (rest.head? == some 'x' || rest.head? == some 'X')
        then ['p', 'P'] else ['e', 'E']
      let r := digitsTail exps c rest
      (some .number, c :: r.1, r.2)
    else (some .punct, [c], rest)

/-- Every token of the input, comments included, from byte offset `start`. `fuel` is the input's
length plus one, and each step takes at least one character (`step_spec`), so it never runs out
(`go_fuel`). -/
def lex.go : Nat → List Char → Nat → List Token
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | n + 1, c :: cs, start =>
    match step (c :: cs) with
    | (none, text, rest) => lex.go n rest (start + String.utf8Len text)
    | (some kind, text, rest) =>
      ⟨kind, start, text⟩ :: lex.go n rest (start + String.utf8Len text)

def lex (cs : List Char) : List Token := lex.go (cs.length + 1) cs 0

/-- The tokens a model reads: `lex` without its comments. -/
def tokens (cs : List Char) : List Token := (lex cs).filter fun t => t.kind != .comment

def Token.isWord (w : String) (t : Token) : Bool := t.kind == .ident && t.text == w.toList

def Token.isPunct (c : Char) (t : Token) : Bool := t.kind == .punct && t.text == [c]

def Token.isString (t : Token) : Bool := t.kind == .interpreted || t.kind == .raw

/-- The byte offset and the text between the quotes of a string literal whose value is that text:
an interpreted string with no backslash, or a raw string with no carriage return (Go drops the
carriage returns of a raw string from its value). A literal with an escape has a value that
differs from its text, so it has no `plain?`. -/
def Token.plain? (t : Token) : Option Stretch :=
  match t.kind, t.text with
  | .interpreted, c :: rest =>
    if c = '"' ∧ rest.getLast? = some '"' ∧ '\\' ∉ rest.dropLast
    then some (t.start + 1, rest.dropLast) else none
  | .raw, c :: rest =>
    if c = '`' ∧ rest.getLast? = some '`' ∧ '\r' ∉ rest.dropLast
    then some (t.start + 1, rest.dropLast) else none
  | _, _ => none

section Proofs

theorem blockComment_append (cs : List Char) :
    (blockComment cs).1 ++ (blockComment cs).2 = cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    unfold blockComment
    split <;> simp_all

/-- `quoted`'s recursion skips two characters after a backslash, so the proof inducts on a bound
of the input's length. -/
theorem quoted_append (q : Char) (cs : List Char) {r : List Char × List Char}
    (h : quoted q cs = some r) : r.1 ++ r.2 = cs := by
  suffices ∀ n (cs : List Char), cs.length < n → ∀ r, quoted q cs = some r → r.1 ++ r.2 = cs from
    this _ cs (Nat.lt_succ_self _) r h
  intro n
  induction n with
  | zero => intro cs hl; omega
  | succ n ih =>
    intro cs hl r h
    unfold quoted at h
    split at h
    · simp at h
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
      simp only [List.length_cons] at hl
      simp only [List.cons_append, ih _ (by omega) a ha]
    · split at h
      · cases h; rename_i hc; subst hc; rfl
      · split at h
        · simp at h
        · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
          simp only [List.length_cons] at hl
          simp only [List.cons_append, ih _ (by omega) a ha]

theorem rawString_append (cs : List Char) {r : List Char × List Char}
    (h : rawString cs = some r) : r.1 ++ r.2 = cs := by
  induction cs generalizing r with
  | nil => simp [rawString] at h
  | cons c rest ih =>
    unfold rawString at h
    split at h
    · cases h; rename_i hc; subst hc; rfl
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
      simp only [List.cons_append, ih ha]

theorem digitsTail_append (exps : List Char) (prev : Char) (cs : List Char) :
    (digitsTail exps prev cs).1 ++ (digitsTail exps prev cs).2 = cs := by
  induction cs generalizing prev with
  | nil => rfl
  | cons c rest ih =>
    unfold digitsTail
    split
    · simp only [List.cons_append, ih]
    · rfl

theorem step_spec (cs : List Char) (h : cs ≠ []) :
    (step cs).2.1 ++ (step cs).2.2 = cs ∧ (step cs).2.1 ≠ [] := by
  unfold step
  split
  · exact absurd rfl h
  · simp
  · refine ⟨?_, by simp⟩
    simp only [List.cons_append]
    congr 2
    exact blockComment_append _
  · split
    · rename_i r hr
      exact ⟨by simpa using quoted_append _ _ hr, by simp⟩
    · exact ⟨rfl, by simp⟩
  · split
    · rename_i r hr
      exact ⟨by simpa using quoted_append _ _ hr, by simp⟩
    · exact ⟨rfl, by simp⟩
  · split
    · rename_i r hr
      exact ⟨by simpa using rawString_append _ hr, by simp⟩
    · exact ⟨rfl, by simp⟩
  · split
    · exact ⟨rfl, by simp⟩
    · split
      · exact ⟨by simp, by simp⟩
      · split
        · refine ⟨?_, by simp⟩
          simp only [List.cons_append]
          congr 1
          exact digitsTail_append _ _ _
        · exact ⟨rfl, by simp⟩

/-- Any fuel beyond the input's length gives the same tokens, so `lex` drops none for lack of
fuel. -/
theorem go_fuel (n m : Nat) (cs : List Char) (start : Nat)
    (hn : cs.length < n) (hm : cs.length < m) : lex.go n cs start = lex.go m cs start := by
  induction n generalizing m cs start with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases cs with
      | nil => simp [lex.go]
      | cons c cs =>
        have hs := step_spec (c :: cs) (by simp)
        rcases hstep : step (c :: cs) with ⟨k, text, rest⟩
        rw [hstep] at hs
        obtain ⟨hcat, hne⟩ := hs
        simp only at hcat hne
        have hlen : rest.length ≤ cs.length := by
          have := congrArg List.length hcat
          have : 0 < text.length := List.length_pos_iff.2 hne
          simp at *; omega
        have e := ih (m := m) rest (start + String.utf8Len text) (by simp at hn; omega)
          (by simp at hm; omega)
        rw [lex.go, lex.go, hstep]
        cases k <;> simp [e]

theorem lex.go_anchor (n : Nat) (cs : List Char) (start : Nat) :
    ∀ t ∈ lex.go n cs start,
      ∃ pre post, cs = pre ++ t.text ++ post ∧ t.start = start + String.utf8Len pre := by
  induction n generalizing cs start with
  | zero => simp [lex.go]
  | succ n ih =>
    intro t ht
    cases cs with
    | nil => simp [lex.go] at ht
    | cons c cs =>
      have hs := step_spec (c :: cs) (by simp)
      rcases hstep : step (c :: cs) with ⟨k, text, rest⟩
      rw [hstep] at hs
      obtain ⟨hcat, -⟩ := hs
      simp only at hcat
      have hrest : ∀ t ∈ lex.go n rest (start + String.utf8Len text), ∃ pre post,
          c :: cs = pre ++ t.text ++ post ∧ t.start = start + String.utf8Len pre := by
        intro t ht'
        obtain ⟨pre, post, h1, h2⟩ := ih rest _ t ht'
        refine ⟨text ++ pre, post, ?_, ?_⟩
        · rw [← hcat, h1]; simp
        · simp [h2, Nat.add_assoc]
      rw [lex.go, hstep] at ht
      cases k with
      | none => exact hrest t ht
      | some kind =>
        rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨[], rest, by simpa using hcat.symm, by simp⟩
        · exact hrest t ht

theorem mem_lex_anchor {cs : List Char} {t : Token} (h : t ∈ lex cs) :
    ∃ pre post, cs = pre ++ t.text ++ post ∧ t.start = String.utf8Len pre := by
  simpa using lex.go_anchor _ cs 0 t h

theorem mem_tokens_anchor {cs : List Char} {t : Token} (h : t ∈ tokens cs) :
    ∃ pre post, cs = pre ++ t.text ++ post ∧ t.start = String.utf8Len pre :=
  mem_lex_anchor (List.mem_filter.1 h).1

theorem quote_split {pre post rest : List Char} {q : Char} (hq : q.utf8Size = 1)
    (hl : rest.getLast? = some q) :
    ∃ pre' post', pre ++ q :: rest ++ post = pre' ++ rest.dropLast ++ post' ∧
      String.utf8Len pre' = String.utf8Len pre + 1 := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hl
  exact ⟨pre ++ [q], [q] ++ post, by simp, by simp [hq]⟩

/-- The text between the quotes of a plain string literal sits in the file at the offset that
`plain?` gives. -/
theorem plain?_anchor {cs : List Char} {t : Token} {o : Nat} {p : List Char}
    (h : t ∈ tokens cs) (hp : t.plain? = some (o, p)) :
    ∃ pre post, cs = pre ++ p ++ post ∧ String.utf8Len pre = o := by
  obtain ⟨pre, post, hcs, hstart⟩ := mem_tokens_anchor h
  obtain ⟨kind, start, text⟩ := t
  simp only at hcs hstart
  subst hstart
  unfold Token.plain? at hp
  split at hp
  · rename_i c rest
    split at hp
    · rename_i hc
      obtain ⟨rfl, hl, -⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨pre', post', h1, h2⟩ := quote_split (pre := pre) (post := post) (by decide) hl
      exact ⟨pre', post', (by rw [show text = _ from rest] at hcs; exact hcs.trans h1), by omega⟩
    · simp at hp
  · rename_i c rest
    split at hp
    · rename_i hc
      obtain ⟨rfl, hl, -⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨pre', post', h1, h2⟩ := quote_split (pre := pre) (post := post) (by decide) hl
      exact ⟨pre', post', (by rw [show text = _ from rest] at hcs; exact hcs.trans h1), by omega⟩
    · simp at hp
  · simp at hp

/-- A field whose characters stand in the file at its offset reads its text there. -/
theorem field_read {s : String} {at' : Stretch} (name : String)
    (h : ∃ pre post, s.toList = pre ++ at'.2 ++ post ∧ String.utf8Len pre = at'.1) :
    (field name at').span.text s.toList = some (field name at').text.toList := by
  obtain ⟨pre, post, hs, ho⟩ := h
  simp only [field, String.toList_ofList]
  exact Mitos.Span.text_eq_some.2 ⟨pre, post, hs, ho, rfl⟩

theorem plain?_start {t : Token} {at' : Stretch} (h : t.plain? = some at') :
    at'.1 = t.start + 1 := by
  unfold Token.plain? at h
  split at h <;> (try split at h) <;> simp_all [Prod.ext_iff]

/-- Every nonempty token consumes at least one byte. -/
theorem utf8Len_pos {cs : List Char} (h : cs ≠ []) : 0 < String.utf8Len cs := by
  cases cs with
  | nil => exact absurd rfl h
  | cons c cs =>
    rw [String.utf8Len_cons]
    exact Nat.add_pos_right _ c.utf8Size_pos

/-- Fuel may run out early. Every token we do emit starts at or beyond the
initial byte position, and the next step starts strictly later. -/
theorem lex_go_sorted (n : Nat) (cs : List Char) (start : Nat) :
    (∀ t ∈ lex.go n cs start, start ≤ t.start) ∧
      (lex.go n cs start).Pairwise (fun t u => t.start < u.start) := by
  induction n generalizing cs start with
  | zero => simp [lex.go]
  | succ n ih =>
    cases cs with
    | nil => simp [lex.go]
    | cons c cs =>
      have hs := (step_spec (c :: cs) (by simp)).2
      rcases hstep : step (c :: cs) with ⟨k, text, rest⟩
      rw [hstep] at hs
      obtain ⟨bound, sorted⟩ := ih rest (start + String.utf8Len text)
      have later : ∀ t ∈ lex.go n rest (start + String.utf8Len text), start < t.start :=
        fun t ht => Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (utf8Len_pos hs)) (bound t ht)
      rw [lex.go, hstep]
      cases k with
      | none => exact ⟨fun t ht => Nat.le_of_lt (later t ht), sorted⟩
      | some kind =>
        refine ⟨fun t ht => ?_, List.Pairwise.cons later sorted⟩
        rcases List.mem_cons.1 ht with rfl | ht
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (later t ht)

theorem tokens_sorted (cs : List Char) :
    (tokens cs).Pairwise (fun t u => t.start < u.start) := by
  unfold tokens lex
  exact List.Pairwise.sublist List.filter_sublist (lex_go_sorted _ cs 0).2

/-- A start belongs to one position, so to one token. -/
theorem tokens_index {cs : List Char} {i j : Nat} {t u : Token} (hi : (tokens cs)[i]? = some t)
    (hj : (tokens cs)[j]? = some u) (h : t.start = u.start) : i = j := by
  obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  have hp := List.pairwise_iff_getElem.1 (tokens_sorted cs)
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (Nat.ne_of_lt (hp i j li lj hij))
  · rfl
  · exact absurd h.symm (Nat.ne_of_lt (hp j i lj li hij))

end Proofs

section Examples

/-- A token as `(kind, start, text)`, so a case below reads at a glance. -/
def Token.view (t : Token) : Kind × Nat × String := (t.kind, t.start, String.ofList t.text)

theorem lex_comment_hides_import :
    (lex "// import \"x\"\nimport \"fmt\"".toList).map Token.view =
      [(.comment, 0, "// import \"x\""), (.ident, 14, "import"), (.interpreted, 21, "\"fmt\"")] := by
  decide +kernel

theorem lex_line_comment_keeps_carriage_return :
    (lex "a // b\r\nc".toList).map Token.view =
      [(.ident, 0, "a"), (.comment, 2, "// b\r"), (.ident, 8, "c")] := by
  decide +kernel

theorem lex_block_comment_holds_quote :
    (lex "/* \" */ x".toList).map Token.view = [(.comment, 0, "/* \" */"), (.ident, 8, "x")] := by
  decide +kernel

theorem lex_unclosed_block_comment_runs_on :
    (lex "x /* y".toList).map Token.view = [(.ident, 0, "x"), (.comment, 2, "/* y")] := by
  decide +kernel

theorem lex_raw_string_holds_newline_and_quote :
    (lex "`a\"b\nc` d".toList).map Token.view = [(.raw, 0, "`a\"b\nc`"), (.ident, 8, "d")] := by
  decide +kernel

theorem lex_escaped_quote_stays_in_string :
    (lex "\"a\\\"b\" c".toList).map Token.view =
      [(.interpreted, 0, "\"a\\\"b\""), (.ident, 7, "c")] := by
  decide +kernel

theorem lex_rune_holds_a_quote :
    (lex "'\"' '\\'' x".toList).map Token.view =
      [(.rune, 0, "'\"'"), (.rune, 4, "'\\''"), (.ident, 9, "x")] := by
  decide +kernel

theorem lex_unclosed_string_ends_at_newline :
    (lex "\"ab\nx".toList).map Token.view =
      [(.bad, 0, "\""), (.ident, 1, "ab"), (.ident, 4, "x")] := by
  decide +kernel

theorem lex_unclosed_literals_do_not_cross_a_newline :
    (lex "\"ab\nc\" 'd\ne'".toList).map Token.view =
      [(.bad, 0, "\""), (.ident, 1, "ab"), (.ident, 4, "c"), (.bad, 5, "\""), (.bad, 7, "'"),
        (.ident, 8, "d"), (.ident, 10, "e"), (.bad, 11, "'")] := by
  decide +kernel

theorem lex_unclosed_raw_string_is_bad :
    (lex "`ab".toList).map Token.view = [(.bad, 0, "`"), (.ident, 1, "ab")] := by
  decide +kernel

theorem lex_offsets_are_bytes :
    (lex "é \"x\"".toList).map (fun t => (t.kind, t.start, t.text)) =
      [(.ident, 0, ['é']), (.interpreted, 3, ['"', 'x', '"'])] := by
  decide +kernel

theorem lex_non_ascii_letters_make_identifiers :
    (lex "ªb x1".toList).map (fun t => (t.kind, t.start, t.text)) =
      [(.ident, 0, ['ª', 'b']), (.ident, 4, ['x', '1'])] := by
  decide +kernel

theorem lex_numbers :
    (lex "1e+5+x 0x1E+y .5 1.5".toList).map Token.view =
      [(.number, 0, "1e+5"), (.punct, 4, "+"), (.ident, 5, "x"), (.number, 7, "0x1E"),
        (.punct, 11, "+"), (.ident, 12, "y"), (.number, 14, ".5"), (.number, 17, "1.5")] := by
  decide +kernel

theorem lex_hex_exponent_takes_its_sign :
    (lex "0x1p-2 a".toList).map Token.view = [(.number, 0, "0x1p-2"), (.ident, 7, "a")] := by
  decide +kernel

theorem lex_dot_is_punct :
    (lex "a.b . c".toList).map Token.view =
      [(.ident, 0, "a"), (.punct, 1, "."), (.ident, 2, "b"), (.punct, 4, "."), (.ident, 6, "c")] := by
  decide +kernel

theorem lex_skips_byte_order_mark :
    (lex "\uFEFFpackage p".toList).map Token.view = [(.ident, 3, "package"), (.ident, 11, "p")] := by
  decide +kernel

theorem tokens_drop_comments :
    (tokens "a /* b */ c // d".toList).map Token.view = [(.ident, 0, "a"), (.ident, 10, "c")] := by
  decide +kernel

theorem repeated_keys_keep_distinct_byte_offsets :
    (tokens "\uFEFF\"é\"/*x*/\"é\"".toList).map (·.plain?) =
      [some (4, ['é']), some (13, ['é'])] := by
  decide +kernel

theorem plain_string_has_a_key :
    (lex "\"a/b\" `c` \"\\x\" `d\re`".toList).map (·.plain?) =
      [some (1, "a/b".toList), some (7, "c".toList), none, none] := by
  decide +kernel

end Examples

end Models.GoLex
