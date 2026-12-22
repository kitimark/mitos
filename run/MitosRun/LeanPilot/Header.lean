module

public import Mitos.Core.Fact

@[expose] public section

/-!
# The explicit imports of a Lean file, with their bytes (#1390)

`readHeader` reads the header of one file from its bytes alone. It gives each import in source order
with the tokens it was written with, or the one `Problem` that stops it. The result is diagnostic:
no relation is admitted from it (`docs/architecture.md`, Lean source analysis).

A header is read only where Lean 4.37.1 (`Lean.Parser.parseHeader`) and Lake
(`Lean.parseImports'`) agree. A header that Lean refuses is `invalid`. One that Lean accepts and
Lake reads as something else is `unsupported`. Neither gives an import, not even one before the
problem. Where it is not worth telling the two apart, the reader refuses: `import A(` is
`unsupported`, whatever the parsers do, and a few forms that Lean accepts, such as `import A..B`,
are refused under an `invalid` label. One gap is known, and it can hide no import: in a file with no
import and no `prelude`, Lean also reads the first token after the header. When that token is not a
word, the reader does not check it, so it reads a file that Lean refuses for `0x`, for `'a`, or for
a tab or an open comment after `#eval`.

`readHeader_laid` is the main theorem: the file is the tokens of the header, in order, with only
whitespace and comments around them, followed by a rest where `statement` reads no import. So a
token's span reads back its own text, spans do not overlap, and no word of the header is left out.
What a block comment is comes from `comment`, which restates Lean's rule. No theorem ties the two.
`run/RunTest/Suite/LeanHeader.lean` compares the reader with both parsers.
-/

namespace MitosRun.LeanPilot

open Mitos (Span)

/-! ## Tokens -/

/-- A word of the header, where its bytes start, and its characters as written. -/
structure Token where
  start : Nat
  text : List Char
  deriving DecidableEq, Repr

def Token.span (t : Token) : Span := ⟨t.start, String.utf8Len t.text⟩

def Token.stop (t : Token) : Nat := t.start + String.utf8Len t.text

/-- One `import`, as written. The module is the parts of its name: an escaped part can hold a dot,
so `«A.B»` is one part and `A.B` is two. -/
structure Import where
  isPublic : Option Token
  isMeta : Option Token
  keyword : Token
  isAll : Option Token
  name : Token
  module : List String
  deriving DecidableEq, Repr

def Import.tokens (i : Import) : List Token :=
  i.isPublic.toList ++ i.isMeta.toList ++ [i.keyword] ++ i.isAll.toList ++ [i.name]

structure Header where
  isModule : Option Token
  isPrelude : Option Token
  imports : List Import
  /-- The first byte that is not part of the header or of the trivia after it. -/
  stop : Nat
  deriving DecidableEq, Repr

def Header.tokens (h : Header) : List Token :=
  h.isModule.toList ++ h.isPrelude.toList ++ h.imports.flatMap Import.tokens

/-- An import that Lean adds and nobody wrote. It has no span. -/
structure Implicit where
  module : List String
  isMeta : Bool
  deriving DecidableEq, Repr

def Header.implicit (h : Header) : List Implicit :=
  if h.isPrelude.isSome then [] else [⟨["Init"], false⟩, ⟨["Init"], true⟩]

inductive ProblemKind where
  | notUtf8
  | tab
  | carriageReturn
  | openComment
  | openEscape
  | missingName
  | trailingDot
  | modifierWithoutModule
  | publicImportAll
  /-- Lean drops the mark with the first token's whitespace. The header after it is not read. -/
  | byteOrderMark
  /-- Lake matches a keyword without its end, so it reads an import in `importA`. -/
  | gluedKeyword
  /-- Lean turns CRLF into LF before it parses, and Lake does not. -/
  | lineBreakInName
  /-- The name ends at a character that could make it part of a longer Lean token. -/
  | nameBoundary
  deriving DecidableEq, Repr

/-- Whether the reader does not trust a header that Lean may accept. -/
def ProblemKind.isUnsupported : ProblemKind → Bool
  | .byteOrderMark | .gluedKeyword | .lineBreakInName | .nameBoundary => true
  | _ => false

def ProblemKind.label : ProblemKind → String
  | .notUtf8 => "invalid:not-utf8"
  | .tab => "invalid:tab"
  | .carriageReturn => "invalid:carriage-return"
  | .openComment => "invalid:open-comment"
  | .openEscape => "invalid:open-escape"
  | .missingName => "invalid:missing-name"
  | .trailingDot => "invalid:trailing-dot"
  | .modifierWithoutModule => "invalid:modifier-without-module"
  | .publicImportAll => "invalid:public-import-all"
  | .byteOrderMark => "unsupported:byte-order-mark"
  | .gluedKeyword => "unsupported:glued-keyword"
  | .lineBreakInName => "unsupported:line-break-in-name"
  | .nameBoundary => "unsupported:name-boundary"

/-- What stops the reader, and the byte where it starts. -/
structure Problem where
  kind : ProblemKind
  at_ : Nat
  deriving DecidableEq, Repr

/-! ## Whitespace and comments -/

/-- The rest of a block comment after its opening, with `depth` more comments open around it. -/
def block : Nat → List Char → Option (List Char × List Char)
  | _, [] => none
  | 0, '-' :: '/' :: cs => some (['-', '/'], cs)
  | depth + 1, '-' :: '/' :: cs => (block depth cs).map fun r => ('-' :: '/' :: r.1, r.2)
  | depth, '/' :: '-' :: cs => (block (depth + 1) cs).map fun r => ('/' :: '-' :: r.1, r.2)
  | depth, c :: cs => (block depth cs).map fun r => (c :: r.1, r.2)

/-- The rest of a block comment after its opening. Lean and Lake skip the first character of it
before they look for an opening or an end, so a slash there is part of neither. -/
def comment : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs => (block 0 cs).map fun r => (c :: r.1, r.2)

/-- `IsTrivia g rest`: `g` is one whitespace character, one line break or one whole comment, when
`rest` follows it. A line comment runs to the end of its line. A doc comment starts a token of
Lean's, so it is not trivia. -/
inductive IsTrivia : List Char → List Char → Prop where
  | space {rest} : IsTrivia [' '] rest
  | newline {rest} : IsTrivia ['\n'] rest
  | crlf {rest} : IsTrivia ['\r', '\n'] rest
  | line {cs rest : List Char} : '\n' ∉ cs → (∀ c ∈ rest.head?, c = '\n') →
      IsTrivia ('-' :: '-' :: cs) rest
  | block {body rest : List Char} : comment (body ++ rest) = some (body, rest) →
      body.head? ≠ some '-' → body.head? ≠ some '!' → IsTrivia ('/' :: '-' :: body) rest

theorem block_append {d : Nat} {cs body rest : List Char} (h : block d cs = some (body, rest)) :
    body ++ rest = cs := by
  induction d, cs using block.induct generalizing body rest with
  | case1 => simp [block] at h
  | case2 cs => simp only [block, Option.some.injEq, Prod.mk.injEq] at h; simp [← h.1, ← h.2]
  | case3 d cs ih | case4 d cs ih =>
    simp only [block, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨b, r⟩, hb, rfl, rfl⟩ := h
    simp [ih hb]
  | case5 d c cs h1 h2 h3 ih =>
    rw [block] at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨b, r⟩, hb, rfl, rfl⟩ := h
      simp [ih hb]
    all_goals simp_all

theorem comment_append {cs body rest : List Char} (h : comment cs = some (body, rest)) :
    body ++ rest = cs ∧ body.head? = cs.head? := by
  cases cs with
  | nil => simp [comment] at h
  | cons c cs =>
    simp only [comment, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨b, r⟩, hb, rfl, rfl⟩ := h
    simp [block_append hb]

/-- Skips whitespace and comments: the byte and the characters after them. -/
def skip (p : Nat) (cs : List Char) : Except Problem (Nat × List Char) :=
  match cs with
  | ' ' :: cs => skip (p + 1) cs
  | '\n' :: cs => skip (p + 1) cs
  | '\r' :: '\n' :: cs => skip (p + 2) cs
  | '\r' :: _ => .error ⟨.carriageReturn, p⟩
  | '\t' :: _ => .error ⟨.tab, p⟩
  | '-' :: '-' :: cs =>
    skip (p + 2 + String.utf8Len (cs.takeWhile (· != '\n'))) (cs.dropWhile (· != '\n'))
  | '/' :: '-' :: cs =>
    if cs.head? = some '-' ∨ cs.head? = some '!' then .ok (p, '/' :: '-' :: cs)
    else match h : comment cs with
      | none => .error ⟨.openComment, p⟩
      | some (body, rest) => skip (p + 2 + String.utf8Len body) rest
  | cs => .ok (p, cs)
termination_by cs.length
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := (List.dropWhile_sublist (p := (· != '\n')) (l := cs)).length_le; omega)
    | (have := congrArg List.length (comment_append h).1; simp at this; omega)

/-! ## Words -/

inductive Part where
  | plain (text : List Char)
  | escaped (text : List Char)
  deriving DecidableEq, Repr

def Part.text : Part → List Char
  | .plain t | .escaped t => t

/-- The part as written. -/
def Part.raw : Part → List Char
  | .plain t => t
  | .escaped t => '«' :: t ++ ['»']

def startsPart (c : Char) : Bool := Lean.isIdFirst c || c == '«'

/-- One part of a name, or `none` where no part starts. The error is an escape with no end. -/
def part (p : Nat) : List Char → Except Problem (Option (Part × List Char))
  | [] => .ok none
  | c :: cs =>
    if c == '«' then
      match cs.dropWhile (· != '»') with
      | [] => .error ⟨.openEscape, p⟩
      | _ :: rest => .ok (some (.escaped (cs.takeWhile (· != '»')), rest))
    else if Lean.isIdFirst c then
      .ok (some (.plain (c :: cs.takeWhile Lean.isIdRest), cs.dropWhile Lean.isIdRest))
    else .ok none

/-- The parts of a name as written, with a dot between each two. -/
def rawName : List Part → List Char
  | [] => []
  | [a] => a.raw
  | a :: b :: rest => a.raw ++ '.' :: rawName (b :: rest)

theorem part_append {p : Nat} {cs rest : List Char} {a : Part}
    (h : part p cs = .ok (some (a, rest))) : a.raw ++ rest = cs ∧ a.raw ≠ [] := by
  cases cs with
  | nil => simp [part] at h
  | cons c cs =>
    simp only [part] at h
    split at h
    · next hc =>
      split at h
      · simp at h
      · next d r hd =>
        simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hq : d = '»' := by
          have := List.head?_dropWhile_not (· != '»') cs
          rw [hd] at this
          simpa using this
        have := List.takeWhile_append_dropWhile (p := (· != '»')) (l := cs)
        rw [hd, hq] at this
        simp_all [Part.raw]
    · split at h
      · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [Part.raw, List.takeWhile_append_dropWhile]
      · simp at h

/-- A dotted name: its parts and what follows. A dot with no part after it is not consumed. -/
def parts (p : Nat) (cs : List Char) : Except Problem (List Part × List Char) :=
  match _h : part p cs with
  | .error e => .error e
  | .ok none => .ok ([], cs)
  | .ok (some (a, '.' :: c :: rest)) =>
    if startsPart c then
      match parts (p + String.utf8Len a.raw + 1) (c :: rest) with
      | .error e => .error e
      | .ok ([], _) => .ok ([a], '.' :: c :: rest)
      | .ok (b :: more, rest) => .ok (a :: b :: more, rest)
    else .ok ([a], '.' :: c :: rest)
  | .ok (some (a, rest)) => .ok ([a], rest)
termination_by cs.length
decreasing_by
  have := congrArg List.length (part_append _h).1
  simp at this ⊢
  omega

/-- A word at `p`, its parts, and the characters after it. `none` when no word starts here. -/
def word (p : Nat) (cs : List Char) : Except Problem (Option (Token × List Part × List Char)) :=
  match parts p cs with
  | .error e => .error e
  | .ok ([], _) => .ok none
  | .ok (ps, rest) => .ok (some (⟨p, rawName ps⟩, ps, rest))

/-- The keyword `k` at `p` and the trivia after it, or `none` when the word there is another one. -/
def keyword (k : String) (p : Nat) (cs : List Char) :
    Except Problem (Option (Token × Nat × List Char)) :=
  match word p cs with
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some (t, _, rest)) =>
    if t.text = k.toList then
      match skip t.stop rest with
      | .error e => .error e
      | .ok (q, rest) => .ok (some (t, q, rest))
    else .ok none

/-! ## Imports -/

/-- Words that Lean's token table holds, so that Lean refuses them as a module name and Lake does
not. `RunTest.Suite.LeanHeader` compares the list with the pinned toolchain's table. -/
def reservedWords : List String :=
  ["Prop", "Sort", "StateRefT", "Type", "_", "abbrev", "add_decl_doc", "all", "assert!",
    "assert_not_exists", "assert_not_imported", "attribute", "axiom", "binder_predicate", "break",
    "builtin_initialize", "by", "catch", "class", "coinductive", "coinductive_fixpoint", "continue",
    "dbg_trace", "debug_assert!", "declare_syntax_cat", "decreasing_by", "def", "deprecated_module",
    "deprecated_syntax", "deriving", "do", "docs_to_verso", "elab", "elab_rules", "else", "end",
    "example", "export", "extends", "finally", "for", "forall", "from", "fun", "grind_pattern",
    "have", "haveI", "hiding", "idbg", "if", "import", "in", "include", "inductive",
    "inductive_fixpoint", "inferInstanceAs", "infix", "infixl", "infixr", "init_grind_norm",
    "init_quot", "initialize", "instance", "leading_parser", "let", "letI", "let_delayed",
    "let_expr", "let_fun", "let_tmp", "local", "logNamedError", "logNamedErrorAt",
    "logNamedWarning", "logNamedWarningAt", "macro", "macro_rules", "match", "match_expr", "meta",
    "module", "monotonicity_by", "mut", "mutual", "namespace", "no_index", "nofun", "nomatch",
    "noncomputable", "nonrec", "notation", "omit", "opaque", "open", "panic!", "partial",
    "partial_fixpoint", "postfix", "prefix", "prelude", "private", "protected", "public", "recall",
    "recall?", "recommended_spelling", "register_error_explanation", "register_tactic_tag",
    "renaming", "repeat", "return", "scoped", "section", "set_option", "show", "show_term_elab",
    "sorry", "structure", "suffices", "syntax", "tactic_alt", "tactic_extension", "tactic_name",
    "tactic_tag", "termination_by", "termination_by?", "then", "theorem", "throwNamedError",
    "throwNamedErrorAt", "trailing_parser", "try", "universe", "unless", "unlock_limits",
    "unreachable!", "unsafe", "until", "variable", "where", "while", "with", "with_weak_namespace"]

/-- `cs` without the prefix `k`, or `cs` itself. -/
def dropKeyword (k : String) (cs : List Char) : List Char :=
  if k.toList.isPrefixOf cs then cs.drop k.length else cs

/-- Whether Lake finds the keyword `k` in the word `w` although Lean reads a longer word. -/
def isGlued (k : String) (w : List Char) : Bool := k.toList.isPrefixOf w && w != k.toList

/-- Whether Lake can read `public`, `meta` or `import` from the front of the word `w` and reach an
import, although Lean reads one longer word. -/
def isGluedImport (w : List Char) : Bool :=
  let rest := dropKeyword "meta" (dropKeyword "public" w)
  if rest.isEmpty then w != "public".toList && w != "meta".toList
  else isGlued "import" rest || (rest == "import".toList && w != rest)

/-- What can touch the end of a name: nothing, whitespace or a comment. Lean looks for a dot there,
so it reads any other token together with the trivia after it, and refuses a minus and a tab. -/
def boundary : List Char → Option ProblemKind
  | [] => none
  | '.' :: _ => some .trailingDot
  | '-' :: '-' :: _ => none
  | '/' :: '-' :: cs =>
    if cs.head? = some '-' ∨ cs.head? = some '!' then some .nameBoundary else none
  | c :: _ => if c.isWhitespace then none else some .nameBoundary

/-- Refuses the word at `p` when `bad` holds of it. -/
def refuseGlued (bad : List Char → Bool) (p : Nat) (cs : List Char) : Except Problem Unit :=
  match word p cs with
  | .ok (some (t, _, _)) => if bad t.text then .error ⟨.gluedKeyword, p⟩ else .ok ()
  | _ => .ok ()

/-- A keyword that may be missing: the state after it, or the same state. -/
def optional (k : String) (p : Nat) (cs : List Char) :
    Except Problem (Option Token × Nat × List Char) :=
  match keyword k p cs with
  | .error e => .error e
  | .ok none => .ok (none, p, cs)
  | .ok (some (t, q, rest)) => .ok (some t, q, rest)

/-- The module name of the import whose `import` is at `kw`, and the trivia after the name. -/
def moduleName (kw p : Nat) (cs : List Char) :
    Except Problem (Token × List String × Nat × List Char) :=
  match word p cs with
  | .error e => .error e
  | .ok none => .error ⟨.missingName, kw⟩
  | .ok (some (t, ps, rest)) =>
    if reservedWords.any (·.toList == t.text) then .error ⟨.missingName, kw⟩
    else if ps.any fun a => a.text.any fun c => c == '\n' || c == '\r' then
      .error ⟨.lineBreakInName, p⟩
    else match boundary rest with
      | some k => .error ⟨k, t.stop⟩
      | none =>
        match skip t.stop rest with
        | .error e => .error e
        | .ok (q, rest) => .ok (t, ps.map (String.ofList ·.text), q, rest)

/-- What Lean refuses in the modifiers of an import. -/
def modifierProblem (isModule : Bool) (pub? meta? all? : Option Token) : Option Problem :=
  if isModule then
    if pub?.isSome then all?.map (⟨.publicImportAll, ·.start⟩) else none
  else (pub? <|> meta? <|> all?).map (⟨.modifierWithoutModule, ·.start⟩)

/-- The import at `p`, or `none` where the header ends. -/
def statement (isModule : Bool) (p : Nat) (cs : List Char) :
    Except Problem (Option (Import × Nat × List Char)) := do
  refuseGlued isGluedImport p cs
  let (pub?, p, cs) ← optional "public" p cs
  refuseGlued isGluedImport p cs
  let (meta?, p, cs) ← optional "meta" p cs
  refuseGlued isGluedImport p cs
  match ← keyword "import" p cs with
  | none => return none
  | some (kw, p, cs) =>
    refuseGlued (isGlued "all") p cs
    let (all?, p, cs) ← optional "all" p cs
    match modifierProblem isModule pub? meta? all? with
    | some e => throw e
    | none =>
      let (name, module, p, cs) ← moduleName kw.start p cs
      return some (⟨pub?, meta?, kw, all?, name, module⟩, p, cs)

/-! ## The layout theorem -/

/-- From byte `p` and characters `cs`, the tokens `ts` and only trivia lead to byte `q` and
characters `ds`. -/
inductive Laid : Nat → List Char → List Token → Nat → List Char → Prop where
  | done {p cs} : Laid p cs [] p cs
  | trivia {p g cs ts q ds} : IsTrivia g cs → Laid (p + String.utf8Len g) cs ts q ds →
      Laid p (g ++ cs) ts q ds
  | token {t : Token} {cs ts q ds} : t.text ≠ [] → Laid t.stop cs ts q ds →
      Laid t.start (t.text ++ cs) (t :: ts) q ds

namespace Laid

theorem append {p cs ts q ds us r es} (h : Laid p cs ts q ds) (h' : Laid q ds us r es) :
    Laid p cs (ts ++ us) r es := by
  induction h with
  | done => exact h'
  | trivia hg _ ih => exact .trivia hg (ih h')
  | token ht _ ih => exact .token ht (ih h')

theorem length_le {p cs ts q ds} (h : Laid p cs ts q ds) :
    ds.length + (ts.map (·.text.length)).sum ≤ cs.length := by
  induction h with
  | done => simp
  | trivia _ _ ih => simp; omega
  | token _ _ ih => simp; omega

theorem length_lt {p cs t ts q ds} (h : Laid p cs ts q ds) (ht : t ∈ ts) (hne : t.text ≠ []) :
    ds.length < cs.length := by
  have h1 := h.length_le
  have h2 := List.length_pos_iff.2 hne
  obtain ⟨a, b, rfl⟩ := List.append_of_mem ht
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1
  omega

/-- What was read is a prefix of the input, and the byte after it counts its UTF-8 bytes. -/
theorem prefix_eq {p cs ts q ds} (h : Laid p cs ts q ds) :
    ∃ pre, cs = pre ++ ds ∧ q = p + String.utf8Len pre := by
  induction h with
  | done => exact ⟨[], by simp⟩
  | @trivia _ g _ _ _ _ _ _ ih =>
    obtain ⟨pre, rfl, rfl⟩ := ih
    exact ⟨g ++ pre, by simp, by simp [Nat.add_assoc]⟩
  | @token t _ _ _ _ _ _ ih =>
    obtain ⟨pre, rfl, rfl⟩ := ih
    exact ⟨t.text ++ pre, by simp, by simp [Token.stop, Nat.add_assoc]⟩

/-- Each token stands in the input at its byte. -/
theorem mem {p cs ts q ds} (h : Laid p cs ts q ds) {t : Token} (ht : t ∈ ts) :
    ∃ pre post, cs = pre ++ t.text ++ post ∧ p + String.utf8Len pre = t.start := by
  induction h with
  | done => simp at ht
  | @trivia _ g _ _ _ _ _ _ ih =>
    obtain ⟨pre, post, rfl, h⟩ := ih ht
    exact ⟨g ++ pre, post, by simp, by simp [← h, Nat.add_assoc]⟩
  | @token u _ _ _ _ _ _ ih =>
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨[], _, by simp; rfl, by simp⟩
    · obtain ⟨pre, post, rfl, h⟩ := ih ht
      exact ⟨u.text ++ pre, post, by simp, by simp [← h, Token.stop, Nat.add_assoc]⟩

theorem le_start {p cs ts q ds} (h : Laid p cs ts q ds) {t : Token} (ht : t ∈ ts) :
    p ≤ t.start := by
  obtain ⟨_, _, _, h⟩ := h.mem ht
  omega

/-- The tokens are in source order and do not overlap. -/
theorem pairwise {p cs ts q ds} (h : Laid p cs ts q ds) :
    ts.Pairwise fun a b => a.stop ≤ b.start := by
  induction h with
  | done => exact .nil
  | trivia _ _ ih => exact ih
  | token _ h ih => exact .cons (fun _ hb => h.le_start hb) ih

end Laid

theorem skip_laid {p q : Nat} {cs ds : List Char} (h : skip p cs = .ok (q, ds)) :
    Laid p cs [] q ds := by
  fun_induction skip p cs with
  | case1 p cs ih => exact .trivia (g := [' ']) .space (ih h)
  | case2 p cs ih => exact .trivia (g := ['\n']) .newline (ih h)
  | case3 p cs ih => exact .trivia (g := ['\r', '\n']) .crlf (ih h)
  | case4 | case5 | case8 => simp at h
  | case6 p cs ih =>
    have hg : '\n' ∉ cs.takeWhile (· != '\n') := fun hm => by
      simpa using List.all_eq_true.1 (List.all_takeWhile (p := (· != '\n')) (l := cs)) _ hm
    have h2 : String.utf8Len ('-' :: '-' :: cs.takeWhile (· != '\n')) =
        2 + String.utf8Len (cs.takeWhile (· != '\n')) := by
      simp [show '-'.utf8Size = 1 from rfl]; omega
    have he : ∀ c ∈ (cs.dropWhile (· != '\n')).head?, c = '\n' := fun c hc => by
      have := List.head?_dropWhile_not (· != '\n') cs
      rw [Option.mem_def.1 hc] at this
      simpa using this
    have := Laid.trivia (p := p) (.line hg he) (by rw [h2, ← Nat.add_assoc]; exact ih h)
    simpa [List.takeWhile_append_dropWhile] using this
  | case7 => cases h; exact .done
  | case9 p cs hc body rest hb ih =>
    have h2 : String.utf8Len ('/' :: '-' :: body) = 2 + String.utf8Len body := by
      simp [show '-'.utf8Size = 1 from rfl, show '/'.utf8Size = 1 from rfl]; omega
    obtain ⟨ha, hh⟩ := comment_append hb
    have := Laid.trivia (p := p) (.block (by rw [ha]; exact hb) (fun h => hc (.inl (hh ▸ h)))
      (fun h => hc (.inr (hh ▸ h))))
      (by rw [h2, ← Nat.add_assoc]; exact ih h)
    simpa [ha] using this
  | case10 => cases h; exact .done

theorem parts_append {p : Nat} {cs rest : List Char} {ps : List Part}
    (h : parts p cs = .ok (ps, rest)) : rawName ps ++ rest = cs ∧ (ps ≠ [] → rawName ps ≠ []) := by
  fun_induction parts p cs generalizing ps rest with
  | case1 | case3 => simp at h
  | case2 => cases h; simp [rawName]
  | case5 p cs a c r he hc b more r' hm ih =>
    have ha := part_append he
    have hi := (ih hm).1
    cases h
    simp only [rawName, List.append_assoc, List.cons_append, hi]
    simp [ha]
  | case4 p cs a c r he | case6 p cs a c r he | case7 p cs a r _ he =>
    cases h; simpa [rawName] using part_append he

theorem word_eq {p : Nat} {cs rest : List Char} {t : Token} {ps : List Part}
    (h : word p cs = .ok (some (t, ps, rest))) :
    t.start = p ∧ t.text = rawName ps ∧ t.text ≠ [] ∧ t.text ++ rest = cs := by
  unfold word at h
  split at h
  · simp at h
  · simp at h
  · next ps' r hne hp =>
    have := parts_append hp
    simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, this.2 (by rintro rfl; simp_all), this.1⟩

theorem word_laid {p : Nat} {cs rest : List Char} {t : Token} {ps : List Part}
    (h : word p cs = .ok (some (t, ps, rest))) : Laid p cs [t] t.stop rest := by
  obtain ⟨rfl, _, hne, rfl⟩ := word_eq h
  exact .token hne .done

theorem keyword_laid {k : String} {p q : Nat} {cs rest : List Char} {t : Token}
    (h : keyword k p cs = .ok (some (t, q, rest))) :
    Laid p cs [t] q rest ∧ t.text = k.toList := by
  unfold keyword at h
  split at h <;> try simp at h
  next u _ r hw =>
  split at h
  · next hk =>
    split at h <;> simp at h
    next q' r' hs =>
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨(word_laid hw).append (skip_laid hs), hk⟩
  · simp at h

theorem optional_laid {k : String} {p q : Nat} {cs rest : List Char} {t? : Option Token}
    (h : optional k p cs = .ok (t?, q, rest)) :
    Laid p cs t?.toList q rest ∧ ∀ t ∈ t?, t.text = k.toList := by
  unfold optional at h
  split at h <;> simp at h
  · obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨.done, by simp⟩
  · next t q' r hk =>
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨(keyword_laid hk).1, by simpa using (keyword_laid hk).2⟩

theorem moduleName_laid {kw p q : Nat} {cs rest : List Char} {t : Token} {m : List String}
    (h : moduleName kw p cs = .ok (t, m, q, rest)) :
    Laid p cs [t] q rest ∧
      ∃ ps : List Part, t.text = rawName ps ∧ m = ps.map (String.ofList ·.text) := by
  unfold moduleName at h
  split at h <;> try simp at h
  next u ps r hw =>
  split at h <;> try simp at h
  split at h <;> try simp at h
  split at h <;> try simp at h
  split at h <;> simp at h
  next q' r' hs =>
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact ⟨(word_laid hw).append (skip_laid hs), ps, (word_eq hw).2.1, rfl⟩

theorem bind_ok {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-- What the tokens of an import say: each keyword is itself, and the name spells the module. -/
structure Import.Spelled (i : Import) : Prop where
  isPublic : ∀ t ∈ i.isPublic, t.text = "public".toList
  isMeta : ∀ t ∈ i.isMeta, t.text = "meta".toList
  keyword : i.keyword.text = "import".toList
  isAll : ∀ t ∈ i.isAll, t.text = "all".toList
  name : ∃ ps : List Part, i.name.text = rawName ps ∧ i.module = ps.map (String.ofList ·.text)

theorem statement_laid {m : Bool} {p q : Nat} {cs rest : List Char} {i : Import}
    (h : statement m p cs = .ok (some (i, q, rest))) :
    Laid p cs i.tokens q rest ∧ i.Spelled ∧ modifierProblem m i.isPublic i.isMeta i.isAll = none := by
  simp only [statement, bind_ok] at h
  obtain ⟨_, _, ⟨pub?, p1, c1⟩, h1, _, _, ⟨meta?, p2, c2⟩, h2, _, _, k, h3, h⟩ := h
  split at h
  · simp [pure, Except.pure] at h
  · next kw p3 c3 =>
    simp only [bind_ok] at h
    obtain ⟨_, _, ⟨all?, p4, c4⟩, h4, h⟩ := h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · next hm =>
      simp only [bind_ok] at h
      obtain ⟨⟨name, module, p5, c5⟩, h5, h⟩ := h
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have l1 := optional_laid h1
      have l2 := optional_laid h2
      have l3 := keyword_laid h3
      have l4 := optional_laid h4
      have l5 := moduleName_laid h5
      exact ⟨((((l1.1.append l2.1).append l3.1).append l4.1).append l5.1),
        ⟨l1.2, l2.2, l3.2, l4.2, l5.2⟩, hm⟩

/-! ## The header -/

/-- The imports from `p` to the end of the header. -/
def imports (isModule : Bool) (p : Nat) (cs : List Char) :
    Except Problem (List Import × Nat × List Char) :=
  match _h : statement isModule p cs with
  | .error e => .error e
  | .ok none => .ok ([], p, cs)
  | .ok (some (i, q, rest)) =>
    match imports isModule q rest with
    | .error e => .error e
    | .ok (is, r, rest) => .ok (i :: is, r, rest)
termination_by cs.length
decreasing_by
  have hs := statement_laid _h
  exact hs.1.length_lt (t := i.keyword) (by simp [Import.tokens]) (by rw [hs.2.1.keyword]; decide)

/-- Lean reads the word after a header with no import together with the trivia after it, and refuses
the file when that trivia is broken. -/
def checkNext (p : Nat) (cs : List Char) : Except Problem Unit :=
  match word p cs with
  | .error e => .error e
  | .ok none => .ok ()
  | .ok (some (t, _, rest)) => (skip t.stop rest).map fun _ => ()

/-- The header of a file's characters, and the characters that it does not reach. -/
def header (cs : List Char) : Except Problem (Header × List Char) := do
  if cs.head? = some '\uFEFF' then throw ⟨.byteOrderMark, 0⟩
  let (p, cs) ← skip 0 cs
  refuseGlued (isGlued "module") p cs
  let (module?, p, cs) ← optional "module" p cs
  refuseGlued (isGlued "prelude") p cs
  let (prelude?, p, cs) ← optional "prelude" p cs
  if prelude?.isNone then checkNext p cs
  let (is, p, cs) ← imports module?.isSome p cs
  return (⟨module?, prelude?, is, p⟩, cs)

theorem imports_laid {m : Bool} {p q : Nat} {cs rest : List Char} {is : List Import}
    (h : imports m p cs = .ok (is, q, rest)) :
    Laid p cs (is.flatMap Import.tokens) q rest ∧
      (∀ i ∈ is, i.Spelled ∧ modifierProblem m i.isPublic i.isMeta i.isAll = none) ∧
      statement m q rest = .ok none := by
  fun_induction imports m p cs generalizing is with
  | case1 | case3 => simp at h
  | case2 p cs he => cases h; exact ⟨.done, by simp, he⟩
  | case4 p cs i q' r he is' q'' r' hm ih =>
    cases h
    have hs := statement_laid he
    have hi := ih hm
    simp only [List.flatMap_cons, List.forall_mem_cons]
    exact ⟨hs.1.append hi.1, ⟨hs.2, hi.2.1⟩, hi.2.2⟩

/-- The file is the tokens of its header, in order, with only whitespace and comments around them,
and a rest. Each token says what its field claims, and no import starts at the rest. -/
theorem header_laid {cs rest : List Char} {h : Header} (hh : header cs = .ok (h, rest)) :
    Laid 0 cs h.tokens h.stop rest ∧
      (∀ t ∈ h.isModule, t.text = "module".toList) ∧
      (∀ t ∈ h.isPrelude, t.text = "prelude".toList) ∧
      (∀ i ∈ h.imports, i.Spelled ∧
        modifierProblem h.isModule.isSome i.isPublic i.isMeta i.isAll = none) ∧
      statement h.isModule.isSome h.stop rest = .ok none := by
  unfold header at hh
  split at hh
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hh
  · simp only [bind_ok] at hh
    obtain ⟨⟨p0, c0⟩, h0, _, _, ⟨m?, p1, c1⟩, h1, _, _, ⟨pr?, p2, c2⟩, h2, hh⟩ := hh
    have hh : ∃ a, imports m?.isSome p2 c2 = .ok a ∧
        (pure (⟨m?, pr?, a.1, a.2.1⟩, a.2.2) : Except Problem _) = .ok (h, rest) := by
      split at hh
      · obtain ⟨_, _, hh⟩ := bind_ok.1 hh; exact bind_ok.1 hh
      · exact bind_ok.1 hh
    obtain ⟨⟨is, p3, c3⟩, h3, hh⟩ := hh
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    have l1 := optional_laid h1
    have l2 := optional_laid h2
    have l3 := imports_laid h3
    exact ⟨by simpa [Header.tokens] using (((skip_laid h0).append l1.1).append l2.1).append l3.1,
      l1.2, l2.2, l3.2.1, l3.2.2⟩

/-! ## The bytes of a file -/

/-- The first byte from `i` on where no UTF-8 character starts, or the end. -/
def badByte (b : ByteArray) (i : Nat) : Nat → Nat
  | 0 => i
  | fuel + 1 => match b.utf8DecodeChar? i with
    | some c => badByte b (i + c.utf8Size) fuel
    | none => i

/-- The header of a file, from its bytes. -/
def readHeader (b : ByteArray) : Except Problem Header :=
  match String.fromUTF8? b with
  | none => .error ⟨.notUtf8, badByte b 0 b.size⟩
  | some s => (header s.toList).map (·.1)

/-- **The layout of a header that is read.** The bytes are UTF-8 text `s`, and `s` is the tokens of
the header with only whitespace and comments around them, up to `stop`, where no import starts. -/
theorem readHeader_laid {b : ByteArray} {h : Header} (hh : readHeader b = .ok h) :
    ∃ s : String, s.toByteArray = b ∧ ∃ rest, Laid 0 s.toList h.tokens h.stop rest ∧
      statement h.isModule.isSome h.stop rest = .ok none := by
  unfold readHeader at hh
  split at hh
  · simp at hh
  · next s hs =>
    cases hr : header s.toList with
    | error e => simp [hr, Except.map] at hh
    | ok r =>
      simp only [hr, Except.map, Except.ok.injEq] at hh
      subst hh
      refine ⟨s, ?_, r.2, (header_laid hr).1, (header_laid hr).2.2.2.2⟩
      unfold String.fromUTF8? at hs
      split at hs <;> simp at hs
      subst hs; rfl

/-- **Anchoring.** The bytes at each token's span are the token's text. -/
theorem readHeader_anchored {b : ByteArray} {h : Header} (hh : readHeader b = .ok h)
    {t : Token} (ht : t ∈ h.tokens) :
    b.extract t.start t.stop = (String.ofList t.text).toByteArray := by
  obtain ⟨s, rfl, rest, hl, _⟩ := readHeader_laid hh
  obtain ⟨pre, post, hs, hp⟩ := hl.mem ht
  exact Span.text_toByteArray (sp := t.span)
    (Span.text_eq_some.2 ⟨pre, post, hs, by simpa [Token.span] using hp, rfl⟩)

/-- **Order.** The tokens are in source order and do not overlap. -/
theorem readHeader_pairwise {b : ByteArray} {h : Header} (hh : readHeader b = .ok h) :
    h.tokens.Pairwise fun a b => a.stop ≤ b.start := by
  obtain ⟨_, _, _, hl, _⟩ := readHeader_laid hh
  exact hl.pairwise

/-- **Spelling.** The keywords of each import are the keywords, its name token spells its module,
and Lean allows its modifiers. -/
theorem readHeader_spelled {b : ByteArray} {h : Header} (hh : readHeader b = .ok h) :
    ∀ i ∈ h.imports, i.Spelled ∧
      modifierProblem h.isModule.isSome i.isPublic i.isMeta i.isAll = none := by
  unfold readHeader at hh
  split at hh
  · simp at hh
  · next s hs =>
    cases hr : header s.toList with
    | error e => simp [hr, Except.map] at hh
    | ok r =>
      simp only [hr, Except.map, Except.ok.injEq] at hh
      subst hh
      exact (header_laid hr).2.2.2.1

end MitosRun.LeanPilot
