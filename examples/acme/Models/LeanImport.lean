module

public import Mitos.Core
public import Models.GoLex
public import Models.LeanFiles

@[expose] public section

/-!
# The LeanImport model

A Lean file starts with a header: `module`, `prelude` and the imports, each at most once but the last.
Each import is one `lean.import`, whose key is the module's name as written, `Mitos.«Core»` included.
Every file has exactly one of three more observations:

- `lean.header`, when Lean and Lake read the header alike. Its `end` is empty, at the first
  character after the header and the blanks that follow it. With no `prelude` field, Lean adds the
  imports of `Init`, which have no text.
- `lean.header-invalid`, when Lean reports an error in the header. `at` is where it stops.
- `lean.header-unsupported`, when Lean takes the header and Lake reads another one. `at` is the
  first word that they read differently. A file that starts with a byte order mark has it too, with
  the mark as `at`: both read an empty header there, whatever the file imports.

A file with one of the two gaps has no `lean.import` (`gaps_alone`).

## What Lean reads

The definitions follow the header parser of Lean 4.37.1, `Lean.Parser.parseHeader`:

    header := module? prelude? import*
    import := public? meta? "import" all? name

A *word* is a name as Lean scans it, such as `A.«b c».d`, or a keyword. Blanks may follow each word:
spaces, line ends, line comments and nested block comments. A tab or a carriage return outside a
comment is an error, but for the return of a CRLF. A doc comment is a token and no blank.

An error has two effects. After a whole `import` keyword, and where Lean looks for `module` or
`prelude`, it makes the header invalid. Before that keyword it only means that no import starts here,
so the header ends (`intro`). In `import A`, a line end, and `import` with a tab after it, the header
ends after `A`, and Lean reports the tab later, as an error of the file.

## What Lake reads

Lake finds the imports with a parser of its own, `Lean.parseImports'`. It takes a keyword at the start
of a longer word: `import allFoo` is `import all Foo` to it, and a declaration `importance` after the
header imports `ance`. It also takes a lone carriage return for a blank, and keeps a CRLF inside `«»`,
which Lean reads as a line feed.

## What the model does not check

- **A symbol or a literal that Lean cannot scan**, such as `@[` or `:` with a tab after it, `binop%`
  with a lone carriage return after it, or a string with no end. The model reads names and keywords
  only. When such a token stands after the header, touches its last name, or stands in the place of
  `module` or of a name, the model can call a header valid or unsupported that Lean refuses, with the
  imports before the token. Or it can put `at` before the place where Lean stops: at the start of a
  literal, or at a modifier that Lean would refuse next. Lean compiles no such file.
- **A `$`.** Lean's parsers for syntax quotations take `$x:import` for an import and `$x:ident` for a
  name, with no message, and `lean` then fails on the file. The model ends the header at the first, and
  calls the second invalid. They also take `$x` for `module`, `$x:prelude` for `prelude` and `$x:header`
  for the whole header. The model ends the header there. `lean` prints a panic, loads no import, and
  can still compile the file.

In no such file does the model leave out an import that stands before the token.
-/

namespace Models.LeanImport

open Models.GoLex (Stretch field)

/-- The class that the policy for Lean files gives the path. -/
def classify (path : String) : Mitos.FileClass := LeanFiles.classify path

/-! ## Characters and keywords -/

/-- The letters beside the ASCII ones that can start a part of a name, as code points, both ends
included. `λ`, `Π`, `Σ`, `×` and `÷` are symbols. -/
def letterRanges : List (Nat × Nat) :=
  [ (0xc0, 0xd6), (0xd8, 0xf6), (0xf8, 0x17f),           -- Latin
    (0x391, 0x39f), (0x3a1, 0x3a2), (0x3a4, 0x3a9),       -- Greek capitals
    (0x3b1, 0x3ba), (0x3bc, 0x3fb),                       -- Greek and Coptic
    (0x1f00, 0x1ffe),                                     -- polytonic Greek
    (0x2100, 0x214f),                                     -- letterlike symbols, such as ℕ
    (0x1d49c, 0x1d59f) ]                                  -- mathematical script and Fraktur

/-- The subscripts, which can stand in a part of a name but not start it. -/
def subscriptRanges : List (Nat × Nat) :=
  [(0x2080, 0x2089), (0x2090, 0x209c), (0x1d62, 0x1d6a), (0x2c7c, 0x2c7c)]

def inRanges (rs : List (Nat × Nat)) (c : Char) : Bool :=
  rs.any fun r => decide (r.1 ≤ c.toNat) && decide (c.toNat ≤ r.2)

def isFirst (c : Char) : Bool := c.isAlpha || c == '_' || inRanges letterRanges c

def isRest (c : Char) : Bool :=
  isFirst c || c.isDigit || c == '\'' || c == '!' || c == '?' || inRanges subscriptRanges c

/-- The tokens of Lean 4.37.1 that start as a name does. A header is read before any import adds one.
A word is a token, and no name, when one of these reaches at least as far. -/
def tokens : List (List Char) :=
  [ "Prop", "Sort", "StateRefT", "Type", "_", "abbrev", "add_decl_doc", "all", "assert!",
    "assert_not_exists", "assert_not_imported", "attribute", "axiom", "binder_predicate", "binop%",
    "binop_lazy%", "binrel%", "binrel_no_prop%", "break", "builtin_initialize", "by", "catch",
    "class", "clear%", "coinductive", "coinductive_fixpoint", "continue", "contract_eposts%",
    "dbg_trace", "debug_assert!", "decl_name%", "declare_syntax_cat", "decreasing_by", "def",
    "default_or_ofNonempty%", "deprecated_module", "deprecated_syntax", "deriving", "do",
    "docs_to_verso", "elab", "elabToSyntax%", "elab_rules", "else", "end", "ensure_expected_type%",
    "ensure_type_of%", "example", "export", "extends", "finally", "for", "for_in%", "for_in'%",
    "forall", "from", "fun", "gen_injective_theorems%", "grind_pattern", "have", "haveI", "hiding",
    "idbg", "if", "import", "in", "include", "inductive", "inductive_fixpoint", "inferInstanceAs",
    "infix", "infixl", "infixr", "init_grind_norm", "init_quot", "initialize", "instance",
    "leading_parser", "leftact%", "let", "letI", "let_delayed", "let_expr", "let_fun", "let_mvar%",
    "let_tmp", "let_λ", "local", "logNamedError", "logNamedErrorAt", "logNamedWarning",
    "logNamedWarningAt", "macro", "macro_rules", "match", "match_expr", "meta", "module",
    "monotonicity_by", "mut", "mutual", "namespace", "no_error_if_unused%", "no_implicit_lambda%",
    "no_index", "nofun", "nomatch", "noncomputable", "nonrec", "notation", "omit", "opaque", "open",
    "panic!", "partial", "partial_fixpoint", "postfix", "prefix", "prelude", "private",
    "private_decl%", "protected", "public", "recall", "recall?", "recommended_spelling",
    "register_error_explanation", "register_tactic_tag", "renaming", "repeat", "return",
    "rightact%", "scoped", "section", "sepBy(", "sepBy1(", "set_option", "show", "show_term_elab",
    "sorry", "struct_inst_default%", "structure", "suffices", "syntax", "tactic_alt",
    "tactic_extension", "tactic_name", "tactic_tag", "termination_by", "termination_by?", "then",
    "theorem", "throwNamedError", "throwNamedErrorAt", "trailing_parser", "try", "type_of%",
    "unicode(", "universe", "unless", "unlock_limits", "unop%", "unreachable!", "unsafe", "until",
    "value_of%", "variable", "wait_for_expected_type%", "wait_if_contains_mvar%",
    "wait_if_type_contains_mvar%", "wait_if_type_mvar%", "where", "while", "with", "with_decl_name%",
    "with_weak_namespace" ].map String.toList

/-! ## Blanks and words

A place in the file is what is left of the file there. -/

/-- A reading that ends well, or the place where Lean stops. -/
abbrev Read (α : Type) : Type := Except (List Char) α

inductive Blank where
  | code
  | line
  /-- In a block comment, with `depth` more around it. -/
  | block (depth : Nat)

/-- What is left after the blanks at the start. `cr` says that a lone carriage return is one, as it is
to Lake. The character after a comment's opening is skipped unread, so a slash there closes nothing. -/
def skip (cr : Bool) : Blank → List Char → Read (List Char)
  | .code, '-' :: '-' :: rest => skip cr .line rest
  | .code, '/' :: '-' :: c :: rest =>
    if c = '-' ∨ c = '!' then .ok ('/' :: '-' :: c :: rest) else skip cr (.block 0) rest
  | .code, ['/', '-'] => .error []
  | .code, '\r' :: '\n' :: rest => skip cr .code rest
  | .code, c :: rest =>
    if c = ' ' ∨ c = '\n' ∨ (c = '\r' ∧ cr = true) then skip cr .code rest
    else if c = '\t' ∨ c = '\r' then .error (c :: rest)
    else .ok (c :: rest)
  | .line, c :: rest => skip cr (if c = '\n' then .code else .line) rest
  | .block 0, '-' :: '/' :: rest => skip cr .code rest
  | .block (d + 1), '-' :: '/' :: rest => skip cr (.block d) rest
  | .block d, '/' :: '-' :: rest => skip cr (.block (d + 1)) rest
  | .block d, _ :: rest => skip cr (.block d) rest
  | .block _, [] => .error []
  | _, [] => .ok []

def blanks : List Char → Read (List Char) := skip false .code

/-- A piece of the file, and what follows it. -/
structure Cut where
  text : List Char
  after : List Char
  deriving DecidableEq

/-- The place where the piece starts. -/
def Cut.place (c : Cut) : List Char := c.text ++ c.after

def Cut.push (c : Char) (w : Cut) : Cut := { w with text := c :: w.text }

/-- Where the scan of a name stands. -/
inductive Within where
  /-- At a character that starts a part. -/
  | start
  | bare
  /-- After a `«`. The part starts at `from'`. -/
  | escaped (from' : List Char)
  /-- After the `»`. -/
  | closed

def startsPart (c : Char) : Bool := c == '«' || isFirst c

def scan : Within → List Char → Read Cut
  | .start, c :: rest => (scan (if c = '«' then .escaped rest else .bare) rest).map (.push c)
  | .escaped from', c :: rest =>
    (scan (if c = '»' then .closed else .escaped from') rest).map (.push c)
  | .bare, c :: rest =>
    if isRest c then (scan .bare rest).map (.push c)
    else if c = '.' ∧ rest.head?.any startsPart then (scan .start rest).map (.push c)
    else .ok ⟨[], c :: rest⟩
  | .closed, c :: rest =>
    if c = '.' ∧ rest.head?.any startsPart then (scan .start rest).map (.push c)
    else .ok ⟨[], c :: rest⟩
  | .escaped from', [] => .error from'
  | _, [] => .ok ⟨[], []⟩

/-- The word at the start, when one is there. -/
def word (s : List Char) : Read (Option Cut) :=
  if s.head?.any startsPart then (scan .start s).map some else .ok none

/-- The word at the start, and what is left after its blanks. -/
def spaced (s : List Char) : Read (Option (Cut × List Char)) := do
  match ← word s with
  | none => return none
  | some w => return some (w, ← blanks w.after)

/-! ## The header -/

/-- The keyword `k`, when it is the word at the start. Lean reads the word and its blanks to tell, so
an error in them is one also when the word is another. -/
def keyword (k : String) (s : List Char) : Read (Option Cut × List Char) := do
  match ← spaced s with
  | some (w, rest) => return if w.text = k.toList then (some w, rest) else (none, s)
  | none => return (none, s)

def isToken (s : List Char) (w : Cut) : Bool :=
  tokens.any fun t => t.isPrefixOf s && decide (w.text.length ≤ t.length)

/-- A raw string, such as `r"a"` or `r#"a"#`, starts here. Lean looks for one before a name. -/
def startsRaw : List Char → Bool
  | 'r' :: rest => (rest.dropWhile (· == '#')).head? == some '"'
  | _ => false

/-- A module's name. Lean looks for a dot right after it. It refuses one, unless it starts `..`, `.(` or
`.{`, and it refuses an error in a word that stands there, or in that word's blanks. -/
def name (s : List Char) : Read (Cut × List Char) := do
  let some (w, rest) ← spaced s | throw s
  if isToken s w || startsRaw s then throw s
  match w.after with
  | '.' :: next =>
    if next.head?.any (· ∈ ['.', '(', '{']) then return (w, rest) else throw (← blanks next)
  | next =>
    let _ ← spaced next
    return (w, rest)

/-- An import. `site` is its `import` keyword. -/
structure Import where
  public? : Option Cut
  meta? : Option Cut
  site : Cut
  all? : Option Cut
  name : Cut
  deriving DecidableEq

/-- An import's words up to `import`. An error before the end of that keyword's blanks says that no
import starts here. -/
def intro (s : List Char) : Option (Option Cut × Option Cut × Cut × List Char) :=
  let words : Read _ := do
    let (p, s) ← keyword "public" s
    let (m, s) ← keyword "meta" s
    let (i, s) ← keyword "import" s
    return (p, m, i, s)
  match words with
  | .ok (p, m, some i, s) => some (p, m, i, s)
  | _ => none

/-- At most `n` imports, and what is left after them. -/
def imports : Nat → List Char → Read (List Import × List Char)
  | 0, s => .ok ([], s)
  | n + 1, s =>
    match intro s with
    | none => .ok ([], s)
    | some (p, m, i, s) => do
      let (a, s) ← keyword "all" s
      let (x, s) ← name s
      let (is, s) ← imports n s
      return (⟨p, m, i, a, x⟩ :: is, s)

structure Header where
  module? : Option Cut
  /-- What is left after `module`, or after the first blanks without it. -/
  next : List Char
  prelude? : Option Cut
  imports : List Import
  rest : List Char

/-- The words of a header. The number of characters left bounds the number of imports
(`imports_enough`). -/
def words (s : List Char) : Read Header := do
  let (m, next) ← keyword "module" (← blanks s)
  let (p, s) ← keyword "prelude" next
  let (is, rest) ← imports s.length s
  return ⟨m, next, p, is, rest⟩

/-- A modifier that Lean refuses once it has read the words: any without `module`, and `all` on a
`public import`. -/
def misused (h : Header) : Option Cut :=
  h.imports.findSome? fun i =>
    if h.module?.isNone then i.public? <|> i.meta? <|> i.all?
    else if i.public?.isSome then i.all? else none

/-! ## Lake's reading -/

/-- `k` at the start, even of a longer word, and what is left after Lake's blanks. -/
def lakeKeyword (k : String) (s : List Char) : Option (List Char) :=
  if k.toList.isPrefixOf s then (skip true .code (s.drop k.length)).toOption else none

/-- As `lakeKeyword`, for a keyword that need not be there. -/
def lakeOptional (k : String) (s : List Char) : Option (List Char) :=
  if k.toList.isPrefixOf s then lakeKeyword k s else some s

/-- Lake reads an import here. -/
def lakeImports (s : List Char) : Bool :=
  ((lakeOptional "public" s).bind (lakeOptional "meta")).bind (lakeKeyword "import") |>.isSome

/-- Lake reads the name otherwise: it takes an `all` from its front, or keeps a CRLF in it. -/
def lakeRenames (i : Import) : Bool :=
  i.all?.isNone && "all".toList.isPrefixOf i.name.text ||
    (i.name.text.zip i.name.text.tail).contains ('\r', '\n')

/-- The first place that Lake reads otherwise in a header that Lean takes. -/
def differs (s : List Char) (h : Header) : Option (List Char) :=
  if s.head? = some '\uFEFF' then some s
  else if h.module?.isNone && "module".toList.isPrefixOf h.next then some h.next
  else if h.prelude?.isNone && "prelude".toList.isPrefixOf h.next then some h.next
  else match h.imports.find? lakeRenames with
    | some i => some i.name.place
    | none => if lakeImports h.rest then some h.rest else none

/-! ## What a file states -/

/-- The word at a place, or else its first character. At the end of the file it is empty. -/
def pointer (s : List Char) : Cut :=
  match word s with
  | .ok (some w) => w
  | _ => ⟨s.take 1, s.drop 1⟩

inductive Verdict where
  | header (h : Header)
  | invalid (at' : Cut)
  | unsupported (at' : Cut)

def read (s : List Char) : Verdict :=
  match words s with
  | .error at' => .invalid (pointer at')
  | .ok h =>
    match misused h with
    | some at' => .invalid at'
    | none =>
      match differs s h with
      | some at' => .unsupported (pointer at')
      | none => .header h

/-- Where a piece of the file `s` stands in it. -/
def Cut.stretch (s : List Char) (c : Cut) : Stretch :=
  (String.utf8Len s - String.utf8Len c.place, c.text)

inductive Entry where
  | import (public? meta? : Option Stretch) (site : Stretch) (all? : Option Stretch) (name : Stretch)
  | header (end' : Stretch) (module? prelude? : Option Stretch)
  | invalid (at' : Stretch)
  | unsupported (at' : Stretch)
  deriving DecidableEq

def Import.entry (s : List Char) (i : Import) : Entry :=
  .import (i.public?.map (·.stretch s)) (i.meta?.map (·.stretch s)) (i.site.stretch s)
    (i.all?.map (·.stretch s)) (i.name.stretch s)

/-- What the file states, in its order. -/
def entries (s : List Char) : List Entry :=
  match read s with
  | .header h =>
    h.imports.map (·.entry s) ++
      [.header (Cut.stretch s ⟨[], h.rest⟩) (h.module?.map (·.stretch s)) (h.prelude?.map (·.stretch s))]
  | .invalid at' => [.invalid (at'.stretch s)]
  | .unsupported at' => [.unsupported (at'.stretch s)]

def optional (name : String) (at' : Option Stretch) : List Mitos.Field :=
  (at'.map (field name)).toList

def Entry.observation : Entry → Mitos.Observation
  | .import p m i a x =>
    { type := "lean.import"
      fields := optional "public" p ++ optional "meta" m ++ field "import" i :: optional "all" a ++
        [field "name" x] }
  | .header e m p =>
    { type := "lean.header", fields := field "end" e :: optional "module" m ++ optional "prelude" p }
  | .invalid at' => { type := "lean.header-invalid", fields := [field "at" at'] }
  | .unsupported at' => { type := "lean.header-unsupported", fields := [field "at" at'] }

/-- `lean.import` has six shapes and not eight: Lean refuses `all` on a `public import`. -/
def types : List Mitos.ObsType :=
  let key : Mitos.KeyRule := { kind := "lean-module", parts := [.field "name"] }
  [{ name := "lean.import", scope := .build, site := "import"
     shapes := [
       { fields := ["import", "name"], key := some key },
       { fields := ["public", "import", "name"], key := some key },
       { fields := ["meta", "import", "name"], key := some key },
       { fields := ["public", "meta", "import", "name"], key := some key },
       { fields := ["import", "all", "name"], key := some key },
       { fields := ["meta", "import", "all", "name"], key := some key }] },
   { name := "lean.header", scope := .build, site := "end"
     shapes := [{ fields := ["end"] }, { fields := ["end", "module"] }, { fields := ["end", "prelude"] },
       { fields := ["end", "module", "prelude"] }] },
   { name := "lean.header-invalid", scope := .build, site := "at", gap := true
     shapes := [{ fields := ["at"] }] },
   { name := "lean.header-unsupported", scope := .build, site := "at", gap := true
     shapes := [{ fields := ["at"] }] }]

def model : Mitos.Model where
  types := types
  Holds s o := ∃ e ∈ entries s.toList, o = e.observation

/-! ## Every place is a place in the file -/

theorem skip_place {cr : Bool} {b : Blank} {s r : List Char}
    (h : skip cr b s = .ok r ∨ skip cr b s = .error r) : r <:+ s := by
  unfold skip at h
  split at h
  all_goals try split at h
  all_goals
    first
    | exact (skip_place h).trans ⟨[_], rfl⟩
    | exact (skip_place h).trans ⟨[_, _], rfl⟩
    | exact (skip_place h).trans ⟨[_, _, _], rfl⟩
    | (split at h <;>
        (simp only [Except.ok.injEq, Except.error.injEq, reduceCtorEq, or_false, false_or] at h
         subst h
         exact List.suffix_rfl))
    | (simp only [Except.ok.injEq, Except.error.injEq, reduceCtorEq, or_false, false_or] at h
       subst h
       first
       | exact List.suffix_rfl
       | exact ⟨_, List.append_nil _⟩)
termination_by s.length

theorem scan_place {m : Within} {s : List Char} :
    (∀ w, scan m s = .ok w → w.place = s ∧ (m = .start → s ≠ [] → w.text ≠ [])) ∧
      ∀ e, scan m s = .error e → e <:+ s ∨ m = .escaped e := by
  have push {m : Within} {c : Char} {rest : List Char}
      (ih : (∀ w, scan m rest = .ok w → w.place = rest ∧ (m = .start → rest ≠ [] → w.text ≠ [])) ∧
        ∀ e, scan m rest = .error e → e <:+ rest ∨ m = .escaped e) :
      (∀ w, (scan m rest).map (Cut.push c) = .ok w → w.place = c :: rest ∧ w.text ≠ []) ∧
        ∀ e, (scan m rest).map (Cut.push c) = .error e → e <:+ c :: rest ∨ m = .escaped e := by
    cases hs : scan m rest with
    | ok v =>
      refine ⟨fun w h => ?_, nofun⟩
      cases h
      exact ⟨congrArg (c :: ·) (ih.1 v hs).1, List.cons_ne_nil _ _⟩
    | error e' =>
      refine ⟨nofun, fun e h => ?_⟩
      cases h
      exact (ih.2 _ hs).imp_left (·.trans (List.suffix_cons _ _))
  induction s generalizing m with
  | nil =>
    cases m with
    | escaped from' =>
      refine ⟨nofun, fun e h => ?_⟩
      cases h
      exact .inr rfl
    | start | bare | closed =>
      refine ⟨fun w h => ?_, nofun⟩
      cases h
      exact ⟨rfl, fun _ h => absurd rfl h⟩
  | cons c rest ih =>
    have stop {m : Within} (hm : m ≠ .start) :
        (∀ w, (.ok ⟨[], c :: rest⟩ : Read Cut) = .ok w →
          w.place = c :: rest ∧ (m = .start → c :: rest ≠ [] → w.text ≠ [])) ∧
          ∀ e, (.ok ⟨[], c :: rest⟩ : Read Cut) = .error e → e <:+ c :: rest ∨ m = .escaped e :=
      ⟨fun w h => by cases h; exact ⟨rfl, fun h => absurd h hm⟩, nofun⟩
    cases m with
    | start =>
      unfold scan
      refine ⟨fun w h => ⟨((push ih).1 w h).1, fun _ _ => ((push ih).1 w h).2⟩, fun e h => .inl ?_⟩
      rcases (push ih).2 e h with h | h
      · exact h
      · split at h <;> cases h
        exact List.suffix_cons _ _
    | escaped from' =>
      unfold scan
      refine ⟨fun w h => ⟨((push ih).1 w h).1, nofun⟩, fun e h => ?_⟩
      rcases (push ih).2 e h with h | h
      · exact .inl h
      · split at h <;> cases h
        exact .inr rfl
    | bare | closed =>
      unfold scan
      repeat' split
      all_goals
        first
        | exact stop nofun
        | (refine ⟨fun w h => ⟨((push ih).1 w h).1, nofun⟩, fun e h => .inl ?_⟩
           rcases (push ih).2 e h with h | h
           · exact h
           · cases h)

/-- A word is read at the place `s`, and what follows it is left at `rest`. -/
structure Cut.At (w : Cut) (s rest : List Char) : Prop where
  place : w.place = s
  text : w.text ≠ []
  rest : rest <:+ w.after

theorem Cut.At.shorter {w : Cut} {s rest : List Char} (h : w.At s rest) : rest.length < s.length := by
  have := h.rest.length_le
  have := List.length_pos_iff.2 h.text
  rw [← h.place, Cut.place, List.length_append]
  omega

theorem Cut.At.suffix {w : Cut} {s rest : List Char} (h : w.At s rest) : rest <:+ s :=
  h.rest.trans ⟨w.text, h.place⟩

theorem word_place {s : List Char} :
    (∀ w, word s = .ok (some w) → w.place = s ∧ w.text ≠ []) ∧
      ∀ e, word s = .error e → e <:+ s := by
  unfold word
  split
  case isFalse => exact ⟨nofun, nofun⟩
  case isTrue hs =>
    have hne : s ≠ [] := by rintro rfl; simp at hs
    have := scan_place (m := .start) (s := s)
    cases h : scan .start s with
    | ok v =>
      refine ⟨fun w e => ?_, nofun⟩
      cases e
      exact ⟨(this.1 _ h).1, (this.1 _ h).2 rfl hne⟩
    | error e =>
      refine ⟨nofun, fun _ e' => ?_⟩
      cases e'
      exact (this.2 _ h).resolve_right (by simp)

theorem spaced_place {s : List Char} :
    (∀ w rest, spaced s = .ok (some (w, rest)) → w.At s rest) ∧
      ∀ e, spaced s = .error e → e <:+ s := by
  unfold spaced
  cases h : word s with
  | error e => exact ⟨nofun, fun _ h' => by cases h'; exact word_place.2 _ h⟩
  | ok w =>
    cases w with
    | none => exact ⟨nofun, nofun⟩
    | some w =>
      obtain ⟨hp, ht⟩ := word_place.1 w h
      cases hb : blanks w.after with
      | error e =>
        refine ⟨fun _ _ h => by simp [bind, Except.bind, hb] at h, fun e' h' => ?_⟩
        simp only [bind, Except.bind, hb, Except.error.injEq] at h'
        subst h'
        exact (skip_place (.inr hb)).trans ⟨w.text, hp⟩
      | ok r =>
        refine ⟨fun w' rest h' => ?_, fun e' h' => by simp [bind, Except.bind, hb, pure, Except.pure] at h'⟩
        simp only [bind, Except.bind, hb, pure, Except.pure, Except.ok.injEq, Option.some.injEq,
          Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact ⟨hp, ht, skip_place (.inl hb)⟩

theorem keyword_place {k : String} {s : List Char} :
    (∀ w rest, keyword k s = .ok (some w, rest) → w.At s rest) ∧
      (∀ rest, keyword k s = .ok (none, rest) → rest = s) ∧
      ∀ e, keyword k s = .error e → e <:+ s := by
  unfold keyword
  cases h : spaced s with
  | error e =>
    exact ⟨nofun, nofun, fun _ h' => by cases h'; exact spaced_place.2 _ h⟩
  | ok r =>
    rcases r with _ | ⟨w, rest⟩
    · exact ⟨nofun, fun _ h => by cases h; rfl, nofun⟩
    · simp only [bind, Except.bind, pure, Except.pure]
      split
      · refine ⟨fun _ _ h' => ?_, nofun, nofun⟩
        cases h'
        exact spaced_place.1 _ _ h
      · exact ⟨nofun, fun _ h => by cases h; rfl, nofun⟩

/-- What is left after a keyword that need not be there. -/
theorem keyword_rest {k : String} {s rest : List Char} {w : Option Cut}
    (h : keyword k s = .ok (w, rest)) : rest <:+ s ∧ ∀ c ∈ w, c.place <:+ s := by
  cases w with
  | none => exact ⟨by rw [keyword_place.2.1 _ h]; exact List.suffix_rfl, by simp⟩
  | some w =>
    have := keyword_place.1 _ _ h
    exact ⟨this.suffix, fun c hc => by cases hc; rw [this.place]; exact List.suffix_rfl⟩

theorem name_place {s : List Char} :
    (∀ w rest, name s = .ok (w, rest) → w.At s rest) ∧ ∀ e, name s = .error e → e <:+ s := by
  unfold name
  cases h : spaced s with
  | error e => exact ⟨nofun, fun _ h' => by cases h'; exact spaced_place.2 _ h⟩
  | ok r =>
    rcases r with _ | ⟨w, rest⟩
    · exact ⟨nofun, fun _ h => by cases h; exact List.suffix_rfl⟩
    · have hw := spaced_place.1 _ _ h
      have after : w.after <:+ s := ⟨w.text, hw.place⟩
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      split
      · exact ⟨nofun, fun _ h => by cases h; exact List.suffix_rfl⟩
      split
      · rename_i next hn
        have hnext : next <:+ s := (hn ▸ List.suffix_cons _ _ : next <:+ w.after).trans after
        split
        · exact ⟨fun _ _ h => by cases h; exact hw, nofun⟩
        · split
          · rename_i hb
            exact ⟨nofun, fun _ h => by cases h; exact (skip_place (.inr hb)).trans hnext⟩
          · rename_i hb
            exact ⟨nofun, fun _ h => by cases h; exact (skip_place (.inl hb)).trans hnext⟩
      · split
        · rename_i hs
          exact ⟨nofun, fun _ h => by cases h; exact (spaced_place.2 _ hs).trans after⟩
        · exact ⟨fun _ _ h => by cases h; exact hw, nofun⟩

/-- The words of an import. -/
def Import.cuts (i : Import) : List Cut :=
  i.public?.toList ++ i.meta?.toList ++ i.site :: i.all?.toList ++ [i.name]

theorem intro_place {s rest : List Char} {p m : Option Cut} {i : Cut}
    (h : intro s = some (p, m, i, rest)) :
    (∀ c ∈ p, c.place <:+ s) ∧ (∀ c ∈ m, c.place <:+ s) ∧ i.At i.place rest ∧ i.place <:+ s := by
  unfold intro at h
  cases hp : keyword "public" s with
  | error => simp [hp, bind, Except.bind] at h
  | ok r =>
    obtain ⟨p', s₁⟩ := r
    cases hm : keyword "meta" s₁ with
    | error => simp [hp, hm, bind, Except.bind] at h
    | ok r =>
      obtain ⟨m', s₂⟩ := r
      cases hi : keyword "import" s₂ with
      | error => simp [hp, hm, hi, bind, Except.bind] at h
      | ok r =>
        obtain ⟨_ | i', s₃⟩ := r <;>
          simp only [hp, hm, hi, bind, Except.bind, pure, Except.pure, reduceCtorEq,
            Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨h₁, hp⟩ := keyword_rest hp
        obtain ⟨h₂, hm⟩ := keyword_rest hm
        have hi := keyword_place.1 _ _ hi
        refine ⟨hp, fun c hc => (hm c hc).trans h₁, ⟨rfl, hi.text, hi.rest⟩, ?_⟩
        rw [hi.place]
        exact h₂.trans h₁

/-- `a` stands before `b` in the file. -/
def Import.Before (a b : Import) : Prop := b.site.place.length < a.site.place.length

theorem imports_place {n : Nat} : ∀ {s : List Char},
    (∀ is rest, imports n s = .ok (is, rest) → rest <:+ s ∧ (∀ i ∈ is, ∀ c ∈ i.cuts, c.place <:+ s) ∧
      is.Pairwise Import.Before ∧ ∀ i ∈ is, rest.length < i.site.place.length) ∧
      ∀ e, imports n s = .error e → e <:+ s := by
  induction n with
  | zero =>
    exact fun {s} => ⟨fun _ _ h => by cases h; exact ⟨List.suffix_rfl, by simp, .nil, by simp⟩,
      nofun⟩
  | succ n ih =>
    intro s
    unfold imports
    split
    · exact ⟨fun _ _ h => by cases h; exact ⟨List.suffix_rfl, by simp, .nil, by simp⟩, nofun⟩
    rename_i p m i s₁ hi
    obtain ⟨hp, hm, hsite, hi⟩ := intro_place hi
    have h₁ : s₁ <:+ s := hsite.suffix.trans hi
    cases ha : keyword "all" s₁ with
    | error => exact ⟨nofun, fun _ h => by cases h; exact (keyword_place.2.2 _ ha).trans h₁⟩
    | ok r =>
      obtain ⟨a, s₂⟩ := r
      obtain ⟨h₂, ha⟩ := keyword_rest ha
      cases hx : name s₂ with
      | error => exact ⟨fun _ _ h => by simp [bind, Except.bind, hx] at h, fun _ h => by
            simp only [bind, Except.bind, hx, Except.error.injEq] at h
            subst h
            exact (name_place.2 _ hx).trans (h₂.trans h₁)⟩
      | ok r =>
        obtain ⟨x, s₃⟩ := r
        have hx := (name_place.1 _ _ hx)
        have h₃ : s₃ <:+ s₂ := hx.suffix
        cases his : imports n s₃ with
        | error => exact ⟨fun _ _ h => by simp [bind, Except.bind, *] at h, fun _ h => by
            simp only [bind, Except.bind, *, Except.error.injEq] at h
            subst h
            exact (ih.2 _ his).trans (h₃.trans (h₂.trans h₁))⟩
        | ok r =>
          obtain ⟨is, s₄⟩ := r
          refine ⟨fun _ _ h => ?_, fun _ h => by simp [bind, Except.bind, pure, Except.pure, *] at h⟩
          simp only [bind, Except.bind, pure, Except.pure, *, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨h₄, hc, hs, hr⟩ := ih.1 _ _ his
          have h₃' := h₃.trans (h₂.trans h₁)
          have next {l : List Char} (h : l <:+ s₃) : l.length < i.place.length :=
            Nat.lt_of_le_of_lt (h.trans (h₃.trans h₂)).length_le hsite.shorter
          refine ⟨h₄.trans h₃', ?_, List.pairwise_cons.2
            ⟨fun j hj => next (hc j hj j.site (by simp [Import.cuts])), hs⟩, fun j hj => ?_⟩
          · intro j hj c hcj
            rcases List.mem_cons.1 hj with rfl | hj
            · simp only [Import.cuts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                Option.mem_toList] at hcj
              rcases hcj with ((hcj | hcj) | (rfl | hcj)) | rfl
              · exact hp c hcj
              · exact hm c hcj
              · exact hi
              · exact (ha c hcj).trans h₁
              · rw [hx.place]; exact h₂.trans h₁
            · exact (hc j hj c hcj).trans h₃'
          · rcases List.mem_cons.1 hj with rfl | hj
            · exact next h₄
            · exact hr j hj

/-- `words` allows for as many imports as a file can hold. -/
theorem imports_enough {s : List Char} {n m : Nat} (hn : s.length ≤ n) (hm : s.length ≤ m) :
    imports n s = imports m s := by
  induction n generalizing s m with
  | zero =>
    cases List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hn)
    cases m <;> rfl
  | succ n ih =>
    cases m with
    | zero =>
      cases List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hm)
      rfl
    | succ m =>
      unfold imports
      split
      · rfl
      rename_i p m' i s₁ hi
      obtain ⟨-, -, hsite, hi⟩ := intro_place hi
      cases ha : keyword "all" s₁ with
      | error => rfl
      | ok r =>
        obtain ⟨a, s₂⟩ := r
        cases hx : name s₂ with
        | error => simp [bind, Except.bind, hx]
        | ok r =>
          obtain ⟨x, s₃⟩ := r
          have h₁ := hsite.shorter
          have h₂ := (keyword_rest ha).1.length_le
          have h₃ := (name_place.1 _ _ hx).shorter
          have h₀ := hi.length_le
          simp only [bind, Except.bind, hx]
          rw [ih (s := s₃) (m := m) (by omega) (by omega)]

theorem words_place {s : List Char} :
    (∀ h, words s = .ok h → h.rest <:+ s ∧ h.next <:+ s ∧ (∀ c ∈ h.module?, c.place <:+ s) ∧
      (∀ c ∈ h.prelude?, c.place <:+ s) ∧ (∀ i ∈ h.imports, ∀ c ∈ i.cuts, c.place <:+ s) ∧
      h.imports.Pairwise Import.Before ∧ ∀ i ∈ h.imports, h.rest.length < i.site.place.length) ∧
      ∀ e, words s = .error e → e <:+ s := by
  unfold words
  cases h₀ : blanks s with
  | error => exact ⟨nofun, fun _ h => by cases h; exact skip_place (.inr h₀)⟩
  | ok s₀ =>
    have p₀ : s₀ <:+ s := skip_place (.inl h₀)
    cases h₁ : keyword "module" s₀ with
    | error => exact ⟨fun _ h => by simp [bind, Except.bind, h₁] at h, fun _ h => by
        simp only [bind, Except.bind, h₁, Except.error.injEq] at h
        subst h
        exact (keyword_place.2.2 _ h₁).trans p₀⟩
    | ok r =>
      obtain ⟨m, s₁⟩ := r
      obtain ⟨p₁, hm⟩ := keyword_rest h₁
      have p₁ := p₁.trans p₀
      cases h₂ : keyword "prelude" s₁ with
      | error => exact ⟨fun _ h => by simp [bind, Except.bind, h₁, h₂] at h, fun _ h => by
          simp only [bind, Except.bind, h₁, h₂, Except.error.injEq] at h
          subst h
          exact (keyword_place.2.2 _ h₂).trans p₁⟩
      | ok r =>
        obtain ⟨p, s₂⟩ := r
        obtain ⟨p₂, hp⟩ := keyword_rest h₂
        have p₂ := p₂.trans p₁
        cases h₃ : imports s₂.length s₂ with
        | error => exact ⟨fun _ h => by simp [bind, Except.bind, h₁, h₂, h₃] at h, fun _ h => by
            simp only [bind, Except.bind, h₁, h₂, h₃, Except.error.injEq] at h
            subst h
            exact (imports_place.2 _ h₃).trans p₂⟩
        | ok r =>
          obtain ⟨is, rest⟩ := r
          refine ⟨fun _ h => ?_, fun _ h => by
            simp [bind, Except.bind, pure, Except.pure, h₁, h₂, h₃] at h⟩
          simp only [bind, Except.bind, pure, Except.pure, h₁, h₂, h₃, Except.ok.injEq] at h
          subst h
          obtain ⟨h₄, hc, hs, hr⟩ := imports_place.1 _ _ h₃
          exact ⟨h₄.trans p₂, p₁, fun c h => (hm c h).trans p₀, fun c h => (hp c h).trans p₁,
            fun i hi c h => (hc i hi c h).trans p₂, hs, hr⟩

theorem pointer_place (s : List Char) : (pointer s).place = s := by
  unfold pointer
  split
  · rename_i h
    exact (word_place.1 _ h).1
  · exact List.take_append_drop 1 s

/-! ## What the entries state -/

/-- A stretch of the file: its text stands there at its offset. -/
def Reads (s : List Char) (p : Stretch) : Prop :=
  ∃ pre post, s = pre ++ p.2 ++ post ∧ String.utf8Len pre = p.1

theorem Cut.stretch_reads {s : List Char} {c : Cut} (h : c.place <:+ s) : Reads s (c.stretch s) := by
  obtain ⟨pre, rfl⟩ := h
  exact ⟨pre, c.after, by simp [Cut.stretch, Cut.place], by simp [Cut.stretch, String.utf8Len_append]⟩

/-- A later place has a later offset. -/
theorem Cut.stretch_lt {s : List Char} {a b : Cut} (ha : a.place <:+ s) (hb : b.place <:+ s)
    (h : b.place.length < a.place.length) : (a.stretch s).1 < (b.stretch s).1 := by
  obtain ⟨mid, hm⟩ := List.suffix_of_suffix_length_le hb ha (Nat.le_of_lt h)
  obtain ⟨pre, rfl⟩ := ha
  have : mid ≠ [] := by rintro rfl; simp [← hm] at h
  have := GoLex.utf8Len_pos this
  simp only [Cut.stretch, ← hm, String.utf8Len_append]
  omega

def Entry.site : Entry → Stretch
  | .import _ _ i _ _ => i
  | .header e _ _ => e
  | .invalid at' | .unsupported at' => at'

def Entry.stretches : Entry → List Stretch
  | .import p m i a x => p.toList ++ m.toList ++ i :: a.toList ++ [x]
  | .header e m p => e :: m.toList ++ p.toList
  | .invalid at' | .unsupported at' => [at']

/-- Lean refuses `all` on a `public import`. -/
def Entry.Allowed : Entry → Prop
  | .import p _ _ a _ => p = none ∨ a = none
  | _ => True

theorem misused_none {h : Header} (hm : misused h = none) {i : Import} (hi : i ∈ h.imports) :
    i.public? = none ∨ i.all? = none := by
  have := List.findSome?_eq_none_iff.1 hm i hi
  split at this
  · exact .inl (by cases hp : i.public? <;> simp_all)
  · split at this
    · exact .inr this
    · exact .inl (by cases hp : i.public? <;> simp_all)

theorem misused_some {h : Header} {c : Cut} (hm : misused h = some c) :
    ∃ i ∈ h.imports, c ∈ i.cuts := by
  obtain ⟨i, hi, hc⟩ := List.exists_of_findSome?_eq_some hm
  refine ⟨i, hi, ?_⟩
  simp only [Import.cuts, List.mem_append, List.mem_cons, Option.mem_toList]
  split at hc
  · cases hp : i.public? <;> cases hq : i.meta? <;> simp_all
  · split at hc <;> simp_all

theorem differs_place {s e : List Char} {h : Header} (hs : words s = .ok h)
    (hd : differs s h = some e) : e <:+ s := by
  obtain ⟨hr, hn, -, -, hi, -, -⟩ := words_place.1 _ hs
  unfold differs at hd
  split at hd
  · cases hd; exact List.suffix_rfl
  split at hd
  · cases hd; exact hn
  split at hd
  · cases hd; exact hn
  split at hd
  · rename_i i hf
    cases hd
    exact hi i (List.mem_of_find?_eq_some hf) i.name (by simp [Import.cuts])
  · split at hd <;> cases hd
    exact hr

theorem entries_spec {s : List Char} :
    (∀ e ∈ entries s, e.Allowed ∧ ∀ p ∈ e.stretches, Reads s p) ∧
      (entries s).Pairwise fun a b => a.site.1 < b.site.1 := by
  have alone {c : Cut} (h : c.place <:+ s) : Reads s (c.stretch s) := Cut.stretch_reads h
  unfold entries read
  split <;> rename_i hv
  · split at hv
    · cases hv
    rename_i h hw
    split at hv
    · cases hv
    rename_i hm
    split at hv <;> cases hv
    obtain ⟨hr, -, h₁, h₂, hi, hs, hl⟩ := words_place.1 _ hw
    have opt {o : Option Cut} (h : ∀ c ∈ o, c.place <:+ s) :
        ∀ p ∈ (o.map (·.stretch s)).toList, Reads s p := by
      intro p hp
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hp)
      exact alone (h c hc)
    refine ⟨fun e he => ?_, List.pairwise_append.2 ⟨?_, List.pairwise_singleton _ _, ?_⟩⟩
    · rcases List.mem_append.1 he with he | he
      · obtain ⟨i, hm', rfl⟩ := List.mem_map.1 he
        refine ⟨(misused_none hm hm').imp (by simp [·]) (by simp [·]), fun p hp => ?_⟩
        have hi := hi i hm'
        simp only [Import.cuts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          Option.mem_toList] at hi
        simp only [Import.entry, Entry.stretches, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hp
        rcases hp with ((hp | hp) | (rfl | hp)) | rfl
        · exact opt (fun c hc => hi c (by simp_all)) p hp
        · exact opt (fun c hc => hi c (by simp_all)) p hp
        · exact alone (hi _ (by simp))
        · exact opt (fun c hc => hi c (by simp_all)) p hp
        · exact alone (hi _ (by simp))
      · cases List.mem_singleton.1 he
        refine ⟨trivial, fun p hp => ?_⟩
        simp only [Entry.stretches, List.mem_append, List.mem_cons] at hp
        rcases hp with (rfl | hp) | hp
        · exact alone hr
        · exact opt h₁ p hp
        · exact opt h₂ p hp
    · refine List.pairwise_map.2 (hs.imp_of_mem fun ha hb hab => ?_)
      exact Cut.stretch_lt (hi _ ha _ (by simp [Import.cuts])) (hi _ hb _ (by simp [Import.cuts])) hab
    · intro a ha b hb
      obtain ⟨i, hm', rfl⟩ := List.mem_map.1 ha
      cases List.mem_singleton.1 hb
      exact Cut.stretch_lt (b := ⟨[], _⟩) (hi i hm' i.site (by simp [Import.cuts])) hr (hl i hm')
  · refine ⟨fun e he => ?_, List.pairwise_singleton _ _⟩
    cases List.mem_singleton.1 he
    refine ⟨trivial, fun p hp => ?_⟩
    cases List.mem_singleton.1 hp
    split at hv
    · rename_i hw
      cases hv
      exact alone (by rw [pointer_place]; exact words_place.2 _ hw)
    rename_i h hw
    split at hv
    · rename_i hm
      cases hv
      obtain ⟨i, hi, hc⟩ := misused_some hm
      exact alone ((words_place.1 _ hw).2.2.2.2.1 i hi _ hc)
    · split at hv <;> cases hv
  · refine ⟨fun e he => ?_, List.pairwise_singleton _ _⟩
    cases List.mem_singleton.1 he
    refine ⟨trivial, fun p hp => ?_⟩
    cases List.mem_singleton.1 hp
    split at hv
    · cases hv
    rename_i h hw
    split at hv
    · cases hv
    split at hv <;> cases hv
    rename_i hd
    exact alone (by rw [pointer_place]; exact differs_place hw hd)

theorem conforms {e : Entry} (h : e.Allowed) : Mitos.Conforms types e.observation := by
  rcases e with ⟨_ | _, _ | _, _, _ | _, _⟩ | ⟨_, _ | _, _ | _⟩ | _ | _ <;>
    first
    | rfl
    | exact absurd h (by simp [Entry.Allowed])

theorem site_observation {e : Entry} (h : e.Allowed) :
    Mitos.site? types e.observation = some ⟨e.site.1, String.utf8Len e.site.2⟩ := by
  rcases e with ⟨_ | _, _ | _, _, _ | _, _⟩ | ⟨_, _ | _, _ | _⟩ | _ | _ <;>
    first
    | rfl
    | exact absurd h (by simp [Entry.Allowed])

/-- Every field reads in the file. -/
theorem entries_read {s : String} {e : Entry} (h : e ∈ entries s.toList) :
    Mitos.FieldsRead s e.observation := by
  have hr := (entries_spec.1 e h).2
  have opt {name : String} {o : Option Stretch} {f : Mitos.Field} (hf : f ∈ optional name o) :
      ∃ p ∈ o.toList, f = field name p := by
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hf)
    exact ⟨p, Option.mem_toList.2 hp, rfl⟩
  have : ∀ f ∈ e.observation.fields, ∃ name, ∃ p ∈ e.stretches, f = field name p := by
    intro f hf
    cases e with
    | «import» p m i a x =>
      simp only [Entry.observation, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      simp only [Entry.stretches, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rcases hf with ((hf | hf) | (rfl | hf)) | rfl
      · obtain ⟨q, hq, rfl⟩ := opt hf; exact ⟨_, q, by simp_all, rfl⟩
      · obtain ⟨q, hq, rfl⟩ := opt hf; exact ⟨_, q, by simp_all, rfl⟩
      · exact ⟨_, i, by simp, rfl⟩
      · obtain ⟨q, hq, rfl⟩ := opt hf; exact ⟨_, q, by simp_all, rfl⟩
      · exact ⟨_, x, by simp, rfl⟩
    | header e m p =>
      simp only [Entry.observation, List.mem_append, List.mem_cons] at hf
      simp only [Entry.stretches, List.mem_append, List.mem_cons]
      rcases hf with (rfl | hf) | hf
      · exact ⟨_, e, by simp, rfl⟩
      · obtain ⟨q, hq, rfl⟩ := opt hf; exact ⟨_, q, by simp_all, rfl⟩
      · obtain ⟨q, hq, rfl⟩ := opt hf; exact ⟨_, q, by simp_all, rfl⟩
    | invalid p | unsupported p => cases List.mem_singleton.1 hf; exact ⟨_, p, List.mem_singleton.2 rfl, rfl⟩
  intro f hf
  obtain ⟨name, p, hp, rfl⟩ := this f hf
  exact GoLex.field_read name (hr p hp)

/-- The start of a site belongs to one entry. -/
theorem entries_unique {s : List Char} {a b : Entry} (ha : a ∈ entries s) (hb : b ∈ entries s)
    (h : a.site.1 = b.site.1) : a = b := by
  have hp := List.pairwise_iff_getElem.1 (entries_spec (s := s)).2
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · have := hp i j hi hj hij; omega
  · rfl
  · have := hp j i hj hi hij; omega

/-- A file has one entry that is no import. -/
theorem entries_once {s : List Char} {a b : Entry} (ha : a ∈ entries s) (hb : b ∈ entries s)
    (hat : a.observation.type ≠ "lean.import") (hbt : b.observation.type ≠ "lean.import") :
    a = b := by
  unfold entries at ha hb
  cases hv : read s <;> simp only [hv] at ha hb
  · have last {e : Entry} {l : List Import} {x : Entry} (h : e ∈ l.map (·.entry s) ++ [x])
        (ht : e.observation.type ≠ "lean.import") : e = x := by
      rcases List.mem_append.1 h with h | h
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
        exact absurd rfl ht
      · exact List.mem_singleton.1 h
    rw [last ha hat, last hb hbt]
  · rw [List.mem_singleton.1 ha, List.mem_singleton.1 hb]
  · rw [List.mem_singleton.1 ha, List.mem_singleton.1 hb]

/-- So every file has exactly one, by `entries_once`. -/
theorem entries_one (s : List Char) : ∃ e ∈ entries s, e.observation.type ≠ "lean.import" := by
  unfold entries
  split
  · exact ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), by simp [Entry.observation]⟩
  · exact ⟨_, List.mem_singleton.2 rfl, by simp [Entry.observation]⟩
  · exact ⟨_, List.mem_singleton.2 rfl, by simp [Entry.observation]⟩

/-- **A gap is all that a file states.** So no import is read from a header that Lean refuses, or
that Lake reads otherwise. `Score.LeanImport.gapsAlone` states it for the rule table of core. -/
theorem gaps_alone {s : String} {g o : Mitos.Observation} (hg : model.Holds s g)
    (hgap : g.type = "lean.header-invalid" ∨ g.type = "lean.header-unsupported")
    (ho : model.Holds s o) : o = g := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨e', he', rfl⟩ := ho
  unfold entries at he he'
  cases hv : read s.toList <;> simp only [hv] at he he'
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
      simp [Import.entry, Entry.observation] at hgap
    · cases List.mem_singleton.1 he
      simp [Entry.observation] at hgap
  · rw [List.mem_singleton.1 he, List.mem_singleton.1 he']
  · rw [List.mem_singleton.1 he, List.mem_singleton.1 he']

/-- A golden file is exact when its observations are those of `es`, the entries of the file. -/
theorem exact_of_entries {g : Mitos.GoldenFile} (es : List Entry)
    (hf : g.observations = es.map Entry.observation) (h : entries g.file.toList = es) :
    ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  intro o
  simp only [hf, model, h, List.mem_map, eq_comm]

end Models.LeanImport
