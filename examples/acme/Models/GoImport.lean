module

public import Mitos.Core
public import Models.GoFiles
public import Models.GoLex

@[expose] public section

/-!
# The GoImport model

An import of a Go file is one `go.import`. Its fields are the package path as written, which is
its key with the identity kind `go-package`, and the alias when it has one. The model states which
string literals of a file are import paths as a relation over token positions of `GoLex.tokens`,
not as membership in a list it computes, so a plugin has to find them itself.

The import section of a Go file is `import spec` or `import ( spec; spec … )`, and a spec is a
path, optionally behind an alias (a name, `_` or `.`). Every string literal that is directly after
`import` or after `import alias`, or inside the parentheses that follow `import`, is a path. A
file that Go accepts has no other `import` token: the keyword cannot be an identifier, a comment
or a string literal is one token that hides it, and Go refuses an import after another
declaration.

The alias is the token just before the path, when that is a name other than `import`, or a `.`. Tokens
hold no line ends, so in a file that Go does not parse, such as one with a comment and a newline
between an alias and a path, the model still pairs the two.

Two literals that are paths have no observation. An escaped path (`"\x66mt"`) has a value that
differs from its text, so no span of the file reads as that value (`Token.plain?`); the model
leaves it out, and the corpus lists each such path in `triage.tsv`. The empty path names no
package.

The span of a path is the text between the quotes. `import "C"` gives the package `C`, as the oracle
does (`eval/oracle/goimport.go`); that no module holds `C` is the resolver's business.
-/

namespace Models.GoImport

open Models.GoLex

/-- A `.go` file, in the class the Go file policy gives its path. -/
def classify (path : String) : Mitos.FileClass :=
  if ".go".toList.isSuffixOf path.toList then GoFiles.policy path else .other

theorem classify_cases :
    ["main.go", "pkg/server_test.go", "internal/gen/x.go", "examples/x.go", "api/x.pb.go",
      "vendor/a/x.go", "testdata/x.go", "_x/x.go", "go.mod", "vendor/modules.txt", "main.go.orig",
      "go", "x.gox", "README"].map classify =
    [.read .source, .read .test, .read .source, .read .example, .read .generated,
      .excluded .vendored, .excluded .testdata, .excluded .ignored, .other, .other, .other,
      .other, .other, .other] := by
  decide

/-- Every `.go` path is read or its exclusion is named. -/
theorem classify_eq_other_iff {path : String} :
    classify path = .other ↔ ".go".toList.isSuffixOf path.toList = false := by
  unfold classify
  cases ".go".toList.isSuffixOf path.toList
  · simp only [Bool.false_eq_true, ite_false]
  · simp only [ite_true, GoFiles.policy_ne_other, Bool.true_eq_false]

/-- An import: its alias, when it has one, and its path. -/
structure Entry where
  alias : Option Stretch
  path : Stretch
  deriving DecidableEq

def Token.isAlias (t : Token) : Bool := t.kind == .ident || t.isPunct '.'

/-- The token at position `j` is an import path: a string literal that follows `import`, or
`import` and an alias, or that sits in the parentheses after an `import` and before their
closing parenthesis. -/
abbrev ImportPath (ts : List Token) (j : Nat) : Prop :=
  ts[j]?.any Token.isString = true ∧
  ∃ i < j, ts[i]?.any (Token.isWord "import") = true ∧
    (j = i + 1 ∨
     (j = i + 2 ∧ ts[i + 1]?.any Token.isAlias = true) ∨
     (ts[i + 1]?.any (Token.isPunct '(') = true ∧
       ∀ k < j, i + 1 < k → ts[k]?.any (Token.isPunct ')') = false))

/-- The path of a literal that the model reads. -/
def Token.path? (t : Token) : Option Stretch :=
  t.plain?.filter fun p => !p.2.isEmpty

/-- The alias that a token is, when it stands before a path. The keyword `import` is an identifier
token, and no alias. -/
def Token.alias? (t : Token) : Option Stretch :=
  if Token.isAlias t && !t.isWord "import" then some (t.start, t.text) else none

/-- The alias of a path at position `j`. -/
def aliasAt (ts : List Token) : Nat → Option Stretch
  | 0 => none
  | i + 1 => ts[i]?.bind Token.alias?

/-- What position `j` states, when it is an import path. -/
def entryAt (ts : List Token) (j : Nat) : Option Entry :=
  (ts[j]?.bind Token.path?).map (⟨aliasAt ts j, ·⟩)

/-- `e` is an import of the file `s`. -/
def Imports (s : List Char) (e : Entry) : Prop :=
  ∃ i < (tokens s).length, ImportPath (tokens s) i ∧ entryAt (tokens s) i = some e

def observation (e : Entry) : Mitos.Observation :=
  { type := "go.import"
    fields := match e.alias with
      | none => [field "package" e.path]
      | some a => [field "alias" a, field "package" e.path] }

def types : List Mitos.ObsType :=
  let key : Mitos.KeyRule := { kind := "go-package", parts := [.field "package"] }
  [{ name := "go.import", scope := .runtime, site := "package"
     shapes := [{ fields := ["package"], key := some key },
       { fields := ["alias", "package"], key := some key }] }]

def model : Mitos.Model where
  types := types
  Holds s o := ∃ e, Imports s.toList e ∧ o = observation e

theorem conforms (e : Entry) : Mitos.Conforms types (observation e) := by
  obtain ⟨_ | _, _⟩ := e <;> rfl

theorem site_observation (e : Entry) :
    Mitos.site? types (observation e) = some ⟨e.path.1, String.utf8Len e.path.2⟩ := by
  obtain ⟨_ | _, _⟩ := e <;> rfl

theorem path?_start {t : Token} {p : Stretch} (h : Token.path? t = some p) :
    p.1 = t.start + 1 :=
  plain?_start (Option.filter_eq_some_iff.1 h).1

theorem entryAt_token {ts : List Token} {j : Nat} {e : Entry} (h : entryAt ts j = some e) :
    ∃ t, ts[j]? = some t ∧ Token.path? t = some e.path ∧ aliasAt ts j = e.alias := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨t, ht, hp⟩ := Option.bind_eq_some_iff.1 hp
  exact ⟨t, ht, hp, rfl⟩

theorem aliasAt_token {ts : List Token} {j : Nat} {a : Stretch} (h : aliasAt ts j = some a) :
    ∃ t ∈ ts, a = (t.start, t.text) := by
  cases j with
  | zero => cases h
  | succ i =>
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
    refine ⟨t, List.mem_of_getElem? ht, ?_⟩
    unfold Token.alias? at h
    split at h
    · exact (Option.some.inj h).symm
    · cases h

/-- Both fields read in the file. -/
theorem imports_read {s : String} {e : Entry} (h : Imports s.toList e) :
    Mitos.FieldsRead s (observation e) := by
  obtain ⟨i, -, -, he⟩ := h
  obtain ⟨t, ht, hp, ha⟩ := entryAt_token he
  have path := field_read "package"
    (plain?_anchor (List.mem_of_getElem? ht) (Option.filter_eq_some_iff.1 hp).1)
  obtain ⟨al, p⟩ := e
  intro f hf
  cases al with
  | none =>
    cases List.mem_singleton.1 hf
    exact path
  | some a =>
    simp only [observation, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · obtain ⟨u, hu, rfl⟩ := aliasAt_token ha
      obtain ⟨pre, post, hs, ho⟩ := mem_tokens_anchor hu
      exact field_read "alias" ⟨pre, post, hs, ho.symm⟩
    · exact path

/-- The start of a path belongs to one import. -/
theorem imports_unique {s : List Char} {a b : Entry} (ha : Imports s a) (hb : Imports s b)
    (h : a.path.1 = b.path.1) : a = b := by
  obtain ⟨i, -, -, ha⟩ := ha
  obtain ⟨j, -, -, hb⟩ := hb
  obtain ⟨t, ht, hp, -⟩ := entryAt_token ha
  obtain ⟨u, hu, hq, -⟩ := entryAt_token hb
  have hstart : t.start = u.start := by
    have h1 := path?_start hp
    have h2 := path?_start hq
    omega
  cases tokens_index ht hu hstart
  exact Option.some.inj (ha.symm.trans hb)

/-- A golden file is exact when its observations are those of `es`, and `es` is the list of the
imports at the file's token positions: every position that is an import path has its import in
`es`, and every import in `es` is that of such a position. Both halves are bounded searches over
the positions, so `decide +kernel` closes them, comparing fields as offsets and characters and
never `String`s. -/
theorem exact_of_entries {g : Mitos.GoldenFile} (es : List Entry)
    (hf : g.observations = es.map observation)
    (both : (∀ i < (tokens g.file.toList).length, ImportPath (tokens g.file.toList) i →
        (entryAt (tokens g.file.toList) i).all (fun e => decide (e ∈ es)) = true) ∧
      ∀ e ∈ es, ∃ i < (tokens g.file.toList).length,
        ImportPath (tokens g.file.toList) i ∧ entryAt (tokens g.file.toList) i = some e) :
    ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  intro o
  rw [hf, List.mem_map]
  constructor
  · rintro ⟨e, ⟨i, hi, hp, hs⟩, rfl⟩
    have := both.1 i hi hp
    rw [hs] at this
    exact ⟨e, by simpa using this, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, both.2 e he, rfl⟩

end Models.GoImport
