module

public import Mitos.Core
public import Models.GoFiles
public import Models.GoLex

@[expose] public section

/-!
# The GoImport model

An import path of a Go file is a requirement on the module that holds the package, with the
identity kind `go-module` and the path as written as its key. The model states which string
literals of a file are import paths as a relation over token positions of `GoLex.tokens`, not as
membership in a list it computes, so a plugin has to find them itself.

The import section of a Go file is `import spec` or `import ( spec; spec … )`, and a spec is a
path, optionally behind an alias (a name, `_` or `.`). Every string literal that is directly after
`import` or after `import alias`, or inside the parentheses that follow `import`, is a path. A
file that Go accepts has no other `import` token: the keyword cannot be an identifier, a comment
or a string literal is one token that hides it, and Go refuses an import after another
declaration.

Two literals that are paths have no fact. An escaped path (`"\x66mt"`) has a value that differs
from its text, so no span of the file reads as its key (`Token.plain?`); the model leaves it out,
and the corpus lists each such path in `triage.tsv`. The empty path has no module.

A fact's span is the text between the quotes. `import "C"` gives the fact for `C`, as the oracle
does (`eval/oracle/goimport.go`); that no module is called `C` is the resolver's business.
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

/-- The text of the path and the byte offset where it starts. -/
abbrev Entry : Type := Nat × List Char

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

/-- The path of a literal, when it has a fact. -/
def Token.path? (t : Token) : Option Entry :=
  match t.plain? with
  | some (o, p) => if p = [] then none else some (o, p)
  | none => none

/-- `e` is the path of an import of the file `s`. -/
def Imports (s : List Char) (e : Entry) : Prop :=
  ∃ i < (tokens s).length, ImportPath (tokens s) i ∧ (tokens s)[i]?.bind Token.path? = some e

def fact (e : Entry) : Mitos.Fact :=
  { kind := .requires
    ident := { kind := "go-module", key := String.ofList e.2 }
    span := { start := e.1, len := String.utf8Len e.2 }
    scope := .runtime }

def model : Mitos.Model where
  emits := [⟨.requires, "go-module", .runtime⟩]
  Holds s f := ∃ e, Imports s.toList e ∧ f = fact e

theorem imports_anchored {s : List Char} {e : Entry} (h : Imports s e) :
    Mitos.Span.text ⟨e.1, String.utf8Len e.2⟩ s = some e.2 := by
  obtain ⟨i, hi, -, he⟩ := h
  obtain ⟨t, ht, hp⟩ := Option.bind_eq_some_iff.1 he
  have hm : t ∈ tokens s := List.mem_of_getElem? ht
  obtain ⟨o, p, hop⟩ : ∃ o p, t.plain? = some (o, p) := by
    unfold Token.path? at hp
    split at hp
    · rename_i o p hq
      exact ⟨o, p, hq⟩
    · simp at hp
  have hpath : e = (o, p) := by
    unfold Token.path? at hp
    rw [hop] at hp
    simp only at hp
    split at hp
    · simp at hp
    · exact (Option.some.inj hp).symm
  subst hpath
  obtain ⟨pre, post, hs, ho⟩ := plain?_anchor hm hop
  exact Mitos.Span.text_eq_some.2 ⟨pre, post, hs, ho, rfl⟩

theorem holds_anchored {s : String} {f : Mitos.Fact} (h : model.Holds s f) :
    f.span.text s.toList = some f.ident.key.toList := by
  obtain ⟨e, he, rfl⟩ := h
  simpa [fact] using imports_anchored he

/-- A golden file is exact and anchored when its facts are those of `es`, and `es` is the list
of the paths at the file's token positions: every position that is an import path has its path in
`es`, and every path in `es` is the path of such a position. Both halves are bounded searches
over the positions, so `decide +kernel` closes them, comparing paths as offsets and characters
and never `String`s. -/
theorem golden_of_entries {g : Mitos.GoldenFile} (es : List Entry)
    (hf : g.facts = es.map fact)
    (h1 : ∀ i < (tokens g.file.toList).length, ImportPath (tokens g.file.toList) i →
      ((tokens g.file.toList)[i]?.bind Token.path?).all (fun e => decide (e ∈ es)) = true)
    (h2 : ∀ e ∈ es, ∃ i < (tokens g.file.toList).length,
      ImportPath (tokens g.file.toList) i ∧
        (tokens g.file.toList)[i]?.bind Token.path? = some e) :
    (∀ f, model.Holds g.file f ↔ f ∈ g.facts) ∧
    (∀ f ∈ g.facts, f.span.text g.file.toList = some f.ident.key.toList) := by
  have iff : ∀ f, model.Holds g.file f ↔ f ∈ g.facts := by
    intro f
    rw [hf, List.mem_map]
    constructor
    · rintro ⟨e, ⟨i, hi, hp, hs⟩, rfl⟩
      have := h1 i hi hp
      rw [hs] at this
      exact ⟨e, by simpa using this, rfl⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨i, hi, hp, hs⟩ := h2 e he
      exact ⟨e, ⟨i, hi, hp, hs⟩, rfl⟩
  exact ⟨iff, fun f hf => holds_anchored ((iff f).2 hf)⟩

end Models.GoImport
