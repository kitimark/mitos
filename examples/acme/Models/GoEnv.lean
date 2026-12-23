module

public import Mitos.Core
public import Models.GoFiles
public import Models.GoLex

@[expose] public section

/-!
# The GoEnv model

A call of `os.Getenv` or `os.LookupEnv` with one string literal reads an environment variable, so
the file states one `go.env-read`: its field `key` is the literal's value, and its key with the
identity kind `env`. The model states which string literals of a file are such keys as a relation
over token positions of `GoLex.tokens`, not as membership in a list it computes, so a plugin has
to find them itself.

A call is `name . reader ( literal )` where `reader` is `Getenv` or `LookupEnv`, `name` is a name
that the file gives to the package `os`, the literal is the only argument (a comma may follow it),
and no `.` comes before `name`. A file gives the name `os` to the package with
`import "os"`, the name `n` with `import n "os"`, and with `import . "os"` it gives no name:
`reader ( literal )` is then a call too, unless a `.` comes before `reader`. The blank import
`_ "os"` gives no name. An import is a string literal in the import section, as `GoImport` reads
it: after `import`, or after `import` and an alias, or inside the parentheses after `import`.

The span of a key is the text between the quotes. The model and the oracle (`eval/oracle/goenv.go`)
differ in three ways, and `triage.tsv` lists each one that the corpus shows (#997):
- a literal with an escape (`"A\x42"`) has a value that differs from its text, so no span reads as
  the key (`Token.plain?`). A raw string with a carriage return is not read for the same reason,
  and the empty key has none; golden files pin both, because the corpus has no such case (the
  oracle refuses a file with an empty key).
- a parenthesised argument or callee (`os.Getenv(("A"))`, `(os.Getenv)("A")`) is no call here.
  The oracle reads through the parentheses.
- a call where the file declares the name itself (`os := …`, a parameter called `os`) is a call
  on something else. The oracle drops it. The model does not read declarations, so it keeps it.
An argument that is not one literal (`"A" + "B"`, a variable, two arguments) is no read in both.
-/

namespace Models.GoEnv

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

def readers : List (List Char) := ["Getenv".toList, "LookupEnv".toList]

def Token.isReader (t : Token) : Bool := t.kind == .ident && decide (t.text ∈ readers)

def Token.isAlias (t : Token) : Bool := (t.kind == .ident && !t.isWord "import") || t.isPunct '.'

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

/-- The file gives the package `os` the name `n`: `os` when it imports it with no alias, the
alias when it has one, and `.` for a dot import. The blank alias `_` is a name here, and
`EnvCall` leaves it out. -/
def OsName (ts : List Token) (n : Option (List Char)) : Prop :=
  ∃ j < ts.length, ImportPath ts j ∧
    (ts[j]?.bind Token.plain?).any (fun p => decide (p.2 = "os".toList)) = true ∧
    ((n = some "os".toList ∧ ts[j - 1]?.any Token.isAlias = false) ∨
     (ts[j - 1]?.any Token.isAlias = true ∧ ts[j - 1]?.map Token.text = n))

instance (ts : List Token) (n : Option (List Char)) : Decidable (OsName ts n) := by
  unfold OsName
  infer_instance

/-- The reader name sits at position `m`, and the literal after it, at `m + 2`, is its only
argument, with a trailing comma allowed. -/
abbrev EnvCall (ts : List Token) (m : Nat) : Prop :=
  ts[m]?.any Token.isReader = true ∧
  ts[m + 1]?.any (Token.isPunct '(') = true ∧
  ts[m + 2]?.any Token.isString = true ∧
  (ts[m + 3]?.any (Token.isPunct ')') = true ∨
   (ts[m + 3]?.any (Token.isPunct ',') = true ∧ ts[m + 4]?.any (Token.isPunct ')') = true)) ∧
  ((ts[m - 1]?.any (Token.isPunct '.') = false ∧ OsName ts (some ['.'])) ∨
   (2 ≤ m ∧ ts[m - 1]?.any (Token.isPunct '.') = true ∧
    (m < 3 ∨ ts[m - 3]?.any (Token.isPunct '.') = false) ∧
    ts[m - 2]?.any (fun t => t.kind == .ident && decide (t.text ≠ ['_'])) = true ∧
    OsName ts (ts[m - 2]?.map Token.text)))

/-- The key of a literal that the model reads. -/
def Token.path? (t : Token) : Option Stretch :=
  t.plain?.filter fun p => !p.2.isEmpty

/-- `key` is the key of an environment read of the file `s`. -/
def Reads (s : List Char) (key : Stretch) : Prop :=
  ∃ m < (tokens s).length, EnvCall (tokens s) m ∧ (tokens s)[m + 2]?.bind Token.path? = some key

def observation (key : Stretch) : Mitos.Observation :=
  { type := "go.env-read", fields := [field "key" key] }

def types : List Mitos.ObsType :=
  [{ name := "go.env-read", scope := .runtime, site := "key"
     shapes := [{ fields := ["key"], key := some { kind := "env", parts := [.field "key"] } }] }]

def model : Mitos.Model where
  types := types
  Holds s o := ∃ key, Reads s.toList key ∧ o = observation key

theorem conforms (key : Stretch) : Mitos.Conforms types (observation key) := rfl

theorem site_observation (key : Stretch) :
    Mitos.site? types (observation key) = some ⟨key.1, String.utf8Len key.2⟩ := rfl

/-- A key starts one byte after its opening quote or backquote. -/
theorem path?_start {t : Token} {key : Stretch} (h : Token.path? t = some key) :
    key.1 = t.start + 1 :=
  plain?_start (Option.filter_eq_some_iff.1 h).1

theorem reads_read {s : String} {key : Stretch} (h : Reads s.toList key) :
    Mitos.FieldsRead s (observation key) := by
  obtain ⟨m, -, -, h⟩ := h
  obtain ⟨t, ht, hp⟩ := Option.bind_eq_some_iff.1 h
  intro f hf
  cases List.mem_singleton.1 hf
  exact field_read "key"
    (plain?_anchor (List.mem_of_getElem? ht) (Option.filter_eq_some_iff.1 hp).1)

/-- The start of a key belongs to one read. -/
theorem reads_unique {s : List Char} {a b : Stretch} (ha : Reads s a) (hb : Reads s b)
    (h : a.1 = b.1) : a = b := by
  obtain ⟨i, -, -, ha⟩ := ha
  obtain ⟨j, -, -, hb⟩ := hb
  obtain ⟨t, ht, hp⟩ := Option.bind_eq_some_iff.1 ha
  obtain ⟨u, hu, hq⟩ := Option.bind_eq_some_iff.1 hb
  have hstart : t.start = u.start := by
    have h1 := path?_start hp
    have h2 := path?_start hq
    omega
  have := tokens_index ht hu hstart
  rw [this, hu] at ht
  cases ht
  exact Option.some.inj (hp.symm.trans hq)

/-- A golden file is exact when its observations are those of `es`, and `es` is the list of the
keys at the file's token positions: every position that is an environment read has its key in
`es`, and every key in `es` is the key of such a position. Both halves are bounded searches over
the positions, so `decide +kernel` closes them, comparing keys as offsets and characters and
never `String`s. -/
theorem exact_of_keys {g : Mitos.GoldenFile} (es : List Stretch)
    (hf : g.observations = es.map observation)
    (both : (∀ m < (tokens g.file.toList).length, EnvCall (tokens g.file.toList) m →
        ((tokens g.file.toList)[m + 2]?.bind Token.path?).all (fun e => decide (e ∈ es)) = true) ∧
      ∀ e ∈ es, ∃ m < (tokens g.file.toList).length,
        EnvCall (tokens g.file.toList) m ∧
          (tokens g.file.toList)[m + 2]?.bind Token.path? = some e) :
    ∀ o, model.Holds g.file o ↔ o ∈ g.observations := by
  intro o
  rw [hf, List.mem_map]
  constructor
  · rintro ⟨e, ⟨m, hm, hc, hs⟩, rfl⟩
    have := both.1 m hm hc
    rw [hs] at this
    exact ⟨e, by simpa using this, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, both.2 e he, rfl⟩

end Models.GoEnv
