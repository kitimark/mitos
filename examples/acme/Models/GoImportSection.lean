module

public import Mitos.Core
public import Models.GoFiles
public import Models.GoLex

@[expose] public section

/-!
# The import section of a Go file

What the models of Go imports share: the class of a `.go` path, for GoImport and GoEnv, and which
string literals of a file are import paths (`ImportPath`), for GoGrpcConn too. For their plugins:
the test that finds those literals in one pass over the tokens (`path_iff`). No model statement uses
that test.
-/

namespace Models.GoLex

/-- What a literal says (`Token.plain?`), unless that is empty. -/
def Token.path? (t : Token) : Option Stretch :=
  t.plain?.filter fun p => !p.2.isEmpty

/-- It starts one byte after its opening quote or backquote. -/
theorem path?_start {t : Token} {key : Stretch} (h : Token.path? t = some key) :
    key.1 = t.start + 1 :=
  plain?_start (Option.filter_eq_some_iff.1 h).1

/-- A token that names an import: a name other than the keyword `import`, or a `.`. -/
def Token.isAlias (t : Token) : Bool := (t.kind == .ident && !t.isWord "import") || t.isPunct '.'

end Models.GoLex

namespace Models.GoImportSection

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

/-! ## One pass over the tokens -/

/-- `import` just before `j`. -/
def direct (a : Array Token) : Nat → Bool
  | 0 => false
  | i + 1 => a[i]?.any (Token.isWord "import")

/-- `import` and an alias just before `j`. -/
def aliased (a : Array Token) : Nat → Bool
  | 0 => false
  | 1 => false
  | i + 2 => a[i]?.any (Token.isWord "import") && a[i + 1]?.any Token.isAlias

/-- `import` at `j - 1` and `(` at `j`: a group opens after `j`. -/
def opens (a : Array Token) : Nat → Bool
  | 0 => false
  | i + 1 => a[i]?.any (Token.isWord "import") && a[i + 1]?.any (Token.isPunct '(')

/-- An import group is open at `j`: an `import (` before `j` with no `)` between its `(` and `j`. -/
def Open (ts : List Token) (j : Nat) : Prop :=
  ∃ i, i + 1 < j ∧ ts[i]?.any (Token.isWord "import") = true ∧
    ts[i + 1]?.any (Token.isPunct '(') = true ∧
    ∀ k, i + 1 < k → k < j → ts[k]?.any (Token.isPunct ')') = false

theorem open_zero (ts : List Token) : ¬ Open ts 0 := by
  rintro ⟨i, h, -⟩
  omega

theorem opens_open {ts : List Token} {j : Nat} (h : opens ts.toArray j = true) :
    Open ts (j + 1) := by
  cases j with
  | zero => simp [opens] at h
  | succ i =>
    simp only [opens, List.getElem?_toArray, Bool.and_eq_true] at h
    exact ⟨i, by omega, h.1, h.2, fun k h1 h2 => by omega⟩

theorem open_succ (ts : List Token) (j : Nat) (hj : j < ts.length) (op : Bool)
    (hop : op = true ↔ Open ts j) :
    (opens ts.toArray j || (op && !(ts.toArray[j]'(by simpa using hj)).isPunct ')')) = true ↔
      Open ts (j + 1) := by
  simp only [List.getElem_toArray]
  have hget : ts[j]? = some ts[j] := List.getElem?_eq_getElem hj
  cases hc : ts[j].isPunct ')' with
  | true =>
    simp only [Bool.not_true, Bool.and_false, Bool.or_false]
    constructor
    · exact opens_open
    · rintro ⟨i, hi, himp, hpar, hno⟩
      rcases Nat.lt_or_ge (i + 1) j with h | h
      · have := hno j h (by omega)
        rw [hget] at this
        simp [hc] at this
      · have : j = i + 1 := by omega
        subst this
        simp only [opens, List.getElem?_toArray, himp, hpar, Bool.and_self]
  | false =>
    simp only [Bool.not_false, Bool.and_true, Bool.or_eq_true, hop]
    constructor
    · rintro (ho | ⟨i, hi, himp, hpar, hno⟩)
      · exact opens_open ho
      · refine ⟨i, by omega, himp, hpar, fun k h1 h2 => ?_⟩
        rcases Nat.lt_or_ge k j with h | h
        · exact hno k h1 h
        · have : k = j := by omega
          subst this
          rw [hget]
          exact hc
    · rintro ⟨i, hi, himp, hpar, hno⟩
      rcases Nat.lt_or_ge (i + 1) j with h | h
      · exact Or.inr ⟨i, h, himp, hpar, fun k h1 h2 => hno k h1 (by omega)⟩
      · left
        have : j = i + 1 := by omega
        subst this
        simp only [opens, List.getElem?_toArray, himp, hpar, Bool.and_self]

theorem not_punct_of_string {t : Token} {c : Char} (h : t.isString = true) :
    t.isPunct c = false := by
  unfold Token.isString at h
  unfold Token.isPunct
  cases hk : t.kind <;> simp_all

/-- The scan's test at `j` is the model's `ImportPath`. -/
theorem path_iff (ts : List Token) (j : Nat) (hj : j < ts.length) (op : Bool)
    (hop : op = true ↔ Open ts j) :
    ImportPath ts j ↔
      (ts[j].isString && (direct ts.toArray j || aliased ts.toArray j || op)) = true := by
  have hget : ts[j]? = some ts[j] := List.getElem?_eq_getElem hj
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, hop]
  constructor
  · rintro ⟨hstr, i, hi, himp, hcase⟩
    rw [hget] at hstr
    have hstr' : ts[j].isString = true := hstr
    refine ⟨hstr', ?_⟩
    rcases hcase with rfl | ⟨rfl, hal⟩ | ⟨hpar, hno⟩
    · left; left
      simp only [direct, List.getElem?_toArray]
      exact himp
    · left; right
      simp only [aliased, List.getElem?_toArray, himp, hal, Bool.and_self]
    · right
      refine ⟨i, ?_, himp, hpar, fun k h1 h2 => hno k h2 h1⟩
      rcases Nat.lt_or_ge (i + 1) j with h | h
      · exact h
      · exfalso
        have : j = i + 1 := by omega
        subst this
        rw [hget] at hpar
        have hp : ts[i + 1].isPunct '(' = true := hpar
        rw [not_punct_of_string hstr'] at hp
        exact Bool.false_ne_true hp
  · rintro ⟨hstr, (hd | ha) | ho⟩
    · refine ⟨by rw [hget]; exact hstr, ?_⟩
      cases j with
      | zero => simp [direct] at hd
      | succ i =>
        simp only [direct, List.getElem?_toArray] at hd
        exact ⟨i, by omega, hd, Or.inl rfl⟩
    · refine ⟨by rw [hget]; exact hstr, ?_⟩
      cases j with
      | zero => simp [aliased] at ha
      | succ j =>
        cases j with
        | zero => simp [aliased] at ha
        | succ i =>
          simp only [aliased, List.getElem?_toArray, Bool.and_eq_true] at ha
          exact ⟨i, by omega, ha.1, Or.inr (Or.inl ⟨rfl, ha.2⟩)⟩
    · refine ⟨by rw [hget]; exact hstr, ?_⟩
      obtain ⟨i, hi, himp, hpar, hno⟩ := ho
      exact ⟨i, by omega, himp, Or.inr (Or.inr ⟨hpar, fun k h2 h1 => hno k h1 h2⟩)⟩

end Models.GoImportSection
