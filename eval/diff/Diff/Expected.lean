module

public import Std.Data.TreeSet

public section

namespace Diff

/-!
The GoMod corpus's `expected.tsv`, from the module, the paths and the versions that
`go mod edit -json` prints for each case: the header, then one row per observation,
`<case>\tgo.module\tmodule=<path>` or `<case>\tgo.requirement\tmodule=<path>\tversion=<version>`,
strictly increasing, which is what `LC_ALL=C sort -u` gives (UTF-8 byte order is code point order, and `String`'s `<` compares
code points). `eval/oracle/` writes the other corpora's tables in the same format.

A version here is the value that Go reads, unquoted and canonical. The model's is the token as the
file writes it. A case where the two differ would show as a difference in gate 7, and the corpus
has none.
-/

/-- A `require` line: its path and its version. -/
structure Requirement where
  path : String
  version : String
  deriving DecidableEq, Repr

/-- What one `go.mod` states: its module path, if any, and every `require` line in order. -/
structure Stated where
  modules : List String
  requires : List Requirement
  deriving DecidableEq, Repr

/-- The first line of every `expected.tsv`. -/
def expectedHeader : String := "# case\ttype\tfield=text..."

/-- The rows in strictly increasing order, each once: the keys of a `Std.TreeSet`, in order. -/
def sortedRows (rows : List String) : List String :=
  (Std.TreeSet.ofList rows compare).toList

/-- `sortedRows` keeps exactly the rows it is given. -/
theorem mem_sortedRows {x : String} {rows : List String} : x ∈ sortedRows rows ↔ x ∈ rows := by
  simp [sortedRows]

/-- `sortedRows` is strictly increasing: sorted, and no row twice. -/
theorem sortedRows_strict (rows : List String) : (sortedRows rows).Pairwise (· < ·) :=
  Std.TreeSet.ordered_toList.imp Std.compare_eq_lt.mp

/-- The rows of one case: a `go.module` for its module path, a `go.requirement` for each `require`
line. -/
def rowsOf (c : String) (k : Stated) : List String :=
  k.modules.map (s!"{c}\tgo.module\tmodule=" ++ ·) ++
    k.requires.map fun r => s!"{c}\tgo.requirement\tmodule={r.path}\tversion={r.version}"

/-- The bytes of `expected.tsv` for these cases. -/
def expectedTsv (cases : List (String × Stated)) : String :=
  String.join ((expectedHeader :: sortedRows (cases.flatMap fun (c, k) => rowsOf c k)).map (· ++ "\n"))

/-- The number of rows `expectedTsv` writes after its header. -/
def expectedRows (cases : List (String × Stated)) : Nat :=
  (sortedRows (cases.flatMap fun (c, k) => rowsOf c k)).length

#guard sortedRows ["b", "a", "b", "c", "a"] == ["a", "b", "c"]
#guard sortedRows [] == []

#guard expectedTsv [("z", ⟨["m"], [⟨"b", "v1"⟩, ⟨"a", "v1"⟩, ⟨"b", "v1"⟩, ⟨"b", "v2"⟩]⟩),
    ("a", ⟨[], [⟨"x", "v3"⟩]⟩)] ==
  "# case\ttype\tfield=text...\n" ++
  "a\tgo.requirement\tmodule=x\tversion=v3\n" ++
  "z\tgo.module\tmodule=m\n" ++
  "z\tgo.requirement\tmodule=a\tversion=v1\n" ++
  "z\tgo.requirement\tmodule=b\tversion=v1\n" ++
  "z\tgo.requirement\tmodule=b\tversion=v2\n"

#guard expectedTsv [] == "# case\ttype\tfield=text...\n"

end Diff
