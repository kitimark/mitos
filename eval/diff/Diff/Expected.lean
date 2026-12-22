module

public import Std.Data.TreeSet

public section

namespace Diff

/-!
The GoMod corpus's `expected.tsv`, from the keys `go mod edit -json` prints for each case: the
header, then one row `<case>\t<fact kind>\tgo-module\t<key>` per fact, strictly increasing, which is
what `LC_ALL=C sort -u` gives (UTF-8 byte order is code point order, and `String`'s `<` compares
code points). `eval/oracle/` writes the other corpora's tables in the same format.
-/

/-- The keys one `go.mod` declares: its module path, if any, and every `require` path in order. -/
structure Keys where
  modules : List String
  requires : List String
  deriving DecidableEq, Repr

/-- The first line of every `expected.tsv`. -/
def expectedHeader : String := "# case\tfact kind\tidentity kind\tkey"

/-- The rows in strictly increasing order, each once: the keys of a `Std.TreeSet`, in order. -/
def sortedRows (rows : List String) : List String :=
  (Std.TreeSet.ofList rows compare).toList

/-- `sortedRows` keeps exactly the rows it is given. -/
theorem mem_sortedRows {x : String} {rows : List String} : x ∈ sortedRows rows ↔ x ∈ rows := by
  simp [sortedRows]

/-- `sortedRows` is strictly increasing: sorted, and no row twice. -/
theorem sortedRows_strict (rows : List String) : (sortedRows rows).Pairwise (· < ·) :=
  Std.TreeSet.ordered_toList.imp Std.compare_eq_lt.mp

/-- The rows of one case: `provides` for its module path, `requires` for each `require` path. -/
def rowsOf (c : String) (k : Keys) : List String :=
  k.modules.map (s!"{c}\tprovides\tgo-module\t" ++ ·) ++
    k.requires.map (s!"{c}\trequires\tgo-module\t" ++ ·)

/-- The bytes of `expected.tsv` for these cases and their keys. -/
def expectedTsv (cases : List (String × Keys)) : String :=
  String.join ((expectedHeader :: sortedRows (cases.flatMap fun (c, k) => rowsOf c k)).map (· ++ "\n"))

/-- The number of rows `expectedTsv` writes after its header. -/
def expectedRows (cases : List (String × Keys)) : Nat :=
  (sortedRows (cases.flatMap fun (c, k) => rowsOf c k)).length

#guard sortedRows ["b", "a", "b", "c", "a"] == ["a", "b", "c"]
#guard sortedRows [] == []

#guard expectedTsv [("z", ⟨["m"], ["b", "a", "b"]⟩), ("a", ⟨[], ["x"]⟩)] ==
  "# case\tfact kind\tidentity kind\tkey\n" ++
  "a\trequires\tgo-module\tx\n" ++
  "z\tprovides\tgo-module\tm\n" ++
  "z\trequires\tgo-module\ta\n" ++
  "z\trequires\tgo-module\tb\n"

#guard expectedTsv [] == "# case\tfact kind\tidentity kind\tkey\n"

end Diff
