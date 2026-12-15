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

/-- Drop each element equal to the one before it, as Go's `slices.Compact` does. -/
def compact : List String → List String
  | a :: b :: rest => if a = b then compact (b :: rest) else a :: compact (b :: rest)
  | l => l

/-- The rows in strictly increasing order, each once. -/
def sortedRows (rows : List String) : List String :=
  compact (rows.mergeSort fun a b => decide (a ≤ b))

theorem compact_cons_cons (a b : String) (rest : List String) :
    compact (a :: b :: rest) = if a = b then compact (b :: rest) else a :: compact (b :: rest) := by
  rw [compact]

theorem mem_compact {x : String} : ∀ {l : List String}, x ∈ compact l ↔ x ∈ l
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | a :: b :: rest => by
    have ih := @mem_compact x (b :: rest)
    rw [compact_cons_cons]
    split
    · next h =>
      subst h
      rw [ih]
      simp only [List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (h | h)
        · exact Or.inl h
        · exact h
    · simp only [List.mem_cons, ih]

/-- On a list in non-decreasing order, `compact` leaves a strictly increasing one. -/
theorem compact_strict : ∀ {l : List String}, l.Pairwise (· ≤ ·) → (compact l).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    have hb := (List.pairwise_cons.mp h).2
    have ih := compact_strict hb
    rw [compact_cons_cons]
    split
    · exact ih
    · next hab =>
      refine List.Pairwise.cons (fun y hy => ?_) ih
      have hy' : y ∈ b :: rest := mem_compact.mp hy
      have hay : a ≤ y := (List.pairwise_cons.mp h).1 y hy'
      refine Std.lt_of_le_of_ne hay fun hEq => hab ?_
      subst hEq
      have hba : b ≤ a := by
        rcases List.mem_cons.mp hy' with h' | hr
        · exact h' ▸ Std.le_refl _
        · exact (List.pairwise_cons.mp hb).1 _ hr
      exact Std.le_antisymm ((List.pairwise_cons.mp h).1 b List.mem_cons_self) hba

/-- `sortedRows` keeps exactly the rows it is given. -/
theorem mem_sortedRows {x : String} {rows : List String} : x ∈ sortedRows rows ↔ x ∈ rows := by
  rw [sortedRows, mem_compact, List.mem_mergeSort]

/-- `sortedRows` is strictly increasing: sorted, and no row twice. -/
theorem sortedRows_strict (rows : List String) : (sortedRows rows).Pairwise (· < ·) := by
  apply compact_strict
  have h := List.pairwise_mergeSort (le := fun a b : String => decide (a ≤ b))
    (fun _ _ _ h₁ h₂ => decide_eq_true (Std.le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)))
    (fun a b => by
      rcases Std.le_total (a := a) (b := b) with h | h <;> simp [h])
    rows
  exact h.imp of_decide_eq_true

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
