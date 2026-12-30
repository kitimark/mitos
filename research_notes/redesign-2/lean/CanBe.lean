import Std.Data.HashMap
open Std

structure Meth where
  id : Nat
  sig : Nat
  fn : Nat
structure Ty where
  key : Nat
  loose : Bool   -- it has type parameters, so that names have to do
  meths : List Meth
structure Ask where
  name : Nat
  id : Nat
  loose : Bool
  need : List (Nat × Nat)   -- the interface: (method, signature)

/-- The type has each method of the interface. -/
def Fits (t : Ty) (q : Ask) : Prop :=
  ∀ n ∈ q.need, ∃ m ∈ t.meths, m.id = n.1 ∧ (t.loose = true ∨ q.loose = true ∨ m.sig = n.2)
/-- `can-be`, as a person would say it. -/
def CanBe (ts : List Ty) (q : Ask) (f : Nat) : Prop :=
  ∃ t ∈ ts, Fits t q ∧ ∃ m ∈ t.meths, m.id = q.id ∧ m.fn = f

def fits (t : Ty) (q : Ask) : Bool :=
  q.need.all fun n => t.meths.any fun m => m.id == n.1 && (t.loose || q.loose || m.sig == n.2)
theorem fits_iff {t q} : fits t q = true ↔ Fits t q := by
  simp [fits, Fits, Bool.or_eq_true, or_assoc]

abbrev Table := HashMap Nat (List (Ty × Nat))
def put (T : Table) (k : Nat) (x : Ty × Nat) : Table := T.insert k (x :: T.getD k [])
theorem mem_put {T : Table} {k k' x y} : y ∈ (put T k x).getD k' [] ↔ (k = k' ∧ y = x) ∨ y ∈ T.getD k' [] := by
  simp only [put, HashMap.getD_insert, beq_iff_eq]
  split
  · next h => subst h; simp
  · next h => simp [h]

def rows (ts : List Ty) : List (Nat × Ty × Nat) := ts.flatMap fun t => t.meths.map fun m => (m.id, t, m.fn)
def table (ts : List Ty) : Table := (rows ts).foldl (fun T r => put T r.1 r.2) ∅
theorem mem_fold {rs : List (Nat × Ty × Nat)} {T : Table} {k y} :
    y ∈ (rs.foldl (fun T r => put T r.1 r.2) T).getD k [] ↔ (k, y) ∈ rs ∨ y ∈ T.getD k [] := by
  induction rs generalizing T with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons, ih, mem_put, List.mem_cons]
    constructor
    · rintro (h | ⟨h, h'⟩ | h)
      · exact .inl (.inr h)
      · exact .inl (.inl (by cases r; simp_all))
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl (by cases h; simp))
      · exact .inl h
      · exact .inr (.inr h)

def canBe (T : Table) (q : Ask) : List Nat :=
  (T.getD q.id []).filterMap fun (t, f) => if fits t q then some f else none

/-- The join gives each function that can run, and no other one. -/
theorem canBe_iff {ts : List Ty} {q : Ask} {f : Nat} : f ∈ canBe (table ts) q ↔ CanBe ts q f := by
  simp only [canBe, table, List.mem_filterMap, mem_fold, rows, List.mem_flatMap, List.mem_map, CanBe]
  constructor
  · rintro ⟨⟨t, g⟩, h, hf⟩
    split at hf
    · next hq =>
      cases hf
      rcases h with ⟨t', ht, m, hm, he⟩ | h
      · simp only [Prod.mk.injEq] at he
        obtain ⟨h1, rfl, h2⟩ := he
        exact ⟨t', ht, fits_iff.1 hq, m, hm, h1, h2⟩
      · simp at h
    · cases hf
  · rintro ⟨t, ht, hq, m, hm, hi, rfl⟩
    exact ⟨(t, m.fn), .inl ⟨t, ht, m, hm, by rw [hi]⟩, by simp [fits_iff.2 hq]⟩
-- axioms: propext, Classical.choice, Quot.sound

#print axioms canBe_iff
