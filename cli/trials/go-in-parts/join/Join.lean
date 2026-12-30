import Std.Data.HashMap
/-! What fits what, over the raw facts of all packages. A type is a list of (method, signature, function). -/
open Std

structure Meth where
  id : Nat
  sig : Nat
  fn : Nat
deriving DecidableEq, Repr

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

/-- The types by the method that they have, so that nobody looks at the others. -/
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

/-- **The join gives each function that can run, and no other one.** -/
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

#print axioms canBe_iff

/-! The other half, only to see what it costs: each function goes on along the edges. -/
def solve (n : Nat) (out : Array (Array Nat)) (fs : Array Nat) : Nat := Id.run do
  let mut has : Array (HashSet Nat) := .replicate n ∅
  let mut todo : Array (Nat × Nat) := fs.map fun f => (f, f)
  let mut total := 0
  while !todo.isEmpty do
    let (s, f) := todo.back!
    todo := todo.pop
    if has[s]!.contains f then continue
    has := has.modify s (·.insert f)
    total := total + 1
    for o in out[s]! do
      -- What is a function itself takes in nothing.
      unless has[o]!.contains f do todo := todo.push (o, f)
  return total

partial def triples : List Nat → List Meth | a :: b :: c :: r => ⟨a, b, c⟩ :: triples r | _ => []
partial def pairs : List Nat → List (Nat × Nat) | a :: b :: r => (a, b) :: pairs r | _ => []

def main (args : List String) : IO Unit := do
  let ls := (← IO.FS.lines args[0]!).map fun l => match l.splitOn " " with | k :: r => (k, r.map String.toNat!) | _ => ("", [])
  let ts := ls.toList.filterMap fun (k, r) => match k, r with | "T", a :: g :: ms => some { key := a, loose := g == 1, meths := triples ms : Ty } | _, _ => none
  let qs := ls.filterMap fun (k, r) => match k, r with | "Q", a :: i :: g :: ms => some { name := a, id := i, loose := g == 1, need := pairs ms : Ask } | _, _ => none
  let gs := (← IO.FS.lines args[1]!).map fun l => match l.splitOn " " with | k :: r => (k, r.map String.toNat!) | _ => ("", [])
  for _ in [0:3] do
    let a ← IO.monoMsNow
    let T := table ts
    let b ← IO.monoMsNow
    let mut n := 0
    let mut d : HashSet (Nat × Nat) := ∅
    for q in qs do
      for f in canBe T q do
        n := n + 1
        if f != q.name then d := d.insert (q.name, f)
    let c ← IO.monoMsNow
    let mut out : Array (Array Nat) := #[]
    for (k, r) in gs do
      if let ("E", [x, y]) := (k, r) then
        while out.size ≤ max x y do out := out.push #[]
        out := out.modify x (·.push y)
    let m ← IO.monoMsNow
    let t := solve out.size out (gs.filterMap fun (k, r) => if k == "F" then r.head? else none)
    let e ← IO.monoMsNow
    IO.println s!"types {ts.length} questions {qs.size} table {b - a} ms, can-be {n} ({d.size} pairs) {c - b} ms | places {out.size} edges {gs.size} graph {m - c} ms, solve {t} facts {e - m} ms"
