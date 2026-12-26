module

public import Plugins.GoGrpcConn.Functions
public import Std.Data.HashSet

@[expose] public section

/-!
# Imports

A package can only have the names that its imports give it. So the names are collected from the
imports, and then every one that the file also uses for something else is taken out.
-/

namespace GoGrpcConn

open Models.GoLex Models.GoPattern Models.GoScope Models.GoGrpcConn Shared.Go

/-- The imports from `j` on, each with its path, last first. `op` says that an import group is
open. -/
def importsFrom (a : Array Token) : List Token → (j : Nat) → (op : Bool) →
    List (Nat × List Char) → List (Nat × List Char)
  | [], _, _, out => out
  | t :: rest, j, op, out =>
    importsFrom a rest (j + 1) (Models.GoImportSection.opens a j || (op && !t.isPunct ')'))
      (if t.isString &&
          (Models.GoImportSection.direct a j || Models.GoImportSection.aliased a j || op) then
        match t.path? with
        | some p => (j, p.2) :: out
        | none => out
      else out)

def importList (a : Array Token) : List (Nat × List Char) := importsFrom a a.toList 0 false []

theorem mem_importsFrom {a : Array Token} (rest : List Token) (j : Nat) (op : Bool)
    (out : List (Nat × List Char)) (hd : a.toList.drop j = rest)
    (hop : op = true ↔ Models.GoImportSection.Open a.toList j) (k : Nat) (path : List Char) :
    (k, path) ∈ importsFrom a rest j op out ↔ (k, path) ∈ out ∨
      j ≤ k ∧ k < a.toList.length ∧ Models.GoImportSection.ImportPath a.toList k ∧
        (literalAt a.toList k).any (·.2 == path) = true := by
  induction rest generalizing j op out with
  | nil =>
    have := List.drop_eq_nil_iff.1 hd
    simp only [importsFrom]
    exact ⟨.inl, fun h => h.elim id fun ⟨h1, h2, _⟩ => by omega⟩
  | cons t rest ih =>
    obtain ⟨ht, hd⟩ := getElem?_of_drop hd
    obtain ⟨hj, hg⟩ := List.getElem?_eq_some_iff.1 ht
    have hopen := Models.GoImportSection.open_succ a.toList j hj op hop
    have hpath := Models.GoImportSection.path_iff a.toList j hj op hop
    have hg' : a[j] = t := by simpa using hg
    simp only [hg, Array.toArray_toList, hg'] at hopen hpath
    unfold importsFrom
    rw [ih (j + 1) _ _ hd hopen]
    have hl : literalAt a.toList j = t.path? := by simp [literalAt, ht, Token.path?]
    have old : (j ≤ k ∧ k < a.toList.length ∧ Models.GoImportSection.ImportPath a.toList k ∧
        (literalAt a.toList k).any (·.2 == path) = true) ↔
        (k = j ∧ Models.GoImportSection.ImportPath a.toList j ∧ t.path?.any (·.2 == path) = true) ∨
        (j + 1 ≤ k ∧ k < a.toList.length ∧ Models.GoImportSection.ImportPath a.toList k ∧
          (literalAt a.toList k).any (·.2 == path) = true) := by
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.eq_or_lt_of_le h1 with rfl | h1
        · exact .inl ⟨rfl, h2.2.1, hl ▸ h2.2.2⟩
        · exact .inr ⟨h1, h2⟩
      · rintro (⟨rfl, h2, h3⟩ | ⟨h1, h2⟩)
        · exact ⟨Nat.le_refl _, hj, h2, hl ▸ h3⟩
        · exact ⟨by omega, h2⟩
    rw [old, hpath, ← or_assoc]
    refine or_congr_left ?_
    split
    · rename_i hp
      cases t.path? with
      | none => simp
      | some p =>
        simp only [List.mem_cons, Prod.mk.injEq, hp, true_and, Option.any_some, beq_iff_eq,
          eq_comm (a := path)]
        exact or_comm
    · rename_i hp
      simp [hp]

theorem mem_importList {a : Array Token} {k : Nat} {path : String} :
    (k, path.toList) ∈ importList a ↔
      k < a.toList.length ∧ imports a.toList path k = true := by
  rw [importList, mem_importsFrom a.toList 0 _ _ List.drop_zero
    ⟨fun h => (by cases h), fun h => absurd h (Models.GoImportSection.open_zero _)⟩]
  simp only [List.not_mem_nil, false_or, Nat.zero_le, true_and, imports, Bool.and_eq_true,
    decide_eq_true_eq]
  exact and_congr_right fun _ => and_comm

theorem importsGrpc_eq (a : Array Token) :
    importsGrpc a.toList = (importList a).any (·.2 == grpcPath.toList) := by
  rw [Bool.eq_iff_iff, importsGrpc, someFrom_iff, List.any_eq_true]
  constructor
  · rintro ⟨j, -, hj, hi⟩
    exact ⟨(j, grpcPath.toList), mem_importList.2 ⟨hj, hi⟩, by simp⟩
  · rintro ⟨⟨j, p⟩, hm, hp⟩
    have hp : p = grpcPath.toList := beq_iff_eq.1 hp
    obtain ⟨hj, hi⟩ := (mem_importList (path := grpcPath)).1 (hp ▸ hm)
    exact ⟨j, Nat.zero_le j, hj, hi⟩

/-- The name that the import at `j` gives its package, which calls itself `own`. -/
def nameAt (a : Array Token) (own : List Char) (j : Nat) : Option (List Char) :=
  match a[j - 1]? with
  | some t => if t.isAlias then if t.kind == .ident then some t.text else none else some own
  | none => some own

/-- `s` with the names that the imports of `path` give. -/
def give (a : Array Token) (path own : List Char) :
    List (Nat × List Char) → Std.HashSet (List Char) → Std.HashSet (List Char)
  | [], s => s
  | (j, p) :: rest, s =>
    give a path own rest <|
      if p == path then
        match nameAt a own j with
        | some x => s.insert x
        | none => s
      else s

theorem contains_give {a : Array Token} {path own : List Char} (l : List (Nat × List Char))
    (s : Std.HashSet (List Char)) (x : List Char) :
    (give a path own l s).contains x = true ↔
      s.contains x = true ∨ ∃ j, (j, path) ∈ l ∧ nameAt a own j = some x := by
  induction l generalizing s with
  | nil => simp [give]
  | cons y l ih =>
    obtain ⟨j, p⟩ := y
    rw [give, ih]
    have : (∃ k, (k, path) ∈ (j, p) :: l ∧ nameAt a own k = some x) ↔
        (p = path ∧ nameAt a own j = some x) ∨ ∃ k, (k, path) ∈ l ∧ nameAt a own k = some x := by
      constructor
      · rintro ⟨k, hk, hn⟩
        rcases List.mem_cons.1 hk with hk | hk
        · cases hk
          exact .inl ⟨rfl, hn⟩
        · exact .inr ⟨k, hk, hn⟩
      · rintro (⟨rfl, hn⟩ | ⟨k, hk, hn⟩)
        · exact ⟨j, .head _, hn⟩
        · exact ⟨k, .tail _ hk, hn⟩
    rw [this, ← or_assoc]
    refine or_congr_left ?_
    by_cases hp : p = path
    · cases nameAt a own j <;> simp [hp, or_comm]
    · simp [hp]

/-- `s` without the names that the file uses, from `i` on, for something that is no package. -/
def unspoiled (a : Array Token) :
    List Token → Nat → Std.HashSet (List Char) → Std.HashSet (List Char)
  | [], _, s => s
  | t :: rest, i, s =>
    unspoiled a rest (i + 1) <|
      if after a i (.punct '.') || isSelected a i || row a (i + 1) [.string] then s
      else s.erase t.text

theorem contains_unspoiled {a : Array Token} (rest : List Token) (i : Nat)
    (s : Std.HashSet (List Char)) (hd : a.toList.drop i = rest) (x : List Char) :
    (unspoiled a rest i s).contains x = true ↔ s.contains x = true ∧
      ∀ j, i ≤ j → TextIs a.toList j x → (After a.toList j (.punct '.') || selected a.toList j ||
        At a.toList (j + 1) [.string]) = true := by
  induction rest generalizing i s with
  | nil =>
    have := List.drop_eq_nil_iff.1 hd
    refine ⟨fun h => ⟨h, fun j hj ⟨t, ht, _⟩ => ?_⟩, fun h => h.1⟩
    have := (List.getElem?_eq_some_iff.1 ht).1
    omega
  | cons t rest ih =>
    obtain ⟨ht, hd⟩ := getElem?_of_drop hd
    rw [unspoiled, ih _ _ hd]
    simp only [after_eq, isSelected_eq, row_eq]
    have old {p : Nat → Prop} : (∀ j, i ≤ j → TextIs a.toList j x → p j) ↔
        (t.text = x → p i) ∧ ∀ j, i + 1 ≤ j → TextIs a.toList j x → p j := by
      constructor
      · exact fun h => ⟨fun hx => h i (Nat.le_refl i) ⟨t, ht, hx⟩, fun j hj => h j (by omega)⟩
      · rintro ⟨h0, h⟩ j hj hx
        rcases Nat.eq_or_lt_of_le hj with rfl | hj
        · obtain ⟨u, hu, hx⟩ := hx
          rw [ht] at hu
          cases hu
          exact h0 hx
        · exact h j hj hx
    rw [old, ← and_assoc]
    refine and_congr_left fun _ => ?_
    split
    · rename_i h
      simp [h]
    · rename_i h
      simp only [h, Std.HashSet.contains_erase, Bool.and_eq_true, Bool.not_eq_true',
        beq_eq_false_iff_ne, ne_eq, imp_false, Bool.false_eq_true]
      exact and_comm

/-- The names of the package `path` in this file. -/
def packageNames (a : Array Token) (l : List (Nat × List Char)) (path own : String) :
    Std.HashSet (List Char) :=
  unspoiled a a.toList 0 (give a path.toList own.toList l ∅)

/-- `package` of the model, with the names of the package. -/
def isPackage (a : Array Token) (names : Std.HashSet (List Char)) (q : Nat) : Bool :=
  row a q [.ident, .punct '.'] &&
    match a[q]? with
    | some t => names.contains t.text
    | none => false

theorem at_ident {ts : List Token} {i : Nat} {ps : List Pat} (h : At ts i (.ident :: ps) = true) :
    ∃ t, ts[i]? = some t ∧ t.kind = .ident := by
  cases ht : ts[i]? with
  | none =>
    rw [At, List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 ht)] at h
    cases h
  | some t =>
    rw [At, drop_of_getElem? ht, Row, Bool.and_eq_true] at h
    exact ⟨t, rfl, by simpa [Pat.fits] using h.1⟩

theorem same_iff {ts : List Token} {i j : Nat} {t : Token} (ht : ts[i]? = some t)
    (hk : t.kind = .ident) : same ts i j = true ↔ TextIs ts j t.text := by
  simp only [same, ht, Option.any_some, hk, beq_self_eq_true, Bool.true_and, TextIs]
  cases ts[j]? with
  | none => simp
  | some u => simp [eq_comm (a := u.text)]

theorem isPackage_eq (a : Array Token) (path own : String) (q : Nat) :
    isPackage a (packageNames a (importList a) path own) q = package a.toList path own q := by
  rw [Bool.eq_iff_iff, isPackage, package, row_eq, Bool.and_assoc, Bool.and_eq_true,
    Bool.and_eq_true]
  refine and_congr_right fun hq => ?_
  obtain ⟨t, ht, hk⟩ := at_ident hq
  rw [← Array.getElem?_toList, ht]
  simp only [packageNames, contains_unspoiled a.toList 0 _ List.drop_zero,
    contains_give, Bool.and_eq_true,
    Std.HashSet.contains_empty, Bool.false_eq_true, false_or, mem_importList]
  refine and_congr ?_ ?_
  · rw [names, someFrom_iff]
    refine exists_congr fun j => ?_
    simp only [Nat.zero_le, true_and, Bool.and_eq_true, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    have own' : (some own.toList = some t.text) ↔ At a.toList q [.word own] = true := by
      rw [At, drop_of_getElem? ht]
      simp [Row, Pat.fits, Token.isWord, hk, eq_comm (a := t.text)]
    unfold nameAt
    rw [← Array.getElem?_toList]
    cases hj : a.toList[j - 1]? with
    | none => simpa using own'
    | some u =>
      simp only [Option.any_some]
      by_cases ha : u.isAlias = true
      · rw [ite_eq_left ha, ite_eq_left ha]
        simp only [same, hj, ht, Option.any_some, Bool.and_eq_true, beq_iff_eq]
        by_cases hu : u.kind = .ident <;> simp [hu]
      · rw [ite_eq_right ha, ite_eq_right ha]
        exact own'
  · rw [imported, allFrom_iff]
    refine forall_congr' fun j => ?_
    simp only [Nat.zero_le, true_implies]
    constructor
    · intro h _
      cases hs : same a.toList q j
      · rfl
      · simpa using h ((same_iff ht hk).1 hs)
    · intro h hx
      have hj : j < a.toList.length := by
        obtain ⟨u, hu, -⟩ := hx
        exact (List.getElem?_eq_some_iff.1 hu).1
      simpa [(same_iff ht hk).2 hx] using h hj

end GoGrpcConn
