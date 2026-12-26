module

public import Plugins.GoGrpcServer.Scopes
public import Std.Data.HashSet

@[expose] public section

/-!
# Names

`names` holds the names of which some use in the file rules out an import, a function or a type of the
package.
-/

namespace GoGrpcServer

open Models.GoLex Models.GoPattern Models.GoScope Models.GoGrpcServer

inductive Ask where
  /-- Is the name an import? -/
  | package
  /-- Is it a function? -/
  | function
  /-- Is it a type of the package? -/
  | type

/-- The use at `j` says no. -/
def Scopes.bad (x : Scopes) (w : Ask) (j : Nat) : Bool :=
  let a := x.b.a
  match w with
  | .package => !(PB a j '.' || selectedF a j || Q a (j + 1))
  | .function => !(PB a j '.' || (calledF a j && !x.mayDeclare j) || P a (j + 1) ')')
  | .type => x.local j || x.mayBeParameter j

/-- The names with a use that says no, below the first argument. -/
def badGo (x : Scopes) (w : Ask) : Nat → Std.HashSet (List Char) → Std.HashSet (List Char)
  | 0, s => s
  | j + 1, s =>
    badGo x w j
      (match x.b.a[j]? with
        | some t => if t.kind == .ident && x.bad w j then s.insert t.text else s
        | none => s)

structure Names where
  s : Scopes
  packages : Std.HashSet (List Char)
  functions : Std.HashSet (List Char)
  types : Std.HashSet (List Char)

def names (x : Scopes) : Names where
  s := x
  packages := badGo x .package x.b.a.size ∅
  functions := badGo x .function x.b.a.size ∅
  types := badGo x .type x.b.a.size ∅

/-- No use of the name at `i` is in `s`. -/
def clean (a : Array Token) (s : Std.HashSet (List Char)) (i : Nat) : Bool :=
  match a[i]? with
  | some t => !(t.kind == .ident && s.contains t.text)
  | none => true

/-- `literal` at `p`: the position of the type and of the closing brace. -/
def Names.literal (x : Names) (p : Nat) : Option (Nat × Nat) :=
  let a := x.s.b.a
  let b := if P a p '&' then p + 1 else p
  if I a b then
    if P a (b + 1) '{' then
      if touchesF a b && clean a x.types b then (x.s.b.close (b + 2)).map (b, ·) else none
    else if P a (b + 1) '.' && I a (b + 2) && P a (b + 3) '{' && touchesF a (b + 2) &&
        clean a x.packages b then (x.s.b.close (b + 4)).map (b + 2, ·)
    else none
  else none

theorem badGo_spec (x : Scopes) (w : Ask) (k : Nat) (s : Std.HashSet (List Char)) (y : List Char) :
    (badGo x w k s).contains y = true ↔ s.contains y = true ∨
      ∃ j < k, ∃ t, x.b.a[j]? = some t ∧ t.kind = .ident ∧ x.bad w j = true ∧ t.text = y := by
  induction k generalizing s with
  | zero => simp [badGo]
  | succ k ih =>
    rw [badGo, ih]
    have split : (∃ j < k + 1, ∃ t, x.b.a[j]? = some t ∧ t.kind = .ident ∧ x.bad w j = true ∧
          t.text = y) ↔
        (∃ t, x.b.a[k]? = some t ∧ t.kind = .ident ∧ x.bad w k = true ∧ t.text = y) ∨
        ∃ j < k, ∃ t, x.b.a[j]? = some t ∧ t.kind = .ident ∧ x.bad w j = true ∧ t.text = y := by
      constructor
      · rintro ⟨j, hj, r⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact .inr ⟨j, hj, r⟩
        · exact .inl r
      · rintro (r | ⟨j, hj, r⟩)
        · exact ⟨k, by omega, r⟩
        · exact ⟨j, by omega, r⟩
    rw [split, ← or_assoc]
    refine or_congr ?_ Iff.rfl
    cases x.b.a[k]? with
    | none => simp
    | some t =>
      simp only [Option.some.injEq, exists_eq_left']
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
        simp [hc.1, hc.2, or_comm]
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        constructor
        · exact .inl
        · rintro (h | ⟨h1, h2, -⟩)
          · exact h
          · exact absurd ⟨h1, h2⟩ hc

theorem clean_iff {x : Base} (h : x.Ok) (w : Ask) (i : Nat) :
    clean x.a (badGo (scopes x) w x.a.size ∅) i = true ↔
      ∀ j < x.a.size, same x.a.toList i j = true → (scopes x).bad w j = false := by
  unfold clean
  cases hi : x.a[i]? with
  | none =>
    simp only [true_iff]
    intro j _ hs
    obtain ⟨t, u, ht, -⟩ := same_iff.1 hs
    rw [hi] at ht; cases ht
  | some t =>
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    rw [← Bool.not_eq_true, badGo_spec]
    simp only [Std.HashSet.contains_empty, Bool.false_eq_true, false_or]
    constructor
    · intro hc j hj hs
      obtain ⟨t', u, ht, hu, hk, he⟩ := same_iff.1 hs
      rw [hi] at ht; cases ht
      rcases hc with hc | hc
      · exact absurd hk hc
      · refine Bool.eq_false_iff.2 fun hb => hc ⟨j, hj, u, hu, h.ident hi hu hk he, hb, he.symm⟩
    · intro hc
      by_cases hk : t.kind = .ident
      · refine .inr ?_
        rintro ⟨j, hj, u, hu, -, hb, he⟩
        have := hc j hj (same_iff.2 ⟨t, u, hi, hu, hk, he.symm⟩)
        rw [hb] at this; cases this
      · exact .inl hk

theorem imported_eq {x : Base} (h : x.Ok) (q : Nat) :
    clean x.a (names (scopes x)).packages q = imported x.a.toList q := by
  rw [Bool.eq_iff_iff]
  refine (clean_iff h .package q).trans ?_
  unfold imported
  rw [allFrom_iff]
  simp only [Nat.zero_le, forall_const, Array.length_toList]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  simp only [Scopes.bad, After_punct, selectedF_eq, At_cons, At_nil, fit_string, Bool.and_true]
  change (_ → (!(PB x.a j '.' || selected x.a.toList j || Q x.a (j + 1))) = false) ↔ _
  cases same x.a.toList q j <;> cases PB x.a j '.' <;> cases selected x.a.toList j <;> simp

theorem ofFunction_eq {x : Base} (h : x.Ok) (q : Nat) :
    clean x.a (names (scopes x)).functions q = ofFunction x.a.toList q := by
  rw [Bool.eq_iff_iff]
  refine (clean_iff h .function q).trans ?_
  unfold ofFunction
  rw [allFrom_iff]
  simp only [Nat.zero_le, forall_const, Array.length_toList]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  simp only [Scopes.bad, After_punct, calledF_eq, At_cons, At_nil, fit_punct, Bool.and_true,
    mayDeclare_eq h hj]
  change (_ → (!(PB x.a j '.' || (called x.a.toList j && _) || P x.a (j + 1) ')')) = false) ↔ _
  cases same x.a.toList q j <;> cases PB x.a j '.' <;> cases called x.a.toList j <;>
    cases mayDeclare x.a.toList j <;> simp

theorem ofPackage_eq {x : Base} (h : x.Ok) (t : Nat) :
    clean x.a (names (scopes x)).types t = ofPackage x.a.toList t := by
  rw [Bool.eq_iff_iff]
  refine (clean_iff h .type t).trans ?_
  unfold ofPackage
  rw [allFrom_iff]
  simp only [Nat.zero_le, forall_const, Array.length_toList, Scopes.bad, Bool.or_eq_false_iff,
    Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
  constructor
  · intro hc j hj
    refine ⟨Bool.eq_false_iff.2 fun hd => ?_, ?_⟩
    · simp only [declaresLocally, At_cons, At_nil, fit_word, fit_punct, Bool.and_true, s_type,
        Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Option.any_eq_true,
        someFrom_iff] at hd
      obtain ⟨⟨hw, ho⟩, hs | ⟨hp, z, hz, y, hy, hyz, hs⟩⟩ := hd
      · have hj' : j + 1 < x.a.size := by
          obtain ⟨_, u, -, hu, -⟩ := same_iff.1 hs
          exact (Array.getElem?_eq_some_iff.1 hu).1
        have := (hc _ hj' hs).1
        rw [(local_iff h hj').2 (.inl ⟨by omega, hw, ho⟩)] at this
        cases this
      · have hj' : y < x.a.size := by
          obtain ⟨_, u, -, hu, -⟩ := same_iff.1 hs
          exact (Array.getElem?_eq_some_iff.1 hu).1
        have := (hc _ hj' hs).1
        rw [(local_iff h hj').2 (.inr ⟨j, by omega, z, hw, hp, ho, hz, hyz⟩)] at this
        cases this
    · cases hs : same x.a.toList t j with
      | false => exact .inl rfl
      | true => exact .inr ((mayBeParameter_eq h hj).symm.trans (hc j hj hs).2)
  · intro hc j hj hs
    refine ⟨Bool.eq_false_iff.2 fun hl => ?_, ?_⟩
    · rcases (local_iff h hj).1 hl with ⟨h0, hw, ho⟩ | ⟨k, hk, z, hw, hp, ho, hz, hjz⟩
      · have := (hc (j - 1) (by omega)).1
        simp only [declaresLocally, At_cons, At_nil, fit_word, Bool.and_true, s_type, hw, ho,
          Nat.sub_add_cancel h0, hs] at this
        simp at this
      · have hne : j ≠ k + 1 := by
          rintro rfl
          obtain ⟨t, u, ht, hu, hk, he⟩ := same_iff.1 hs
          have := h.ident ht hu hk he
          simp [P, hu, this] at hp
        have hd := (hc k (by omega)).1
        have : someFrom (same x.a.toList t) (k + 2) z = true :=
          someFrom_iff.2 ⟨j, by omega, hjz, hs⟩
        simp [declaresLocally, At_cons, At_nil, fit_word, fit_punct, s_type, hw, ho, hp, hz,
          this] at hd
    · rw [mayBeParameter_eq h hj]
      rcases (hc j hj).2 with h' | h'
      · rw [hs] at h'; cases h'
      · exact h'

theorem b_scopes (x : Base) : (scopes x).b = x := rfl
theorem s_names (x : Scopes) : (names x).s = x := rfl

end GoGrpcServer
