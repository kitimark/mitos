module

public import Plugins.GoGrpcServer.Base

@[expose] public section

/-!
# What stands around a position

`scopes` holds what the model finds with `someFrom` over the positions before one: the groups, the
receivers and the interfaces around it, and where the function around it ends.
-/

namespace GoGrpcServer

open Models.GoLex Models.GoPattern Models.GoScope Models.GoGrpcServer
open Shared.Go (close_bounds)

inductive Head where
  | iface
  | receiver
  | localType
  | constant
  | declares

/-- Where the bracket ends that the head at `k` opens. -/
def Base.head (x : Base) (w : Head) (k : Nat) : Option Nat :=
  if (match w with
    | .iface => W x.a k wInterface && P x.a (k + 1) '{'
    | .receiver => W x.a k wFunc && P x.a (k + 1) '(' && x.out k
    | .localType => W x.a k wType && P x.a (k + 1) '(' && !x.out k
    | .constant => W x.a k wConst && P x.a (k + 1) '('
    | .declares => ((W x.a k wVar || W x.a k wType || W x.a k wConst) && P x.a (k + 1) '(') ||
        (W x.a k wStruct && P x.a (k + 1) '{')) then x.close (k + 2)
  else none

/-- For each position the furthest end of a head before it. -/
def maxGo (x : Base) (w : Head) : Nat → Nat → Nat → Array Nat → Array Nat
  | 0, _, _, out => out
  | k + 1, j, m, out =>
    maxGo x w k (j + 1)
      (match x.head w j with
        | some z => max m z
        | none => m)
      (out.push m)

/-- What the end of a head has to be for the head to count at `j`. -/
def Base.key (x : Base) (w : Head) (j : Nat) : Option Nat :=
  match w with
  | .receiver => some (j - 1)
  | _ => x.close j

/-- For each position whether a head before it ends at its `key`. -/
def groupGo (x : Base) (w : Head) : Nat → Nat → Array Bool → Array Bool → Array Bool
  | 0, _, _, out => out
  | k + 1, j, mark, out =>
    let b := match x.key w j with
      | some z => mark.getD z false
      | none => false
    groupGo x w k (j + 1)
      (match x.head w j with
        | some z => mark.setIfInBounds z true
        | none => mark)
      (out.push b)

def Base.group (x : Base) (w : Head) : Array Bool :=
  groupGo x w x.a.size 0 (Array.replicate x.a.size false) Array.empty

def Base.far (x : Base) (w : Head) : Array Nat := maxGo x w x.a.size 0 0 Array.empty

/-- A function starts at `k`, or what follows a body. -/
def Base.stop (x : Base) (k : Nat) : Bool :=
  x.out k && (W x.a k wFunc || (decide (0 < k) && P x.a (k - 1) '}'))

/-- For each position the first `stop` from there on. -/
def stopGo (x : Base) : Nat → Nat → List Nat → List Nat
  | 0, _, out => out
  | i + 1, s, out =>
    let s := if x.stop i then i else s
    stopGo x i s (s :: out)

structure Scopes where
  b : Base
  /-- The end of the function around a position. -/
  S : Array Nat
  /-- In a group of `const (…)`. -/
  gC : Array Bool
  /-- In a group that declares. -/
  gD : Array Bool
  /-- After a receiver. -/
  gR : Array Bool
  mI : Array Nat
  mR : Array Nat
  mT : Array Nat

def scopes (b : Base) : Scopes where
  b := b
  S := (stopGo b b.a.size b.a.size []).toArray
  gC := b.group .constant
  gD := b.group .declares
  gR := b.group .receiver
  mI := b.far .iface
  mR := b.far .receiver
  mT := b.far .localType

def Scopes.stopAt (x : Scopes) (i : Nat) : Nat := x.S.getD i 0

def Scopes.reads (x : Scopes) (j : Nat) : Bool :=
  let a := x.b.a
  PB a j '.' || (!PB a j '&' && (selectedF a j ||
    (P a (j + 1) ')' && !x.gC.getD j false &&
      (!PB a j '(' ||
        (decide (0 < j - 1) && I a (j - 1 - 1) && touchesF a (j - 2) && !isHeaderF a (j - 2))))))

def Scopes.declared (x : Scopes) (n : Nat) : Bool :=
  let a := x.b.a
  WB a n wFunc || (PB a n ')' && x.gR.getD n false) || decide (n < x.mI.getD n 0)

def Scopes.mayDeclare (x : Scopes) (j : Nat) : Bool :=
  let a := x.b.a
  WB a j wVar || WB a j wType || WB a j wConst || PB a j '(' || PB a j ',' || x.gD.getD j false

/-- The name at `x` is declared in a function as a type. -/
def Scopes.local (x : Scopes) (j : Nat) : Bool :=
  (WB x.b.a j wType && !x.b.out (j - 1)) || decide (j < x.mT.getD j 0)

def Scopes.mayBeParameter (x : Scopes) (j : Nat) : Bool :=
  let a := x.b.a
  (PB a j '[' && !P a (j + 1) ']' && !P a (j + 1) '.') ||
    (PB a j ',' && (I a (j + 1) || P a (j + 1) ',' || P a (j + 1) '~' || P a (j + 1) '*' ||
      P a (j + 1) '[' || P a (j + 1) '(' || P a (j + 1) '<')) ||
    (P a (j + 1) ']' && decide (j < x.mR.getD j 0))

theorem Base.head_lt {x : Base} (h : x.Ok) {w : Head} {k z : Nat} (hz : x.head w k = some z) :
    z < x.a.size := by
  have : x.close (k + 2) = some z := by
    cases w <;> simp only [Base.head] at hz <;> split at hz <;> first | exact hz | cases hz
  rw [h.close] at this
  simpa using (close_bounds this).2

theorem maxGo_spec (x : Base) (w : Head) (k j m : Nat) (out : Array Nat) (hk : j + k = x.a.size)
    (hm : ∀ v, v < m ↔ ∃ i < j, ∃ z, x.head w i = some z ∧ v < z) (hs : out.size = j)
    (ho : ∀ i < j, ∀ v, v < out.getD i 0 ↔ ∃ k < i, ∃ z, x.head w k = some z ∧ v < z)
    (i : Nat) (hi : i < x.a.size) (v : Nat) :
    v < (maxGo x w k j m out).getD i 0 ↔ ∃ k < i, ∃ z, x.head w k = some z ∧ v < z := by
  induction k generalizing j m out with
  | zero => exact ho i (by omega) v
  | succ k ih =>
    refine ih (j + 1) _ _ (by omega) (fun v => ?_) (by simp [hs]) fun i hi v => ?_
    · constructor
      · intro hv
        split at hv
        · rename_i z hz
          rcases Nat.lt_or_ge v m with h | h
          · obtain ⟨i, hi, h⟩ := (hm v).1 h
            exact ⟨i, by omega, h⟩
          · exact ⟨j, by omega, z, hz, by omega⟩
        · obtain ⟨i, hi, h⟩ := (hm v).1 hv
          exact ⟨i, by omega, h⟩
      · rintro ⟨i, hi, z, hz, hv⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · have := (hm v).2 ⟨i, hi, z, hz, hv⟩
          split <;> omega
        · rw [hz]; simp only; omega
    · rw [getD_push]
      split
      · subst hs; subst i; exact hm v
      · exact ho i (by omega) v

theorem far_spec (x : Base) (w : Head) {i : Nat} (hi : i < x.a.size) (v : Nat) :
    v < (x.far w).getD i 0 ↔ ∃ k < i, ∃ z, x.head w k = some z ∧ v < z :=
  maxGo_spec x w _ 0 0 _ (by simp) (by simp) rfl (by simp) i hi v

theorem getD_set {m : Array Bool} {z i : Nat} (hz : z < m.size) :
    (m.setIfInBounds z true).getD i false = true ↔ m.getD i false = true ∨ i = z := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : z = i
  · subst h; simp [hz]
  · simp [h, Ne.symm h]

theorem groupGo_spec {x : Base} (h : x.Ok) (w : Head) (k j : Nat) (mark out : Array Bool)
    (hk : j + k = x.a.size) (hl : mark.size = x.a.size)
    (hm : ∀ z, mark.getD z false = true ↔ ∃ i < j, x.head w i = some z) (hs : out.size = j)
    (ho : ∀ i < j, out.getD i false = true ↔ ∃ k < i, ∃ z, x.head w k = some z ∧ x.key w i = some z)
    (i : Nat) (hi : i < x.a.size) :
    (groupGo x w k j mark out).getD i false = true ↔
      ∃ k < i, ∃ z, x.head w k = some z ∧ x.key w i = some z := by
  induction k generalizing j mark out with
  | zero => exact ho i (by omega)
  | succ k ih =>
    refine ih (j + 1) _ _ (by omega) ?_ (fun z => ?_) (by simp [hs]) fun i hi => ?_
    · split <;> simp [hl]
    · split
      · rename_i z' hz
        rw [getD_set (by rw [hl]; exact Base.head_lt h hz), hm]
        constructor
        · rintro (⟨i, hi, h⟩ | rfl)
          · exact ⟨i, by omega, h⟩
          · exact ⟨j, by omega, hz⟩
        · rintro ⟨i, hi, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact .inl ⟨i, hi, h⟩
          · exact .inr (Option.some.inj (h.symm.trans hz))
      · rename_i hz
        rw [hm]
        constructor
        · rintro ⟨i, hi, h⟩
          exact ⟨i, by omega, h⟩
        · rintro ⟨i, hi, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact ⟨i, hi, h⟩
          · rw [hz] at h; cases h
    · rw [getD_push]
      split
      · subst hs; subst i
        split
        · rename_i z hz
          rw [hm, hz]
          constructor
          · rintro ⟨i, hi, h⟩; exact ⟨i, hi, z, h, rfl⟩
          · rintro ⟨i, hi, z', h, e⟩; cases e; exact ⟨i, hi, h⟩
        · rename_i hz
          simp [hz]
      · exact ho i (by omega)

theorem group_spec {x : Base} (h : x.Ok) (w : Head) {i : Nat} (hi : i < x.a.size) :
    (x.group w).getD i false = true ↔ ∃ k < i, ∃ z, x.head w k = some z ∧ x.key w i = some z := by
  refine groupGo_spec h w _ 0 _ _ (by simp) (by simp) (fun z => ?_) rfl (by simp) i hi
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  constructor
  · split <;> simp
  · rintro ⟨i, hi, -⟩; omega

theorem stopGo_spec (x : Base) (n : Nat) (i s : Nat) (out : List Nat) (hi : i ≤ n) (hs : s ≤ n)
    (h : ∀ b < n, b < s ↔ ∀ k, i ≤ k → k ≤ b → x.stop k = false)
    (ho : ∀ j, i + j < n → out.getD j 0 ≤ n ∧
      ∀ b < n, b < out.getD j 0 ↔ ∀ k, i + j ≤ k → k ≤ b → x.stop k = false)
    (j : Nat) (hj : j < n) : (stopGo x i s out).getD j 0 ≤ n ∧
      ∀ b < n, b < (stopGo x i s out).getD j 0 ↔ ∀ k, j ≤ k → k ≤ b → x.stop k = false := by
  induction i generalizing s out with
  | zero => simpa [stopGo] using ho j (by omega)
  | succ i ih =>
    have hle : (if x.stop i then i else s) ≤ n := by split <;> omega
    have h' : ∀ b < n, b < (if x.stop i then i else s) ↔
        ∀ k, i ≤ k → k ≤ b → x.stop k = false := by
      intro b hb
      split
      · rename_i hx
        refine ⟨fun h k hk hkb => by omega, fun h => Nat.lt_of_not_le fun hi => ?_⟩
        have := h i (Nat.le_refl _) hi
        simp [this] at hx
      · rename_i hx
        rw [h b hb]
        refine ⟨fun h k hk hkb => ?_, fun h k hk hkb => h k (by omega) hkb⟩
        rcases Nat.lt_or_ge i k with hik | hik
        · exact h k hik hkb
        · have : k = i := by omega
          subst this; simpa using hx
    refine ih _ _ (by omega) hle h' fun j hj => ?_
    cases j with
    | zero => exact ⟨hle, h'⟩
    | succ j => simpa [Nat.add_assoc, Nat.add_comm 1] using ho j (by omega)

theorem stops_spec (x : Base) {j : Nat} (hj : j < x.a.size) :
    (scopes x).stopAt j ≤ x.a.size ∧
      ∀ b < x.a.size, b < (scopes x).stopAt j ↔ ∀ k, j ≤ k → k ≤ b → x.stop k = false := by
  unfold Scopes.stopAt scopes
  simp only [getD_toArray]
  exact stopGo_spec x x.a.size _ _ [] (Nat.le_refl _) (Nat.le_refl _)
    (fun b hb => ⟨fun _ k hk hkb => by omega, fun _ => hb⟩) (by omega) j hj

/-! ## The questions about one position -/

theorem group_eq {x : Base} (h : x.Ok) (w : Head) {i : Nat} (hi : i < x.a.size) {p : Nat → Bool}
    (hp : ∀ k < i, p k = true ↔ ∃ z, x.head w k = some z ∧ x.key w i = some z) :
    (x.group w).getD i false = someFrom p 0 i := by
  rw [Bool.eq_iff_iff, group_spec h w hi, someFrom_iff]
  constructor
  · rintro ⟨k, hk, hz⟩; exact ⟨k, Nat.zero_le _, hk, (hp k hk).2 hz⟩
  · rintro ⟨k, -, hk, hz⟩; exact ⟨k, hk, (hp k hk).1 hz⟩

theorem far_eq {x : Base} (w : Head) {i : Nat} (hi : i < x.a.size) {p : Nat → Bool}
    (hp : ∀ k < i, p k = true ↔ ∃ z, x.head w k = some z ∧ i < z) :
    decide (i < (x.far w).getD i 0) = someFrom p 0 i := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, far_spec x w hi, someFrom_iff]
  constructor
  · rintro ⟨k, hk, hz⟩; exact ⟨k, Nat.zero_le _, hk, (hp k hk).2 hz⟩
  · rintro ⟨k, -, hk, hz⟩; exact ⟨k, hk, (hp k hk).1 hz⟩

theorem any_eq_some {o o' : Option Nat} :
    (o.any fun z => o'.any (· == z)) = true ↔ ∃ z, o = some z ∧ o' = some z := by
  cases o <;> cases o' <;> simp

theorem constant_eq {x : Base} (h : x.Ok) {j : Nat} (hj : j < x.a.size) :
    (scopes x).gC.getD j false = inGroup x.a.toList "const" '(' j := by
  refine group_eq h .constant hj fun k hk => ?_
  simp only [Base.head, Base.key, Option.ite_none_right_eq_some, h.close, At_cons, At_nil,
    fit_word, fit_punct, Bool.and_true, s_const, Bool.and_eq_true, any_eq_some, and_assoc,
    exists_and_left]

theorem declares_eq {x : Base} (h : x.Ok) {j : Nat} (hj : j < x.a.size) :
    (scopes x).gD.getD j false =
      (inGroup x.a.toList "var" '(' j || inGroup x.a.toList "type" '(' j ||
        inGroup x.a.toList "const" '(' j || inGroup x.a.toList "struct" '{' j) := by
  have e : (scopes x).gD.getD j false = someFrom (fun k =>
      ((W x.a k wVar || W x.a k wType || W x.a k wConst) && P x.a (k + 1) '(' ||
        (W x.a k wStruct && P x.a (k + 1) '{')) &&
      ((Models.GoScope.close x.a.toList (k + 2)).any fun z =>
        (Models.GoScope.close x.a.toList j).any (· == z))) 0 j := by
    refine group_eq h .declares hj fun k hk => ?_
    simp only [Base.head, Base.key, Option.ite_none_right_eq_some, h.close, Bool.and_eq_true,
      any_eq_some, and_assoc, exists_and_left]
  rw [e, Bool.eq_iff_iff]
  simp only [inGroup, Bool.or_eq_true, someFrom_iff, At_cons, At_nil, fit_word, fit_punct,
    Bool.and_true, s_const, s_var, s_type, s_struct, Bool.and_eq_true]
  constructor
  · rintro ⟨k, h0, hk, ⟨(hw | hw) | hw, hp⟩ | ⟨hw, hp⟩, hz⟩
    · exact .inl (.inl (.inl ⟨k, h0, hk, ⟨hw, hp⟩, hz⟩))
    · exact .inl (.inl (.inr ⟨k, h0, hk, ⟨hw, hp⟩, hz⟩))
    · exact .inl (.inr ⟨k, h0, hk, ⟨hw, hp⟩, hz⟩)
    · exact .inr ⟨k, h0, hk, ⟨hw, hp⟩, hz⟩
  · rintro (((⟨k, h0, hk, ⟨hw, hp⟩, hz⟩ | ⟨k, h0, hk, ⟨hw, hp⟩, hz⟩) | ⟨k, h0, hk, ⟨hw, hp⟩, hz⟩) |
      ⟨k, h0, hk, ⟨hw, hp⟩, hz⟩)
    · exact ⟨k, h0, hk, .inl ⟨.inl (.inl hw), hp⟩, hz⟩
    · exact ⟨k, h0, hk, .inl ⟨.inl (.inr hw), hp⟩, hz⟩
    · exact ⟨k, h0, hk, .inl ⟨.inr hw, hp⟩, hz⟩
    · exact ⟨k, h0, hk, .inr ⟨hw, hp⟩, hz⟩

theorem reads_eq {x : Base} (h : x.Ok) {j : Nat} (hj : j < x.a.size) :
    (scopes x).reads j = reads x.a.toList j := by
  simp only [Scopes.reads, reads, constant_eq h hj, After_punct, After_ident, selectedF_eq,
    touchesF_eq, isHeaderF_eq, At_cons, At_nil, fit_punct, Bool.and_true]
  rfl

theorem declared_eq {x : Base} (h : x.Ok) {n : Nat} (hn : n < x.a.size) :
    (scopes x).declared n = declared x.a.toList n := by
  have e1 : (scopes x).gR.getD n false = someFrom (fun j =>
      At x.a.toList j [.word "func", .punct '('] && outside x.a.toList j &&
        Models.GoScope.close x.a.toList (j + 2) == some (n - 1)) 0 n := by
    refine group_eq h .receiver hn fun k hk => ?_
    simp only [Base.head, Base.key, Option.ite_none_right_eq_some, h.close, h.out k (by omega),
      At_cons, At_nil, fit_word, fit_punct, Bool.and_true, s_func, Bool.and_eq_true, beq_iff_eq,
      and_assoc]
    constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨n - 1, a, b, c, d, rfl⟩
    · rintro ⟨z, a, b, c, d, e⟩; cases e; exact ⟨a, b, c, d⟩
  have e2 : decide (n < (scopes x).mI.getD n 0) = someFrom (fun j =>
      At x.a.toList j [.word "interface", .punct '{'] &&
        (Models.GoScope.close x.a.toList (j + 2)).any (n < ·)) 0 n := by
    refine far_eq .iface hn fun k hk => ?_
    simp only [Base.head, Option.ite_none_right_eq_some, h.close, At_cons, At_nil, fit_word,
      fit_punct, Bool.and_true, s_interface, Bool.and_eq_true, Option.any_eq_true, and_assoc,
      exists_and_left, decide_eq_true_eq]
  simp only [Scopes.declared, declared, e1, e2, After_word, After_punct, s_func]
  rfl

theorem mayDeclare_eq {x : Base} (h : x.Ok) {j : Nat} (hj : j < x.a.size) :
    (scopes x).mayDeclare j = mayDeclare x.a.toList j := by
  simp only [Scopes.mayDeclare, mayDeclare, declares_eq h hj, After_punct, After_word, s_var,
    s_type, s_const, Bool.or_assoc]
  rfl

theorem mayBeParameter_eq {x : Base} (h : x.Ok) {j : Nat} (hj : j < x.a.size) :
    (scopes x).mayBeParameter j = mayBeParameter x.a.toList j := by
  have e : decide (j < (scopes x).mR.getD j 0) = someFrom (fun k =>
      At x.a.toList k [.word "func", .punct '('] && outside x.a.toList k &&
        (Models.GoScope.close x.a.toList (k + 2)).any (j < ·)) 0 j := by
    refine far_eq .receiver hj fun k hk => ?_
    simp only [Base.head, Option.ite_none_right_eq_some, h.close, h.out k (by omega), At_cons,
      At_nil, fit_word, fit_punct, Bool.and_true, s_func, Bool.and_eq_true, Option.any_eq_true,
      and_assoc, exists_and_left, decide_eq_true_eq]
  simp only [Scopes.mayBeParameter, mayBeParameter, ofReceiver, e, After_punct, At_cons, At_nil,
    fit_punct, fit_ident, Bool.and_true]
  rfl

theorem local_iff {x : Base} (h : x.Ok) {j : Nat} (hj : j < x.a.size) : (scopes x).local j = true ↔
    (0 < j ∧ W x.a (j - 1) wType = true ∧ outside x.a.toList (j - 1) = false) ∨
      ∃ k < j, ∃ z, W x.a k wType = true ∧ P x.a (k + 1) '(' = true ∧ outside x.a.toList k = false ∧
        Models.GoScope.close x.a.toList (k + 2) = some z ∧ j < z := by
  have e : j < (scopes x).mT.getD j 0 ↔ _ := far_spec x .localType hj j
  simp only [Scopes.local, Bool.or_eq_true, decide_eq_true_eq, e]
  change (WB x.a j wType && !x.out (j - 1)) = true ∨ _ ↔ _
  rw [h.out (j - 1) (by omega)]
  simp only [WB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc]
  refine or_congr Iff.rfl (exists_congr fun k => and_congr_right fun hk => exists_congr fun z => ?_)
  simp only [Base.head, Option.ite_none_right_eq_some, h.close, h.out k (by omega),
    Bool.and_eq_true, Bool.not_eq_true', and_assoc]

end GoGrpcServer
