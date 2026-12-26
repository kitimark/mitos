module

public import Plugins.GoGrpcServer.Names
public import Std.Data.HashMap

@[expose] public section

/-!
# The settings of a variable

`slotGo` goes through the file once and keeps, for each name, the settings that still hold.
`held_iff` says that these are the settings that the model finds.
-/

namespace GoGrpcServer

open Models.GoLex Models.GoPattern Models.GoScope Models.GoGrpcServer
open Shared.Go (close_bounds)

/-- A variable has the type at `type` from `lo` to below `hi`, while its uses only read it. -/
structure Setting where
  type : Nat
  lo : Nat
  hi : Nat

/-- What the name at `v` is set to there. -/
def Names.setting (x : Names) (v : Nat) : Option Setting :=
  let a := x.s.b.a
  if P a (v + 1) ':' then
    if P a (v + 2) '=' &&
        !(WB a v wIf || WB a v wFor || WB a v wSwitch || PB a v ',') then
      match x.literal (v + 3) with
      | some (t, z) =>
        if I a (z + 1) then (x.s.b.close (z + 1)).map fun w => ⟨t, z + 1, w⟩ else none
      | none => none
    else none
  else if decide (2 ≤ v) && W a (v - 2) wFunc && P a (v - 1) '(' && x.s.b.out (v - 2) then
    let t := if P a (v + 1) '*' then v + 2 else v + 1
    if I a t && P a (t + 1) ')' && I a (t + 2) && P a (t + 3) '(' then
      some ⟨t, v + 1, x.s.stopAt v⟩
    else none
  else none

/-- The only type among the settings that hold at `p`, and `found`. -/
def onlyGo (p : Nat) : List Setting → Option Nat → Option Nat
  | [], found => found
  | s :: l, found =>
    if decide (s.lo ≤ p) && decide (p < s.hi) then
      match found with
      | none => onlyGo p l (some s.type)
      | some t => if t == s.type then onlyGo p l found else none
    else onlyGo p l found

/-- `l` without the settings at its front that end by `p`. -/
def frontGo (p : Nat) : List Setting → List Setting
  | [] => []
  | s :: l => if p < s.hi then s :: l else frontGo p l

/-- `l` without the settings that end by `p` and come before a second one that does not. Two that
hold are enough to know that no type is the only one, so no setting is read again and again. -/
def liveGo (p : Nat) (l : List Setting) : List Setting :=
  match frontGo p l with
  | [] => []
  | s :: l => s :: frontGo p l

/-- `m` with the settings of `l`, each at its name. -/
def startGo : List (List Char × Setting) → Std.HashMap (List Char) (List Setting) →
    Std.HashMap (List Char) (List Setting)
  | [], m => m
  | (y, s) :: l, m => startGo l (m.insert y (s :: m.getD y []))

/-- For each position the type that its variable has there, when it is a last argument. `m` has the
settings that started and that every use since then only reads, and `later` those that start at a
position ahead. -/
def slotGo (x : Names) : Nat → Nat → Array (List (List Char × Setting)) →
    Std.HashMap (List Char) (List Setting) → Array (Option Nat) → Array (Option Nat)
  | 0, _, _, _, out => out
  | k + 1, j, later, m, out =>
    let m := startGo (later.getD j []) m
    match x.s.b.a[j]? with
    | none => slotGo x k (j + 1) later m (out.push none)
    | some t =>
      if t.kind == .ident then
        let later := match x.setting j with
          | some s => later.setIfInBounds s.lo ((t.text, s) :: later.getD s.lo [])
          | none => later
        match m.getD t.text [] with
        | [] => slotGo x k (j + 1) later m (out.push none)
        | l =>
          let last := isLastF x.s.b.a j
          let l := if last then liveGo j l else l
          let v := if last then onlyGo j l none else none
          slotGo x k (j + 1) later (m.insert t.text (if x.s.reads j then l else [])) (out.push v)
      else slotGo x k (j + 1) later m (out.push none)

/-- The token at `k` is the identifier `y`. -/
def Named (a : Array Token) (k : Nat) (y : List Char) : Prop :=
  ∃ u, a[k]? = some u ∧ u.kind = .ident ∧ u.text = y

theorem Named.lt {a : Array Token} {k : Nat} {y : List Char} (h : Named a k y) : k < a.size := by
  obtain ⟨u, hu, -⟩ := h
  exact (Array.getElem?_eq_some_iff.1 hu).1

theorem Named.text {a : Array Token} {k : Nat} {y : List Char} {t : Token} (h : Named a k y)
    (ht : a[k]? = some t) : t.kind = .ident ∧ t.text = y := by
  obtain ⟨u, hu, h⟩ := h
  rw [ht] at hu; cases hu; exact h

theorem same_named {x : Base} (h : x.Ok) {i j : Nat} {t : Token} (ht : x.a[i]? = some t)
    (hk : t.kind = .ident) : same x.a.toList i j = true ↔ Named x.a j t.text := by
  rw [same_iff]
  constructor
  · rintro ⟨t', u, ht', hu, hk', he⟩
    rw [ht] at ht'; cases ht'
    exact ⟨u, hu, h.ident ht hu hk he, he.symm⟩
  · rintro ⟨u, hu, -, he⟩
    exact ⟨t, u, ht, hu, hk, he.symm⟩

theorem literal_eq {x : Base} (h : x.Ok) (p t z : Nat) : literal x.a.toList p t = some z ↔
    (names (scopes x)).literal p = some (t, z) := by
  have e : At x.a.toList p [.punct '&'] = P x.a p '&' := by
    rw [At_cons, At_nil, fit_punct, Bool.and_true]
  unfold literal Names.literal
  dsimp only [s_names, b_scopes]
  rw [e]
  generalize (if P x.a p '&' = true then p + 1 else p) = b
  simp only [At_cons, At_nil, Bool.and_true, fit_punct, fit_ident,
    imported_eq h, ofPackage_eq h, h.close, touchesF_eq]
  by_cases hb : I x.a b = true
  · by_cases h1 : P x.a (b + 1) '{' = true
    · have h2 : P x.a (b + 1) '.' = false := by
        unfold P at h1 ⊢
        cases hx : x.a[b + 1]? with
        | none => rfl
        | some u =>
          simp only [hx, Bool.and_eq_true, beq_iff_eq] at h1
          simp [h1]
      simp only [hb, h1, h2, ite_true, Bool.false_and, Bool.and_false, Bool.or_false,
        Option.ite_none_right_eq_some, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true,
        beq_iff_eq]
      constructor
      · rintro ⟨⟨⟨⟨rfl, h3⟩, -⟩, h4⟩, h5⟩
        exact ⟨⟨h4, h3⟩, z, h5, rfl, rfl⟩
      · rintro ⟨⟨h4, h3⟩, z', h5, rfl, rfl⟩
        exact ⟨⟨⟨⟨rfl, h3⟩, hb, h1⟩, h4⟩, h5⟩
    · simp only [Bool.not_eq_true] at h1
      simp only [hb, h1, ite_true, Bool.false_eq_true, ite_false, Bool.true_and,
        Option.ite_none_right_eq_some, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true,
        beq_iff_eq, Bool.or_eq_true]
      constructor
      · rintro ⟨⟨⟨⟨rfl, -⟩ | ⟨⟨rfl, h2⟩, h3⟩, h4, h5⟩, h6⟩, h7⟩
        · rw [h1] at h5; cases h5
        · exact ⟨⟨⟨⟨⟨h2, h4⟩, h5⟩, h6⟩, h3⟩, z, h7, rfl, rfl⟩
      · rintro ⟨⟨⟨⟨⟨h2, h4⟩, h5⟩, h6⟩, h3⟩, z', h7, rfl, rfl⟩
        exact ⟨⟨⟨.inr ⟨⟨rfl, h2⟩, h3⟩, h4, h5⟩, h6⟩, h7⟩
  · simp only [Bool.not_eq_true] at hb
    simp only [hb, Bool.false_eq_true, ite_false, Bool.false_and, Bool.and_false, Bool.or_false,
      Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, reduceCtorEq, iff_false]
    rintro ⟨⟨⟨⟨rfl, -⟩, h4, -⟩, -⟩, -⟩
    rw [hb] at h4; cases h4

theorem literal_bounds {x : Base} {p t z : Nat} (hl : literal x.a.toList p t = some z) :
    p ≤ t ∧ t + 2 ≤ z ∧ z < x.a.size ∧ I x.a t = true := by
  unfold literal at hl
  simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, At_cons,
    fit_ident] at hl
  obtain ⟨⟨⟨ht, hi, -⟩, -⟩, hz⟩ := hl
  have := close_bounds hz
  rw [Array.length_toList] at this
  refine ⟨?_, this.1, this.2, hi⟩
  rcases ht with ⟨rfl, -⟩ | ⟨⟨rfl, -⟩, -⟩ <;> split <;> omega

theorem inBody_iff {x : Base} (h : x.Ok) {v b : Nat} (hv : v < x.a.size) (hb : b < x.a.size) :
    inBody x.a.toList v b = true ↔ b < (scopes x).stopAt v := by
  rw [(stops_spec x hv).2 b hb]
  unfold inBody
  rw [allFrom_iff]
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  rw [Nat.lt_succ_iff]
  refine forall_congr' fun hk => ?_
  simp only [Base.stop, h.out k (by omega), At_cons, At_nil, After_punct, fit_word, Bool.and_true,
    s_func, Bool.not_eq_true']
  rfl

theorem setting_iff {x : Base} (h : x.Ok) {a v t : Nat} (hv : v < a) (ha : a < x.a.size) :
    (setTo x.a.toList a a v t || receives x.a.toList a a v t) = true ↔
      same x.a.toList a v = true ∧ ∃ s, (names (scopes x)).setting v = some s ∧ s.type = t ∧
        s.lo ≤ a ∧ a < s.hi ∧ kept x.a.toList a s.lo a = true := by
  unfold setTo receives Names.setting
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, At_cons, At_nil, fit_punct,
    fit_word, fit_ident, s_func, Bool.and_true, Bool.not_eq_true', Option.any_eq_true, inHeader,
    After_word, After_punct, s_if, s_for, s_switch, s_names, b_scopes, h.close,
    inBody_iff h (Nat.lt_trans hv ha) ha, beq_iff_eq]
  by_cases hc : P x.a (v + 1) ':' = true
  · have hi := P_not_I hc
    have hs := P_ne (d := '*') hc (by decide)
    simp only [hc, hs, ite_true, Bool.false_eq_true, and_false, or_false]
    constructor
    · rintro (⟨⟨⟨hsame, -, h2⟩, h3⟩, z, hz, ⟨⟨hza, h4⟩, w, hw, haw⟩, hkept⟩ |
        ⟨⟨⟨⟨-, ht⟩, h4, -⟩, -⟩, -⟩)
      · refine ⟨hsame, ⟨t, z + 1, w⟩, ?_, rfl, hza, haw, hkept⟩
        rw [ite_eq_left ⟨h2, h3⟩, (literal_eq h _ _ _).1 hz]
        simp only [h4, ite_true, hw, Option.map_some]
      · rcases ht with rfl
        rw [hi] at h4; cases h4
    · rintro ⟨hsame, s, hset, rfl, hlo, hhi, hkept⟩
      rw [Option.ite_none_right_eq_some] at hset
      obtain ⟨⟨h2, h3⟩, hset⟩ := hset
      split at hset
      · rename_i t z hl
        rw [Option.ite_none_right_eq_some] at hset
        obtain ⟨h4, hset⟩ := hset
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hset
        exact .inl ⟨⟨⟨hsame, trivial, h2⟩, h3⟩, z, (literal_eq h _ _ _).2 hl,
          ⟨⟨hlo, h4⟩, w, hw, hhi⟩, hkept⟩
      · cases hset
  · simp only [hc, Bool.false_eq_true, ite_false, false_and, and_false, false_or]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨h2, hsame⟩, h3, h4⟩, h5⟩, ht⟩, h6, h7, h8, h9⟩, hkept⟩, hb⟩
      refine ⟨hsame, ⟨t, v + 1, (scopes x).stopAt v⟩, ?_, rfl, hv, hb, hkept⟩
      have e1 : v - 2 + 1 = v - 1 := by omega
      rw [e1] at h4
      rw [h.out _ (by omega), ite_eq_left ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩]
      rcases ht with rfl | ⟨rfl, hs⟩
      · have : P x.a (v + 1) '*' = false := by
          cases hs : P x.a (v + 1) '*' with
          | false => rfl
          | true => rw [P_not_I hs] at h6; cases h6
        simp only [this, Bool.false_eq_true, ite_false]
        rw [ite_eq_left ⟨⟨⟨h6, h7⟩, h8⟩, h9⟩]
      · simp only [hs, ite_true]
        rw [ite_eq_left ⟨⟨⟨h6, h7⟩, h8⟩, h9⟩]
    · rintro ⟨hsame, s, hset, rfl, hlo, hhi, hkept⟩
      rw [Option.ite_none_right_eq_some] at hset
      obtain ⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, hset⟩ := hset
      rw [h.out _ (by omega)] at h5
      have e1 : v - 1 = v - 2 + 1 := by omega
      rw [e1] at h4
      rw [Option.ite_none_right_eq_some] at hset
      obtain ⟨⟨⟨⟨h6, h7⟩, h8⟩, h9⟩, hset⟩ := hset
      cases hset
      refine ⟨⟨⟨⟨⟨⟨⟨h2, hsame⟩, h3, h4⟩, h5⟩, ?_⟩, h6, h7, h8, h9⟩, hkept⟩, hhi⟩
      by_cases hs : P x.a (v + 1) '*' = true
      · simp [hs]
      · simp [hs]

theorem setting_later {x : Base} (h : x.Ok) {v : Nat} {s : Setting}
    (hs : (names (scopes x)).setting v = some s) :
    v < s.lo := by
  unfold Names.setting at hs
  dsimp only at hs
  split at hs
  · rw [Option.ite_none_right_eq_some] at hs
    replace hs := hs.2
    split at hs
    · rename_i t z hl
      have := literal_bounds ((literal_eq h _ _ _).2 hl)
      rw [Option.ite_none_right_eq_some] at hs
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 hs.2
      simp only
      omega
    · cases hs
  · rw [Option.ite_none_right_eq_some] at hs
    replace hs := hs.2
    simp only [Option.ite_none_right_eq_some] at hs
    cases hs.2
    exact Nat.lt_succ_self v

/-! ## The settings that hold -/

theorem mem_frontGo {p : Nat} {l : List Setting} {s : Setting} (hs : p < s.hi) :
    s ∈ frontGo p l ↔ s ∈ l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold frontGo
    split
    · rfl
    · rename_i hp
      rw [ih, List.mem_cons]
      exact ⟨.inr, fun h => h.resolve_left fun h => hp (h ▸ hs)⟩

theorem mem_liveGo {p : Nat} {l : List Setting} {s : Setting} (hs : p < s.hi) :
    s ∈ liveGo p l ↔ s ∈ l := by
  rw [← mem_frontGo (l := l) hs, liveGo]
  cases frontGo p l with
  | nil => rfl
  | cons a l => rw [List.mem_cons, List.mem_cons, mem_frontGo hs]

theorem mem_startGo {l : List (List Char × Setting)}
    {m : Std.HashMap (List Char) (List Setting)} {y : List Char} {s : Setting} :
    s ∈ (startGo l m).getD y [] ↔ s ∈ m.getD y [] ∨ (y, s) ∈ l := by
  induction l generalizing m with
  | nil => simp [startGo]
  | cons a l ih =>
    obtain ⟨y', s'⟩ := a
    rw [startGo, ih, Std.HashMap.getD_insert, List.mem_cons, Prod.mk.injEq]
    by_cases e : y' = y
    · subst e
      simp only [beq_self_eq_true, ite_true, List.mem_cons, true_and]
      rw [or_assoc, or_left_comm]
    · simp only [beq_eq_false_iff_ne.2 e, Bool.false_eq_true, ite_false, Ne.symm e, false_and,
        false_or]

theorem onlyGo_some {p t t' : Nat} {l : List Setting} :
    onlyGo p l (some t') = some t ↔ t' = t ∧ ∀ s ∈ l, s.lo ≤ p → p < s.hi → s.type = t := by
  induction l with
  | nil => simp [onlyGo]
  | cons a l ih =>
    unfold onlyGo
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.forall_mem_cons]
    split
    · rename_i hp
      split
      · rename_i e
        subst e
        rw [ih]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ _ => h1, h2⟩
        · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
      · rename_i e
        constructor
        · intro h; cases h
        · rintro ⟨rfl, h1, -⟩; exact absurd (h1 hp.1 hp.2).symm e
    · rename_i hp
      rw [ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 h4 => absurd ⟨h3, h4⟩ hp, h2⟩
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩

theorem onlyGo_none {p t : Nat} {l : List Setting} :
    onlyGo p l none = some t ↔ (∃ s ∈ l, s.lo ≤ p ∧ p < s.hi ∧ s.type = t) ∧
      ∀ s ∈ l, s.lo ≤ p → p < s.hi → s.type = t := by
  induction l with
  | nil => simp [onlyGo]
  | cons a l ih =>
    unfold onlyGo
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp,
      exists_eq_or_imp]
    split
    · rename_i hp
      rw [onlyGo_some]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨.inl ⟨hp.1, hp.2, h1⟩, fun _ _ => h1, h2⟩
      · rintro ⟨-, h1, h2⟩; exact ⟨h1 hp.1 hp.2, h2⟩
    · rename_i hp
      rw [ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨.inr h1, fun h3 h4 => absurd ⟨h3, h4⟩ hp, h2⟩
      · rintro ⟨⟨h3, h4, -⟩ | h1, -, h2⟩
        · exact absurd ⟨h3, h4⟩ hp
        · exact ⟨h1, h2⟩

/-- `s` is a setting of the name `y` before `j` which every use up to `j` only reads. -/
def Held (x : Base) (j : Nat) (y : List Char) (s : Setting) : Prop :=
  ∃ v < j, Named x.a v y ∧ (names (scopes x)).setting v = some s ∧
    ∀ k, s.lo ≤ k → k < j → Named x.a k y → (scopes x).reads k = true

theorem held_succ {x : Base} (h : x.Ok) {j : Nat} {y : List Char} {s : Setting}
    (hn : Named x.a j y) : Held x (j + 1) y s ↔
      (Held x j y s ∨ (names (scopes x)).setting j = some s) ∧
      (s.lo ≤ j → (scopes x).reads j = true) := by
  constructor
  · rintro ⟨v, hv, h1, h2, h3⟩
    refine ⟨?_, fun hl => h3 j hl (Nat.lt_succ_self j) hn⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · exact .inl ⟨v, hv, h1, h2, fun k hk hkj => h3 k hk (by omega)⟩
    · exact .inr h2
  · rintro ⟨⟨v, hv, h1, h2, h3⟩ | h2, h4⟩
    · refine ⟨v, by omega, h1, h2, fun k hk hkj hky => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hkj with hkj | rfl
      · exact h3 k hk hkj hky
      · exact h4 hk
    · have := setting_later h h2
      exact ⟨j, by omega, hn, h2, fun k hk hkj => by omega⟩

theorem held_other {x : Base} {j : Nat} {y : List Char} {s : Setting} (hn : ¬ Named x.a j y) :
    Held x (j + 1) y s ↔ Held x j y s := by
  constructor
  · rintro ⟨v, hv, h1, h2, h3⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · exact ⟨v, hv, h1, h2, fun k hk hkj => h3 k hk (by omega)⟩
    · exact absurd h1 hn
  · rintro ⟨v, hv, h1, h2, h3⟩
    refine ⟨v, by omega, h1, h2, fun k hk hkj hky => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hkj with hkj | rfl
    · exact h3 k hk hkj hky
    · exact absurd hky hn

/-- The type of every setting that holds at `j` is `t`, and one does. -/
def Only (x : Base) (j t : Nat) : Prop :=
  isLastF x.a j = true ∧ ∃ y, Named x.a j y ∧
    (∃ s, Held x j y s ∧ s.lo ≤ j ∧ j < s.hi ∧ s.type = t) ∧
      ∀ s, Held x j y s → s.lo ≤ j → j < s.hi → s.type = t

/-- `later` has the settings of names before `j` that start ahead of it. -/
def Later (x : Base) (j : Nat) (later : Array (List (List Char × Setting))) : Prop :=
  ∀ i, j ≤ i → i < x.a.size → ∀ y s, (y, s) ∈ later.getD i [] ↔
    ∃ v < j, Named x.a v y ∧ (names (scopes x)).setting v = some s ∧ s.lo = i

theorem later_succ {x : Base} {j : Nat} {later : Array (List (List Char × Setting))}
    (hj : j < x.a.size) (hs : later.size = x.a.size) (hl : Later x j later) {y : List Char}
    (hn : Named x.a j y) :
    Later x (j + 1) (match (names (scopes x)).setting j with
      | some s => later.setIfInBounds s.lo ((y, s) :: later.getD s.lo [])
      | none => later) := by
  intro i hi hin y' s'
  have split' : (∃ v < j + 1, Named x.a v y' ∧ (names (scopes x)).setting v = some s' ∧ s'.lo = i) ↔
      (∃ v < j, Named x.a v y' ∧ (names (scopes x)).setting v = some s' ∧ s'.lo = i) ∨
        (y' = y ∧ (names (scopes x)).setting j = some s' ∧ s'.lo = i) := by
    constructor
    · rintro ⟨v, hv, h1, r⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
      · exact .inl ⟨v, hv, h1, r⟩
      · obtain ⟨u, hu, hk, rfl⟩ := hn
        exact .inr ⟨(h1.text hu).2.symm, r⟩
    · rintro (⟨v, hv, r⟩ | ⟨rfl, r⟩)
      · exact ⟨v, by omega, r⟩
      · exact ⟨j, by omega, hn, r⟩
  rw [split', ← hl i (by omega) hin y' s']
  cases (names (scopes x)).setting j with
  | none => simp
  | some s =>
    simp only [Option.some.injEq]
    by_cases e : s.lo = i
    · subst e
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, hs, hin, ite_true,
        Option.getD_some, List.mem_cons, Prod.mk.injEq]
      rw [or_comm]
      exact or_congr Iff.rfl (and_congr_right fun _ =>
        ⟨fun h => ⟨h.symm, by rw [h]⟩, fun h => h.1.symm⟩)
    · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, e, ite_false]
      refine ⟨.inl, fun h => h.resolve_right ?_⟩
      rintro ⟨-, rfl, h⟩
      exact e h

theorem later_other {x : Base} {j : Nat} {later : Array (List (List Char × Setting))}
    (hl : Later x j later) (hn : ∀ y, ¬ Named x.a j y) : Later x (j + 1) later := by
  intro i hi hin y s
  rw [hl i (by omega) hin y s]
  constructor
  · rintro ⟨v, hv, r⟩; exact ⟨v, by omega, r⟩
  · rintro ⟨v, hv, h1, r⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · exact ⟨v, hv, h1, r⟩
    · exact absurd h1 (hn y)

theorem slotGo_spec {x : Base} (h : x.Ok) (k j : Nat)
    (later : Array (List (List Char × Setting))) (m : Std.HashMap (List Char) (List Setting))
    (out : Array (Option Nat)) (hk : j + k = x.a.size) (hz : later.size = x.a.size)
    (hl : Later x j later)
    (hm : ∀ y s, j < s.hi → (s ∈ m.getD y [] ↔ Held x j y s ∧ s.lo < j)) (hs : out.size = j)
    (ho : ∀ i < j, ∀ t, out.getD i none = some t ↔ Only x i t) (i : Nat) (hi : i < x.a.size)
    (t : Nat) :
    (slotGo (names (scopes x)) k j later m out).getD i none = some t ↔ Only x i t := by
  induction k generalizing j later m out with
  | zero => exact ho i (by omega) t
  | succ k ih =>
    have hj : j < x.a.size := by omega
    have push : ∀ v, (∀ t, v = some t ↔ Only x j t) →
        ∀ i < j + 1, ∀ t, (out.push v).getD i none = some t ↔ Only x i t := by
      intro v hv i hi t
      rw [getD_push]
      split
      · subst hs; subst i; exact hv t
      · exact ho i (by omega) t
    have hm' : ∀ y s, j < s.hi →
        (s ∈ (startGo (later.getD j []) m).getD y [] ↔ Held x j y s ∧ s.lo ≤ j) := by
      intro y s hh
      rw [mem_startGo, hm y s hh, hl j (Nat.le_refl _) hj]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨v, hv, h1, h2, h3⟩)
        · exact ⟨h1, by omega⟩
        · exact ⟨⟨v, hv, h1, h2, fun k hk hkj => by omega⟩, by omega⟩
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_eq_of_le h2 with h2 | h2
        · exact .inl ⟨h1, h2⟩
        · obtain ⟨v, hv, h3, h4, -⟩ := h1
          exact .inr ⟨v, hv, h3, h4, h2⟩
    rw [slotGo]
    generalize startGo (later.getD j []) m = m' at hm' ⊢
    simp only [s_names, b_scopes, Array.getElem?_eq_getElem hj]
    by_cases hid : x.a[j].kind = .ident
    · have hn : Named x.a j x.a[j].text := ⟨_, Array.getElem?_eq_getElem hj, hid, rfl⟩
      have hy : ∀ y, Named x.a j y → y = x.a[j].text := fun y hy =>
        (hy.text (Array.getElem?_eq_getElem hj)).2.symm
      have hl' := later_succ hj hz hl hn
      have hz' : (match (names (scopes x)).setting j with
          | some s => later.setIfInBounds s.lo ((x.a[j].text, s) :: later.getD s.lo [])
          | none => later).size = x.a.size := by
        cases (names (scopes x)).setting j <;> simp [hz]
      have step : ∀ s, Held x (j + 1) x.a[j].text s ∧ s.lo < j + 1 ↔
          (Held x j x.a[j].text s ∧ s.lo ≤ j) ∧ (scopes x).reads j = true := by
        intro s
        rw [held_succ h hn]
        constructor
        · rintro ⟨⟨h1 | h1, h2⟩, h3⟩
          · exact ⟨⟨h1, by omega⟩, h2 (by omega)⟩
          · have := setting_later h h1
            omega
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨.inl h1, fun _ => h3⟩, by omega⟩
      have other : ∀ y, y ≠ x.a[j].text → ∀ s, j + 1 < s.hi →
          (s ∈ m'.getD y [] ↔ Held x (j + 1) y s ∧ s.lo < j + 1) := by
        intro y e s hs
        rw [held_other fun h => e (hy y h), hm' y s (by omega), Nat.lt_succ_iff]
      simp only [hid, beq_self_eq_true, ite_true]
      split
      · rename_i h1
        refine ih (j + 1) _ _ _ (by omega) hz' hl' (fun y s hs => ?_) (by simp [hs])
          (push _ fun t => ?_)
        · by_cases e : y = x.a[j].text
          · subst e
            rw [step, ← hm' _ _ (by omega), h1]
            simp
          · exact other y e s hs
        · constructor
          · intro h; cases h
          · rintro ⟨-, y, h3, ⟨s, h4, h5, h6, -⟩, -⟩
            cases hy y h3
            have := (hm' _ _ h6).2 ⟨h4, h5⟩
            rw [h1] at this
            cases this
      · refine ih (j + 1) _ _ _ (by omega) hz' hl' (fun y s hs => ?_) (by simp [hs])
          (push _ fun t => ?_)
        · rw [Std.HashMap.getD_insert]
          by_cases e : y = x.a[j].text
          · subst e
            simp only [beq_self_eq_true, ite_true]
            rw [step, ← hm' _ _ (by omega)]
            have e1 : s ∈ (if isLastF x.a j = true then
                liveGo j (m'.getD x.a[j].text []) else m'.getD x.a[j].text []) ↔
                s ∈ m'.getD x.a[j].text [] := by
              split
              · exact mem_liveGo (by omega)
              · rfl
            by_cases hr : (scopes x).reads j = true
            · simp only [hr, ite_true, and_true]
              exact e1
            · simp only [hr, Bool.false_eq_true, ite_false, and_false, List.not_mem_nil]
          · rw [ite_eq_right (by simpa using fun h => e h.symm)]
            exact other y e s hs
        · unfold Only
          by_cases hl : isLastF x.a j = true
          · simp only [hl, ite_true, onlyGo_none, true_and]
            constructor
            · rintro ⟨⟨s, h1, h3, h2, h4⟩, h5⟩
              refine ⟨_, hn, ⟨s, ((hm' _ _ h2).1 ((mem_liveGo h2).1 h1)).1, h3, h2, h4⟩,
                fun s h1 h2 h3 => ?_⟩
              exact h5 s ((mem_liveGo h3).2 ((hm' _ _ h3).2 ⟨h1, h2⟩)) h2 h3
            · rintro ⟨y, h0, ⟨s, h1, h2, h3, h4⟩, h5⟩
              cases hy y h0
              refine ⟨⟨s, (mem_liveGo h3).2 ((hm' _ _ h3).2 ⟨h1, h2⟩), h2, h3, h4⟩,
                fun s h1 h2 h3 => ?_⟩
              exact h5 s ((hm' _ _ h3).1 ((mem_liveGo h3).1 h1)).1 h2 h3
          · simp [hl]
    · simp only [beq_eq_false_iff_ne.2 hid, Bool.false_eq_true, ite_false]
      have hn : ∀ y, ¬ Named x.a j y := fun y hy =>
        hid (hy.text (Array.getElem?_eq_getElem hj)).1
      refine ih (j + 1) _ _ _ (by omega) hz (later_other hl hn) (fun y s hs => ?_) (by simp [hs])
        (push _ fun t => ?_)
      · rw [held_other (hn y), hm' y s (by omega), Nat.lt_succ_iff]
      · constructor
        · intro h; cases h
        · rintro ⟨-, y, hy, -⟩; exact absurd hy (hn y)

/-- What `handles` asks of a variable. -/
theorem held_iff {x : Base} (h : x.Ok) {a t : Nat} (ha : a < x.a.size) :
    (∃ y, Named x.a a y ∧ ∃ s, Held x a y s ∧ s.lo ≤ a ∧ a < s.hi ∧ s.type = t) ↔
      someFrom (fun v => setTo x.a.toList a a v t || receives x.a.toList a a v t) 0 a = true := by
  have key : ∀ {y v s}, Named x.a a y → (kept x.a.toList a s a = true ↔
      ∀ k, s ≤ k → k < a → Named x.a k y → (scopes x).reads k = true) ∧
      (same x.a.toList a v = true ↔ Named x.a v y) := by
    intro y v s hy
    obtain ⟨u, hu, hk, rfl⟩ := hy
    refine ⟨?_, same_named h hu hk⟩
    unfold kept
    rw [allFrom_iff]
    refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun hka => ?_
    rw [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, same_named h hu hk,
      reads_eq h (by omega)]
    exact ⟨fun h1 h2 => h1.resolve_left fun h3 => h3 h2,
      fun h1 => (Classical.em _).elim (fun h2 => .inr (h1 h2)) .inl⟩
  rw [someFrom_iff]
  constructor
  · rintro ⟨y, hy, s, ⟨v, hv, h1, h2, h3⟩, h4, h5, rfl⟩
    exact ⟨v, Nat.zero_le _, hv, (setting_iff h hv ha).2
      ⟨(key (s := 0) hy).2.2 h1, s, h2, rfl, h4, h5,
      (key (v := 0) hy).1.2 h3⟩⟩
  · rintro ⟨v, -, hv, hs⟩
    obtain ⟨h1, s, h2, rfl, h4, h5, h6⟩ := (setting_iff h hv ha).1 hs
    obtain ⟨u, w, hu, hw, hk, he⟩ := same_iff.1 h1
    have hy : Named x.a a u.text := ⟨u, hu, hk, rfl⟩
    exact ⟨_, hy, s, ⟨v, hv, (key (s := 0) hy).2.1 h1, h2, (key (v := 0) hy).1.1 h6⟩, h4, h5, rfl⟩

end GoGrpcServer
