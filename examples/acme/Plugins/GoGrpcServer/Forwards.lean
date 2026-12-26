module

public import Plugins.GoGrpcServer.Settings

@[expose] public section

/-!
# Parameters that are passed on

`goodGo` and `fwdGo` find the parameters that a `RegisterService` method passes on. `flow` puts them
beside the settings.
-/

namespace GoGrpcServer

open Models.GoLex Models.GoPattern Models.GoScope Models.GoGrpcServer

/-- `RegisterService(d` at `j` is the head of a method. -/
def Base.service (x : Base) (j : Nat) : Bool :=
  W x.a j wService && P x.a (j + 1) '(' && I x.a (j + 2) && PB x.a j ')' && x.out j

/-- For each position whether it is the first parameter of a method `RegisterService` that only
reads it or passes it on. `m` has the next use of each name that does neither. -/
def goodGo (x : Scopes) : Nat → Std.HashMap (List Char) Nat → List Bool → List Bool
  | 0, _, out => out
  | j + 1, m, out =>
    match x.b.a[j]? with
    | none => goodGo x j m (false :: out)
    | some t =>
      if t.kind == .ident then
        let g := decide (2 ≤ j) && x.b.service (j - 2) &&
          decide (x.stopAt (j - 2) ≤ m.getD t.text x.b.a.size)
        goodGo x j
          (if x.reads j || (PB x.b.a j '(' && (decide (0 < j - 1) && W x.b.a (j - 1 - 1) wService))
            then m else m.insert t.text j)
          (g :: out)
      else goodGo x j m (false :: out)

/-- For each position whether it is a use of such a parameter in the method. -/
def fwdGo (x : Scopes) (good : Array Bool) :
    Nat → Nat → Std.HashMap (List Char) Nat → Array Bool → Array Bool
  | 0, _, _, out => out
  | k + 1, j, m, out =>
    match x.b.a[j]? with
    | none => fwdGo x good k (j + 1) m (out.push false)
    | some t =>
      if t.kind == .ident then
        let e := m.getD t.text 0
        fwdGo x good k (j + 1)
          (if good.getD j false then m.insert t.text (max e (x.stopAt (j - 2))) else m)
          (out.push (decide (j - 2 < e)))
      else fwdGo x good k (j + 1) m (out.push false)

structure Flow where
  n : Names
  /-- The type of the variable at a position. -/
  T : Array (Option Nat)
  /-- The position is a parameter that `RegisterService` passes on. -/
  F : Array Bool
  package : Option Stretch

def flow (x : Names) : Flow :=
  let n := x.s.b.a.size
  { n := x
    T := slotGo x n 0 (Array.replicate n []) ∅ Array.empty
    F := fwdGo x.s (goodGo x.s n ∅ []).toArray n 0 ∅ Array.empty
    package := if W x.s.b.a 0 wPackage && I x.s.b.a 1 then textF x.s.b.a 1 else none }

def Flow.forwards (x : Flow) (r : Nat) : Bool :=
  let a := x.n.s.b.a
  P a (r + 1) '(' && I a (r + 2) && P a (r + 3) ',' && x.F.getD (r + 2) false

/-! ## The settings, read from the flow -/

theorem slots_spec {x : Base} (h : x.Ok) {i : Nat} (hi : i < x.a.size) (t : Nat) :
    (flow (names (scopes x))).T.getD i none = some t ↔ Only x i t := by
  refine slotGo_spec h x.a.size 0 (Array.replicate x.a.size []) ∅ Array.empty (by simp) (by simp)
    (fun i _ hi y s => ?_) (fun y s _ => ?_) rfl (by simp) i hi t
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hi, ite_true,
      Option.getD_some, List.not_mem_nil, Nat.not_lt_zero, false_and, exists_false]
  · simp [Held]

theorem slots_iff {x : Base} (h : x.Ok) {i : Nat} (hi : i < x.a.size) (t : Nat) :
    (flow (names (scopes x))).T.getD i none = some t ↔ isLast x.a.toList i = true ∧
      someFrom (fun v => setTo x.a.toList i i v t || receives x.a.toList i i v t) 0 i = true ∧
      ∀ t', someFrom (fun v => setTo x.a.toList i i v t' || receives x.a.toList i i v t') 0 i =
        true → t' = t := by
  rw [slots_spec h hi, Only, isLastF_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    refine ⟨(held_iff h hi).1 ⟨y, hy, h1⟩, fun t' ht => ?_⟩
    obtain ⟨y', hy', s, h3, h4, h5, rfl⟩ := (held_iff h hi).2 ht
    obtain ⟨u, hu, hk, rfl⟩ := hy
    cases (hy'.text hu).2
    exact h2 s h3 h4 h5
  · rintro ⟨h1, h2⟩
    obtain ⟨y, hy, h1⟩ := (held_iff h hi).2 h1
    exact ⟨y, hy, h1, fun s h3 h4 h5 => h2 _ ((held_iff h hi).1 ⟨y, hy, s, h3, h4, h5, rfl⟩)⟩

/-! ## The parameters -/

/-- The use at `k` reads its variable or passes it to `RegisterService`. -/
def Passes (x : Base) (k : Nat) : Prop :=
  ((scopes x).reads k ||
    (PB x.a k '(' && (decide (0 < k - 1) && W x.a (k - 1 - 1) wService))) = true

/-- `p` is the first parameter of a `RegisterService` method that only passes it on. -/
def Good (x : Base) (p : Nat) : Prop :=
  ∃ y, Named x.a p y ∧ 2 ≤ p ∧ x.service (p - 2) = true ∧
    ∀ k, p + 1 ≤ k → k < (scopes x).stopAt (p - 2) → Named x.a k y → Passes x k

theorem goodGo_spec (x : Base) (i : Nat) (m : Std.HashMap (List Char) Nat) (out : List Bool)
    (hi : i ≤ x.a.size)
    (hm : ∀ y, ∀ e ≤ x.a.size, e ≤ m.getD y x.a.size ↔
      ∀ k, i ≤ k → k < e → Named x.a k y → Passes x k)
    (ho : ∀ k, i + k < x.a.size → (out.getD k false = true ↔ Good x (i + k)))
    (k : Nat) (hk : k < x.a.size) : (goodGo (scopes x) i m out).getD k false = true ↔ Good x k := by
  induction i generalizing m out with
  | zero => simpa [goodGo] using ho k (by omega)
  | succ i ih =>
    have hl : i < x.a.size := by omega
    have cons : ∀ b, (b = true ↔ Good x i) → ∀ k, i + k < x.a.size →
        ((b :: out).getD k false = true ↔ Good x (i + k)) := by
      intro b hb k hk
      cases k with
      | zero => exact hb
      | succ k => simpa [Nat.add_assoc, Nat.add_comm 1] using ho k (by omega)
    have step : ∀ y e, (¬ Named x.a i y ∨ Passes x i) →
        ((∀ k, i + 1 ≤ k → k < e → Named x.a k y → Passes x k) ↔
          ∀ k, i ≤ k → k < e → Named x.a k y → Passes x k) := by
      intro y e hp
      refine ⟨fun h k hk hke hn => ?_, fun h k hk => h k (by omega)⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hk
      · exact hp.resolve_left fun h => h hn
      · exact h k hk hke hn
    rw [goodGo]
    simp only [b_scopes, Array.getElem?_eq_getElem hl]
    by_cases hid : x.a[i].kind = .ident
    · have hn : Named x.a i x.a[i].text := ⟨_, Array.getElem?_eq_getElem hl, hid, rfl⟩
      have hy : ∀ y, Named x.a i y → y = x.a[i].text := fun y hy =>
        (hy.text (Array.getElem?_eq_getElem hl)).2.symm
      simp only [hid, beq_self_eq_true, ite_true]
      refine ih _ _ (by omega) (fun y e he => ?_) (cons _ ?_)
      · by_cases hp : Passes x i
        · unfold Passes at hp
          simp only [hp, ite_true]
          exact (hm y e he).trans (step y e (.inr hp))
        · have hp' := hp
          unfold Passes at hp
          simp only [hp, Bool.false_eq_true, ite_false]
          rw [Std.HashMap.getD_insert]
          by_cases hey : y = x.a[i].text
          · subst hey
            simp only [beq_self_eq_true, ite_true]
            refine ⟨fun h k hk hke => by omega, fun h => Nat.le_of_not_lt fun hlt => ?_⟩
            exact hp' (h i (Nat.le_refl _) hlt hn)
          · simp only [beq_eq_false_iff_ne.2 (Ne.symm hey), Bool.false_eq_true, ite_false]
            exact (hm y e he).trans (step y e (.inl fun h => hey (hy y h)))
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          have := (stops_spec x (j := i - 2) (by omega)).1
          exact ⟨_, hn, h1, h2, (hm _ _ this).1 (of_decide_eq_true h3)⟩
        · rintro ⟨y, h0, h1, h2, h3⟩
          cases hy y h0
          have := (stops_spec x (j := i - 2) (by omega)).1
          exact ⟨⟨h1, h2⟩, decide_eq_true ((hm _ _ this).2 h3)⟩
    · have hn : ∀ y, ¬ Named x.a i y := fun y hy =>
        hid (hy.text (Array.getElem?_eq_getElem hl)).1
      simp only [beq_eq_false_iff_ne.2 hid, Bool.false_eq_true, ite_false]
      refine ih _ _ (by omega) (fun y e he => ?_) (cons _ ?_)
      · exact (hm y e he).trans (step y e (.inl (hn y)))
      · constructor
        · intro h; cases h
        · rintro ⟨y, h0, -⟩; exact absurd h0 (hn y)

theorem good_spec (x : Base) {k : Nat} (hk : k < x.a.size) :
    (goodGo (scopes x) x.a.size ∅ []).toArray.getD k false = true ↔ Good x k := by
  rw [getD_toArray]
  refine goodGo_spec x _ _ _ (Nat.le_refl _) (fun y e he => ?_) (fun k hk => by omega) k hk
  simp only [Std.HashMap.getD_empty, he, true_iff]
  intro k hk hke; omega

/-- `p` is a use of the first parameter of the `RegisterService` method that holds `p - 2`. -/
def Fwd (x : Base) (p : Nat) : Prop :=
  ∃ y, Named x.a p y ∧ ∃ q < p, Named x.a q y ∧ Good x q ∧ p - 2 < (scopes x).stopAt (q - 2)

theorem fwdGo_spec (x : Base) {good : Array Bool}
    (hg : ∀ k < x.a.size, good.getD k false = true ↔ Good x k) (k j : Nat)
    (m : Std.HashMap (List Char) Nat) (out : Array Bool) (hk : j + k = x.a.size)
    (hm : ∀ y v, v < m.getD y 0 ↔
      ∃ q < j, Named x.a q y ∧ Good x q ∧ v < (scopes x).stopAt (q - 2)) (hs : out.size = j)
    (ho : ∀ i < j, out.getD i false = true ↔ Fwd x i) (i : Nat) (hi : i < x.a.size) :
    (fwdGo (scopes x) good k j m out).getD i false = true ↔ Fwd x i := by
  induction k generalizing j m out with
  | zero => exact ho i (by omega)
  | succ k ih =>
    have hj : j < x.a.size := by omega
    have push : ∀ v, (v = true ↔ Fwd x j) →
        ∀ i < j + 1, (out.push v).getD i false = true ↔ Fwd x i := by
      intro v hv i hi
      rw [getD_push]
      split
      · subst hs; subst i; exact hv
      · exact ho i (by omega)
    have split' : ∀ y v, (∃ q < j + 1, Named x.a q y ∧ Good x q ∧ v < (scopes x).stopAt (q - 2)) ↔
        v < m.getD y 0 ∨ (Named x.a j y ∧ Good x j ∧ v < (scopes x).stopAt (j - 2)) := by
      intro y v
      rw [hm]
      constructor
      · rintro ⟨q, hq, r⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
        · exact .inl ⟨q, hq, r⟩
        · exact .inr r
      · rintro (⟨q, hq, r⟩ | r)
        · exact ⟨q, by omega, r⟩
        · exact ⟨j, by omega, r⟩
    rw [fwdGo]
    simp only [b_scopes, Array.getElem?_eq_getElem hj]
    by_cases hid : x.a[j].kind = .ident
    · have hn : Named x.a j x.a[j].text := ⟨_, Array.getElem?_eq_getElem hj, hid, rfl⟩
      have hy : ∀ y, Named x.a j y → y = x.a[j].text := fun y hy =>
        (hy.text (Array.getElem?_eq_getElem hj)).2.symm
      simp only [hid, beq_self_eq_true, ite_true]
      refine ih (j + 1) _ _ (by omega) (fun y v => ?_) (by simp [hs]) (push _ ?_)
      · rw [split']
        by_cases hgo : good.getD j false = true
        · have hG := (hg j hj).1 hgo
          simp only [hgo, ite_true]
          rw [Std.HashMap.getD_insert]
          by_cases hey : y = x.a[j].text
          · subst hey
            simp only [beq_self_eq_true, ite_true, hn, hG, true_and]
            omega
          · simp only [beq_eq_false_iff_ne.2 (Ne.symm hey), Bool.false_eq_true, ite_false]
            exact ⟨.inl, fun h => h.resolve_right fun h => hey (hy y h.1)⟩
        · have hG := fun h => hgo ((hg j hj).2 h)
          simp only [hgo, Bool.false_eq_true, ite_false]
          exact ⟨.inl, fun h => h.resolve_right fun h => hG h.2.1⟩
      · rw [decide_eq_true_iff, hm]
        constructor
        · intro h; exact ⟨_, hn, h⟩
        · rintro ⟨y, h0, h⟩; cases hy y h0; exact h
    · have hn : ∀ y, ¬ Named x.a j y := fun y hy =>
        hid (hy.text (Array.getElem?_eq_getElem hj)).1
      simp only [beq_eq_false_iff_ne.2 hid, Bool.false_eq_true, ite_false]
      refine ih (j + 1) _ _ (by omega) (fun y v => ?_) (by simp [hs]) (push _ ?_)
      · rw [split']
        exact ⟨.inl, fun h => h.resolve_right fun h => hn y h.1⟩
      · constructor
        · intro h; cases h
        · rintro ⟨y, h0, -⟩; exact absurd h0 (hn y)

theorem fwd_spec (x : Base) {i : Nat} (hi : i < x.a.size) :
    (flow (names (scopes x))).F.getD i false = true ↔ Fwd x i :=
  fwdGo_spec x (fun _ hk => good_spec x hk) x.a.size 0 ∅ Array.empty (by simp) (by simp) rfl
    (by simp) i hi

theorem n_flow (x : Names) : (flow x).n = x := rfl

theorem forwards_eq {x : Base} (h : x.Ok) {r : Nat} (hr : r < x.a.size) :
    (flow (names (scopes x))).forwards r = forwards x.a.toList r := by
  rw [Bool.eq_iff_iff]
  unfold Flow.forwards forwards
  simp only [n_flow, s_names, b_scopes, Bool.and_eq_true, someFrom_iff, At_cons, At_nil, fit_word,
    fit_punct, fit_ident, Bool.and_true, After_punct, s_service]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hr2 : r + 2 < x.a.size := by
      cases hx : x.a[r + 2]? with
      | none => simp [I, hx] at h2
      | some u => exact (Array.getElem?_eq_some_iff.1 hx).1
    obtain ⟨y, hy, q, hq, hqy, ⟨y', hy', hq2, hsv, hp⟩, hstop⟩ := (fwd_spec x hr2).1 h4
    obtain ⟨u, hu, hk, rfl⟩ := hqy
    cases (hy'.text hu).2
    obtain ⟨j, rfl⟩ : ∃ j, q = j + 2 := ⟨q - 2, by omega⟩
    simp only [Nat.add_sub_cancel] at hsv hp hstop
    simp only [Base.service, Bool.and_eq_true] at hsv
    obtain ⟨⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, h9⟩ := hsv
    refine ⟨j, Nat.zero_le _, by omega, ⟨⟨⟨⟨⟨⟨h5, h6, h7⟩, h8⟩, ?_⟩, h1, h2, h3⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [← h.out j (by omega)]; exact h9
    · exact (same_named h hu hk).2 hy
    · exact (inBody_iff h (by omega) hr).2 hstop
    · rw [allFrom_iff]
      intro k hk1 hk2
      rw [Array.length_toList] at hk2
      simp only [Bool.or_eq_true, Bool.not_eq_true']
      cases hs : same x.a.toList (j + 2) k with
      | false => exact .inl (.inl (.inl rfl))
      | true =>
        cases hb : inBody x.a.toList j k with
        | false => exact .inl (.inr rfl)
        | true =>
          have := hp k hk1 ((inBody_iff h (by omega) hk2).1 hb) ((same_named h hu hk).1 hs)
          unfold Passes at this
          rw [Bool.or_eq_true, reads_eq h hk2] at this
          rcases this with h' | h'
          · exact .inl (.inl (.inr h'))
          · refine .inr ?_
            rw [After_word, s_service]; exact h'
  · rintro ⟨j, -, hjr, ⟨⟨⟨⟨⟨⟨h5, h6, h7⟩, h8⟩, h9⟩, h1, h2, h3⟩, hs⟩, hb⟩, hp⟩
    refine ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩
    obtain ⟨u, w, hu, hw, hk, he⟩ := same_iff.1 hs
    have hr2 : r + 2 < x.a.size := (Array.getElem?_eq_some_iff.1 hw).1
    have hy : Named x.a (r + 2) u.text := (same_named h hu hk).1 hs
    rw [fwd_spec x hr2]
    refine ⟨_, hy, j + 2, by omega, ⟨u, hu, hk, rfl⟩, ⟨_, ⟨u, hu, hk, rfl⟩, by omega, ?_, ?_⟩, ?_⟩
    · simp only [Nat.add_sub_cancel, Base.service, Bool.and_eq_true]
      exact ⟨⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, by rw [h.out j (by omega)]; exact h9⟩
    · intro k hk1 hk2 hky
      simp only [Nat.add_sub_cancel] at hk2
      have hkn := hky.lt
      have := (allFrom_iff.1 hp) k hk1 (by simpa using hkn)
      rw [(same_named h hu hk).2 hky, (inBody_iff h (by omega) hkn).2 hk2] at this
      unfold Passes
      rw [reads_eq h hkn]
      simpa [After_word, s_service, WB] using this
    · simp only [Nat.add_sub_cancel]
      exact (inBody_iff h (by omega) hr).1 hb

end GoGrpcServer
