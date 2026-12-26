module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import Models.GoGrpcClient
public import Plugins.Shared.Go.Brackets
public import Plugins.Shared.Go.Rows

@[expose] public section

/-!
# What a few passes over the tokens find

`index` walks the tokens a fixed number of times and keeps what the questions about one position need.
`index_ok` says what each table holds, in the model's words.
-/

namespace GoGrpcClient

open Models.GoLex Models.GoPattern Models.GoScope Models.GoGrpcClient
open Shared.Go (Brackets brackets brackets_right close_bounds close_end row row_eq after after_eq
  isCalled isCalled_eq size size_eq text text_eq)

/-- What the model looks up by walking the tokens. -/
structure Index where
  toks : Array Token
  /-- `close` and the first comma of the list at each position. -/
  ends : Brackets
  /-- For each position, the last end of the interface bodies that start before it. -/
  bodies : Array Nat
  /-- The end of each `func (…` outside of brackets, with the first position that has it. -/
  receivers : Std.HashMap Nat Nat
  /-- The end of each `const (…`, with the first position that has it. -/
  groups : Std.HashMap Nat Nat
  /-- The names that stand where the name of an imported package does not. -/
  taken : Std.HashSet (List Char)
  /-- For each position, the next one with the same text and no dot before it. -/
  nexts : Array (Option Nat)

def selectedAt (a : Array Token) (j : Nat) : Bool :=
  row a (j + 1) [.punct '.'] && !row a (j + 2) [.punct '.']

def touchesAt (a : Array Token) (i : Nat) : Bool :=
  match a[i]?, a[i + 1]? with
  | some t, some u => u.start == size t.text t.start
  | _, _ => false

def namedAt (a : Array Token) (i : Nat) : Bool :=
  match a[i]? with
  | some t => "New".toList.isPrefixOf t.text && "Client".toList.isSuffixOf t.text &&
    decide ("New".toList.length + "Client".toList.length < t.text.length)
  | none => false

def bodiesLoop (a : Array Token) (cl : Brackets) :
    List Token → Nat → Nat → Array Nat → Array Nat
  | [], _, _, out => out
  | _ :: rest, i, z, out =>
    bodiesLoop a cl rest (i + 1)
      (if row a i [.word "interface", .punct '{'] then max z ((cl.close (i + 2)).getD 0) else z)
      (out.push z)

/-- Keep the first position for each end. -/
def noteFirst (m : Std.HashMap Nat Nat) (z : Option Nat) (i : Nat) : Std.HashMap Nat Nat :=
  match z with
  | some z => m.insertIfNew z i
  | none => m

def receiversLoop (a : Array Token) (cl : Brackets) :
    List Token → Nat → Int → Std.HashMap Nat Nat → Std.HashMap Nat Nat
  | [], _, _, m => m
  | t :: rest, i, d, m =>
    receiversLoop a cl rest (i + 1) (if isOpen t then d + 1 else if isClose t then d - 1 else d)
      (if row a i [.word "func", .punct '('] && d == 0 then noteFirst m (cl.close (i + 2)) i else m)

def groupsLoop (a : Array Token) (cl : Brackets) :
    List Token → Nat → Std.HashMap Nat Nat → Std.HashMap Nat Nat
  | [], _, m => m
  | _ :: rest, i, m =>
    groupsLoop a cl rest (i + 1)
      (if row a i [.word "const", .punct '('] then noteFirst m (cl.close (i + 2)) i else m)

def takenLoop (a : Array Token) : List Token → Nat → Std.HashSet (List Char) →
    Std.HashSet (List Char)
  | [], _, s => s
  | t :: rest, i, s =>
    takenLoop a rest (i + 1)
      (if after a i (.punct '.') || selectedAt a i || row a (i + 1) [.string] then s
        else s.insert t.text)

/-- The lookup comes before the insert, so that no second reference to the map makes the insert copy
it. -/
def nextsLoop (a : Array Token) : Nat → Std.HashMap (List Char) Nat → List (Option Nat) →
    List (Option Nat)
  | 0, _, out => out
  | i + 1, m, out =>
    match a[i]? with
    | none => out
    | some t =>
      match m[t.text]? with
      | some j =>
        nextsLoop a i (if after a i (.punct '.') then m else m.insert t.text i) (some j :: out)
      | none =>
        nextsLoop a i (if after a i (.punct '.') then m else m.insert t.text i) (none :: out)

def index (a : Array Token) : Index :=
  let cl := brackets a
  let ts := a.toList
  { toks := a
    ends := cl
    bodies := bodiesLoop a cl ts 0 0 Array.empty
    receivers := receiversLoop a cl ts 0 0 Std.HashMap.emptyWithCapacity
    groups := groupsLoop a cl ts 0 Std.HashMap.emptyWithCapacity
    taken := takenLoop a ts 0 Std.HashSet.emptyWithCapacity
    nexts := (nextsLoop a a.size Std.HashMap.emptyWithCapacity []).toArray }

theorem selectedAt_eq (a : Array Token) (j : Nat) : selectedAt a j = selected a.toList j := by
  rw [selectedAt, selected, row_eq, row_eq]

theorem touchesAt_eq (a : Array Token) (i : Nat) :
    touchesAt a i = touches a.toList i := by
  unfold touches touchesAt
  rw [Array.getElem?_toList, Array.getElem?_toList]
  cases a[i]? <;> cases a[i + 1]? <;> simp [size_eq]

theorem namedAt_eq (a : Array Token) (i : Nat) :
    namedAt a i = named a.toList i "New" "Client" := by
  unfold namedAt named
  rw [Array.getElem?_toList]
  cases a[i]? <;> rfl

/-- The rest of the tokens from `i` on, one token taken. -/
theorem drop_step {ts rest : List Token} {t : Token} {i : Nat} (h : ts.drop i = t :: rest) :
    ts[i]? = some t ∧ i < ts.length ∧ ts.drop (i + 1) = rest := by
  have hlt : i < ts.length := by
    rcases Nat.lt_or_ge i ts.length with hi | hi
    · exact hi
    · rw [List.drop_eq_nil_of_le hi] at h; cases h
  rw [List.drop_eq_getElem_cons hlt, List.cons.injEq] at h
  exact ⟨by rw [List.getElem?_eq_getElem hlt, h.1], hlt, h.2⟩

theorem drop_none {ts : List Token} {i : Nat} (h : ts.drop i = []) : ts.length ≤ i := by
  simpa using h

/-- `z` is above exactly what the end of some interface body that starts before `n` is above. -/
def Bodies (ts : List Token) (n z : Nat) : Prop :=
  ∀ k, k < z ↔ ∃ j < n, At ts j [.word "interface", .punct '{'] = true ∧
    ∃ w, close ts (j + 2) = some w ∧ k < w

theorem bodiesLoop_spec (a : Array Token) (cl : Brackets)
    (hcl : ∀ i, cl.close i = close a.toList i) (rest : List Token) (i z : Nat) (out : Array Nat)
    (hr : a.toList.drop i = rest) (hz : Bodies a.toList i z) (hs : out.size = i)
    (ho : ∀ k < i, ∃ w, out[k]? = some w ∧ Bodies a.toList k w) :
    ∀ k < a.toList.length, ∃ w, (bodiesLoop a cl rest i z out)[k]? = some w ∧
      Bodies a.toList k w := by
  induction rest generalizing i z out with
  | nil => exact fun k hk => ho k (Nat.lt_of_lt_of_le hk (drop_none hr))
  | cons t rest ih =>
    obtain ⟨-, -, hr'⟩ := drop_step hr
    rw [bodiesLoop]
    refine ih _ _ _ hr' ?_ (by simp [hs]) fun k hk => ?_
    · rw [row_eq, hcl]
      intro k
      split
      · rename_i hp
        rw [show ∀ w, k < max z w ↔ k < z ∨ k < w from fun w => by omega, hz k]
        constructor
        · rintro (⟨j, hj, h⟩ | h)
          · exact ⟨j, by omega, h⟩
          · cases hc : close a.toList (i + 2) with
            | none => rw [hc] at h; exact absurd h (Nat.not_lt_zero _)
            | some w => rw [hc] at h; exact ⟨i, by omega, hp, w, hc, h⟩
        · rintro ⟨j, hj, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact .inl ⟨j, hj, h⟩
          · obtain ⟨-, w, hw, hk⟩ := h
            exact .inr (by rw [hw]; exact hk)
      · rename_i hp
        rw [hz k]
        constructor
        · rintro ⟨j, hj, h⟩
          exact ⟨j, by omega, h⟩
        · rintro ⟨j, hj, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact ⟨j, hj, h⟩
          · exact absurd h.1 hp
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · obtain ⟨w, hw, hb⟩ := ho k hk
        exact ⟨w, by rw [Array.getElem?_push, ite_eq_right (by omega), hw], hb⟩
      · exact ⟨z, by rw [Array.getElem?_push, ite_eq_left hs.symm], hz⟩

/-- The map holds for each end `r` the first of the positions below `n` that end there. -/
def First (E : Nat → Nat → Prop) (n : Nat) (m : Std.HashMap Nat Nat) : Prop :=
  ∀ r k, (m[r]?).any (· < k) = true ↔ ∃ j < n, j < k ∧ E j r

theorem First.empty (E : Nat → Nat → Prop) : First E 0 Std.HashMap.emptyWithCapacity := by
  intro r k
  simp

theorem First.skip {E : Nat → Nat → Prop} {n : Nat} {m : Std.HashMap Nat Nat} (h : First E n m)
    (hn : ∀ r, ¬E n r) : First E (n + 1) m := by
  intro r k
  rw [h r k]
  constructor
  · rintro ⟨j, hj, he⟩
    exact ⟨j, by omega, he⟩
  · rintro ⟨j, hj, he⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact ⟨j, hj, he⟩
    · exact absurd he.2 (hn r)

theorem First.note {E : Nat → Nat → Prop} {n : Nat} {m : Std.HashMap Nat Nat} (h : First E n m)
    {z : Option Nat} (hz : ∀ r, E n r ↔ z = some r) : First E (n + 1) (noteFirst m z n) := by
  cases z with
  | none => exact h.skip fun r hr => by simpa using (hz r).1 hr
  | some z =>
    intro r k
    have hE : ∀ r, E n r ↔ z = r := fun r => by rw [hz r, Option.some.injEq]
    have split : (∃ j < n + 1, j < k ∧ E j r) ↔ (∃ j < n, j < k ∧ E j r) ∨ (n < k ∧ z = r) := by
      constructor
      · rintro ⟨j, hj, he⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact .inl ⟨j, hj, he⟩
        · exact .inr ⟨he.1, (hE r).1 he.2⟩
      · rintro (⟨j, hj, he⟩ | ⟨hk, he⟩)
        · exact ⟨j, by omega, he⟩
        · exact ⟨n, by omega, hk, (hE r).2 he⟩
    rw [split, ← h r k, noteFirst, Std.HashMap.getElem?_insertIfNew]
    split
    · rename_i hc
      obtain ⟨hc, hm⟩ := hc
      have hc : z = r := by simpa using hc
      subst hc
      rw [Std.HashMap.getElem?_eq_none hm]
      simp
    · rename_i hc
      constructor
      · exact .inl
      · rintro (h' | ⟨hk, rfl⟩)
        · exact h'
        · have hm : z ∈ m := by simpa using hc
          have hv := Std.HashMap.getElem?_eq_some_getElem hm
          have := (h z (m[z] + 1)).1 (by rw [hv]; simp)
          obtain ⟨j, hj, -, hE'⟩ := this
          refine (h z k).2 ⟨j, hj, by omega, hE'⟩

theorem receiversLoop_spec (a : Array Token) (cl : Brackets)
    (hcl : ∀ i, cl.close i = close a.toList i) (rest : List Token) (i : Nat) (d : Int)
    (m : Std.HashMap Nat Nat) (hr : a.toList.drop i = rest)
    (hd : (a.toList.take i).foldl
      (fun (d : Int) t => if isOpen t then d + 1 else if isClose t then d - 1 else d) 0 = d)
    (hm : First (fun j r => At a.toList j [.word "func", .punct '('] = true ∧
      outside a.toList j = true ∧ close a.toList (j + 2) = some r) i m) :
    First (fun j r => At a.toList j [.word "func", .punct '('] = true ∧
      outside a.toList j = true ∧ close a.toList (j + 2) = some r) a.toList.length
      (receiversLoop a cl rest i d m) := by
  induction rest generalizing i d m with
  | nil =>
    intro r k
    rw [receiversLoop, hm r k]
    have := drop_none hr
    constructor
    · rintro ⟨j, hj, hk, h⟩
      refine ⟨j, ?_, hk, h⟩
      rcases Nat.lt_or_ge j a.toList.length with hj' | hj'
      · exact hj'
      · rw [close_end (by omega)] at h; simp at h
    · rintro ⟨j, hj, h⟩
      exact ⟨j, by omega, h⟩
  | cons t rest ih =>
    obtain ⟨ht, hlt, hr'⟩ := drop_step hr
    rw [receiversLoop]
    refine ih _ _ _ hr' ?_ ?_
    · rw [List.take_add_one, ht, List.foldl_append, hd]
      rfl
    · have ho : outside a.toList i = (d == 0) := by rw [outside, hd]
      rw [row_eq, hcl]
      split
      · rename_i hp
        rw [Bool.and_eq_true] at hp
        exact hm.note fun r => by simp only [hp.1, ho, hp.2, true_and]
      · rename_i hp
        rw [Bool.and_eq_true] at hp
        exact hm.skip fun r h => hp ⟨h.1, ho ▸ h.2.1⟩

theorem groupsLoop_spec (a : Array Token) (cl : Brackets)
    (hcl : ∀ i, cl.close i = close a.toList i) (rest : List Token) (i : Nat)
    (m : Std.HashMap Nat Nat) (hr : a.toList.drop i = rest)
    (hm : First (fun j r => At a.toList j [.word "const", .punct '('] = true ∧
      close a.toList (j + 2) = some r) i m) :
    First (fun j r => At a.toList j [.word "const", .punct '('] = true ∧
      close a.toList (j + 2) = some r) a.toList.length (groupsLoop a cl rest i m) := by
  induction rest generalizing i m with
  | nil =>
    intro r k
    rw [groupsLoop, hm r k]
    have := drop_none hr
    constructor
    · rintro ⟨j, hj, hk, h⟩
      refine ⟨j, ?_, hk, h⟩
      rcases Nat.lt_or_ge j a.toList.length with hj' | hj'
      · exact hj'
      · rw [close_end (by omega)] at h; simp at h
    · rintro ⟨j, hj, h⟩
      exact ⟨j, by omega, h⟩
  | cons t rest ih =>
    obtain ⟨-, -, hr'⟩ := drop_step hr
    rw [groupsLoop]
    refine ih _ _ hr' ?_
    rw [row_eq, hcl]
    split
    · rename_i hp
      exact hm.note fun r => by simp only [hp, true_and]
    · rename_i hp
      exact hm.skip fun r h => hp h.1

/-- The token at `j` is not what the name of an imported package can be. -/
def Taken (ts : List Token) (j : Nat) (w : List Char) : Prop :=
  (∃ t, ts[j]? = some t ∧ t.text = w) ∧
    (After ts j (.punct '.') || selected ts j || At ts (j + 1) [.string]) = false

theorem takenLoop_spec (a : Array Token) (rest : List Token) (i : Nat)
    (s : Std.HashSet (List Char)) (hr : a.toList.drop i = rest)
    (hs : ∀ w, w ∈ s ↔ ∃ j < i, Taken a.toList j w) :
    ∀ w, w ∈ takenLoop a rest i s ↔ ∃ j < a.toList.length, Taken a.toList j w := by
  induction rest generalizing i s with
  | nil =>
    intro w
    rw [takenLoop, hs w]
    have := drop_none hr
    constructor
    · rintro ⟨j, -, h⟩
      obtain ⟨t, ht, -⟩ := h.1
      exact ⟨j, (List.getElem?_eq_some_iff.1 ht).1, h⟩
    · rintro ⟨j, hj, h⟩
      exact ⟨j, by omega, h⟩
  | cons t rest ih =>
    obtain ⟨ht, hlt, hr'⟩ := drop_step hr
    rw [takenLoop]
    refine ih _ _ hr' fun w => ?_
    rw [after_eq, selectedAt_eq, row_eq]
    have split : (∃ j < i + 1, Taken a.toList j w) ↔
        (∃ j < i, Taken a.toList j w) ∨ Taken a.toList i w := by
      constructor
      · rintro ⟨j, hj, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact .inl ⟨j, hj, h⟩
        · exact .inr h
      · rintro (⟨j, hj, h⟩ | h)
        · exact ⟨j, by omega, h⟩
        · exact ⟨i, by omega, h⟩
    rw [split, ← hs w]
    split
    · rename_i hp
      exact ⟨.inl, fun h => h.elim id fun h => by rw [h.2] at hp; cases hp⟩
    · rename_i hp
      rw [Std.HashSet.mem_insert]
      constructor
      · rintro (h | h)
        · exact .inr ⟨⟨t, ht, by simpa using h⟩, by simpa using hp⟩
        · exact .inl h
      · rintro (h | ⟨⟨u, hu, hw⟩, -⟩)
        · exact .inr h
        · rw [ht] at hu
          cases hu
          exact .inl (by simpa using hw)

/-- The text `w` stands at `j`, with no dot before it. -/
def Use (ts : List Token) (w : List Char) (j : Nat) : Prop :=
  (∃ t, ts[j]? = some t ∧ t.text = w) ∧ After ts j (.punct '.') = false

/-- The first use from `i` on. -/
def NextUse (ts : List Token) (w : List Char) (i : Nat) : Option Nat → Prop
  | none => ∀ j, i ≤ j → ¬Use ts w j
  | some j => i ≤ j ∧ Use ts w j ∧ ∀ k, i ≤ k → k < j → ¬Use ts w k

theorem NextUse.skip {ts : List Token} {w : List Char} {i : Nat} {o : Option Nat}
    (h : NextUse ts w (i + 1) o) (hi : ¬Use ts w i) : NextUse ts w i o := by
  have hk (k : Nat) (h1 : i ≤ k) : k = i ∨ i + 1 ≤ k := by omega
  cases o with
  | none =>
    intro j hj
    rcases hk j hj with rfl | hj
    · exact hi
    · exact h j hj
  | some j =>
    refine ⟨by have := h.1; omega, h.2.1, fun k h1 h2 => ?_⟩
    rcases hk k h1 with rfl | h1
    · exact hi
    · exact h.2.2 k h1 h2

theorem nextsLoop_spec (a : Array Token) (i : Nat) (hi : i ≤ a.toList.length)
    (m : Std.HashMap (List Char) Nat) (out : List (Option Nat))
    (hm : ∀ w, NextUse a.toList w i m[w]?)
    (ho : ∀ k t, i ≤ k → a.toList[k]? = some t →
      ∃ o, out[k - i]? = some o ∧ NextUse a.toList t.text (k + 1) o) :
    ∀ k t, a.toList[k]? = some t →
      ∃ o, (nextsLoop a i m out)[k]? = some o ∧ NextUse a.toList t.text (k + 1) o := by
  induction i generalizing m out with
  | zero => exact fun k t ht => ho k t (Nat.zero_le _) ht
  | succ i ih =>
    have hlt : i < a.toList.length := hi
    have hstep : nextsLoop a (i + 1) m out =
        nextsLoop a i (if after a i (.punct '.') then m else m.insert a.toList[i].text i)
          (m[a.toList[i].text]? :: out) := by
      rw [nextsLoop, ← Array.getElem?_toList, List.getElem?_eq_getElem hlt]
      simp only
      split <;> simp_all
    rw [hstep, after_eq]
    refine ih (by omega) _ _ (fun w => ?_) fun k t hk ht => ?_
    · split
      · rename_i hp
        exact (hm w).skip fun h => by rw [h.2] at hp; cases hp
      · rename_i hp
        rw [Std.HashMap.getElem?_insert]
        split
        · rename_i hw
          have hw : a.toList[i].text = w := by simpa using hw
          exact ⟨Nat.le_refl _, ⟨⟨_, List.getElem?_eq_getElem hlt, hw⟩, by simpa using hp⟩,
            fun k h1 h2 => by omega⟩
        · rename_i hw
          refine (hm w).skip fun h => hw ?_
          obtain ⟨⟨t, ht, rfl⟩, -⟩ := h
          rw [List.getElem?_eq_getElem hlt] at ht
          cases ht
          simp
    · rcases Nat.eq_or_lt_of_le hk with rfl | hk
      · rw [List.getElem?_eq_getElem hlt] at ht
        cases ht
        exact ⟨_, by simp, hm _⟩
      · obtain ⟨o, h1, h2⟩ := ho k t hk ht
        exact ⟨o, by rw [show k - i = (k - (i + 1)) + 1 by omega]; simpa using h1, h2⟩

/-- What the index of `ts` holds. -/
structure Index.Ok (x : Index) (ts : List Token) : Prop where
  toks : x.toks.toList = ts
  ends : x.ends.Right ts
  bodies : ∀ k < ts.length, ∃ w, x.bodies[k]? = some w ∧ Bodies ts k w
  receivers : First (fun j r => At ts j [.word "func", .punct '('] = true ∧
    outside ts j = true ∧ close ts (j + 2) = some r) ts.length x.receivers
  groups : First (fun j r => At ts j [.word "const", .punct '('] = true ∧
    close ts (j + 2) = some r) ts.length x.groups
  taken : ∀ w, w ∈ x.taken ↔ ∃ j < ts.length, Taken ts j w
  nexts : ∀ k t, ts[k]? = some t →
    ∃ o, x.nexts[k]? = some o ∧ NextUse ts t.text (k + 1) o

theorem index_ok (a : Array Token) : (index a).Ok a.toList := by
  have hcl := (brackets_right a).close
  have hn : a.size = a.toList.length := by simp
  refine ⟨rfl, brackets_right a, ?_, ?_, ?_, ?_, ?_⟩
  · exact bodiesLoop_spec a _ hcl _ 0 0 _ rfl (fun k => by simp) rfl (fun k hk => by omega)
  · exact receiversLoop_spec a _ hcl _ 0 0 _ rfl rfl (First.empty _)
  · exact groupsLoop_spec a _ hcl _ 0 _ rfl (First.empty _)
  · exact takenLoop_spec a _ 0 _ rfl (fun w => by simp)
  · intro k t ht
    change ∃ o, (nextsLoop a a.size _ []).toArray[k]? = some o ∧ _
    rw [List.getElem?_toArray, hn]
    refine nextsLoop_spec a _ (Nat.le_refl _) _ _ (fun w => ?_) (fun k t hk ht => ?_) k t ht
    · rw [Std.HashMap.getElem?_emptyWithCapacity]
      intro j hj h
      obtain ⟨⟨t, ht, -⟩, -⟩ := h
      rw [List.getElem?_eq_none hj] at ht
      cases ht
    · rw [List.getElem?_eq_none hk] at ht
      cases ht

end GoGrpcClient
