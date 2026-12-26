module

public import Plugins.GoGrpcConn.Dials
public import Plugins.GoGrpcConn.Reads

@[expose] public section

/-!
# The connections and their uses

The last pass goes from the start of the file and keeps for each name the statements that open a
connection under it. A place that may set the name clears them: where such a place stands between a
statement and a use, the statement does not hold. In a file that Go accepts, one is left at most.
The rest is for `x.conn, err := …`, which Go rejects and the model reads: no such statement sets
`conn`, so many can be left. The latest that no later use can take are dropped, and a use
stops at the second it can take.
-/

namespace GoGrpcConn

open Models.GoLex Models.GoPattern Models.GoScope Models.GoGrpcConn Shared.Go

/-- The name at `i` is `conn` in a statement that opens a connection, and nothing up to `fin`, the
end of its block, sets it again. The call closes at `stop`. When `early` holds, the function has the
name before the statement, and then no `func` may stand between `floor` and the use. -/
structure Dial where
  start : Nat
  stop : Nat
  fin : Nat
  floor : Nat
  early : Bool
  dial : Option Stretch
  conn : Option Stretch
  key : Option Stretch

/-- The function has the name at `a` before `a`. -/
def usedBefore (ts : List Token) (a : Nat) : Bool :=
  someFrom (fun j => same ts a j && !After ts j (.punct '.')) (floorAt ts (a + 1)) a

/-- The function takes the address of the name at `a` before `a`. -/
def takenBefore (ts : List Token) (a : Nat) : Bool :=
  someFrom (fun j => same ts a j && !After ts j (.punct '.') && addressed ts j)
    (floorAt ts (a + 1)) a

theorem notShared_eq (ts : List Token) (a u : Nat) :
    notShared ts a u = (!takenBefore ts a &&
      (!usedBefore ts a || decide (funcAt ts u ≤ floorAt ts (a + 1)))) := by
  rw [Bool.eq_iff_iff, notShared, allFrom_iff, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.not_eq_true', ← Bool.not_eq_true, ← Bool.not_eq_true, takenBefore, usedBefore,
    someFrom_iff, someFrom_iff, decide_eq_true_eq]
  simp only [inBody_eq, literalBefore_eq]
  constructor
  · intro h
    refine ⟨fun ⟨j, h1, h2, h3⟩ => ?_, ?_⟩
    · have := h j (Nat.zero_le j) h2
      simp_all
    · refine Classical.or_iff_not_imp_left.2 fun hn => ?_
      obtain ⟨j, h1, h2, h3⟩ := Classical.not_not.1 hn
      have := h j (Nat.zero_le j) h2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3
      simp only [h3, h1, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at this
      omega
  · rintro ⟨h1, h2⟩ j - hj
    cases hs : same ts a j <;> cases hd : After ts j (.punct '.') <;>
      by_cases hf : floorAt ts (a + 1) ≤ j <;>
        simp only [hf, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_or,
          Bool.or_true, Bool.false_or]
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · cases ha : addressed ts j
      · rfl
      · exact absurd ⟨j, hf, hj, by simp [hs, hd, ha]⟩ h1
    · rcases h2 with h2 | h2
      · exact absurd ⟨j, hf, hj, by simp [hs, hd]⟩ h2
      · omega

/-- The statement at `a`, when it can hold at some use. -/
def dialAt (ts : List Token) (a : Nat) : Option Dial :=
  match Models.GoGrpcConn.dials ts a, close ts a with
  | some (t, z), some b =>
    if onlyRead ts a b && !takenBefore ts a then
      some ⟨a, z, b, floorAt ts (a + 1), usedBefore ts a, textAt ts (a + 7), textAt ts a,
        literalAt ts (t + 4)⟩
    else none
  | _, _ => none

/-- The use at `u` can take the connection. `func` is one more than the last `func` before it. -/
def Dial.takes (d : Dial) (u func : Nat) : Bool :=
  decide (d.stop < u) && decide (u < d.fin) && (!d.early || decide (func ≤ d.floor))

/-- No use from `u` on can take the connection. -/
def Dial.dead (d : Dial) (u func : Nat) : Bool :=
  decide (d.fin ≤ u) || (d.early && decide (d.floor < func))

theorem Dial.dead_of_takes {d : Dial} {u func : Nat} (h : d.takes u func = true) :
    d.dead u func = false := by
  simp only [Dial.takes, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [Dial.dead, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨by omega, h.2.imp id fun h => by omega⟩

theorem Dial.dead_succ {ts : List Token} {d : Dial} {i : Nat}
    (h : d.dead (i + 1) (funcAt ts (i + 1)) = false) : d.dead i (funcAt ts i) = false := by
  have : funcAt ts i ≤ funcAt ts (i + 1) := Nat.le_of_not_lt fun hlt => by
    obtain ⟨v, h1, h2, h3⟩ := lt_funcAt.1 hlt
    exact Nat.lt_irrefl _ (lt_funcAt.2 ⟨v, h1, Nat.lt_succ_of_lt h2, h3⟩)
  simp only [Dial.dead, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h ⊢
  exact ⟨by omega, h.2.imp id fun h => by omega⟩

theorem holds_iff {ts : List Token} {u a : Nat} :
    holds ts u a = true ↔ same ts a u = true ∧ After ts u (.punct '.') = false ∧
      ∃ d, dialAt ts a = some d ∧ d.takes u (funcAt ts u) = true := by
  rw [holds, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  unfold dialAt
  cases Models.GoGrpcConn.dials ts a with
  | none => simp
  | some p =>
    cases close ts a with
    | none => simp
    | some b =>
      simp only [Option.any_some, notShared_eq]
      cases onlyRead ts a b <;> cases takenBefore ts a <;>
        simp [Dial.takes, and_assoc]

theorem dialAt_parts {ts : List Token} {a : Nat} {d : Dial} (h : dialAt ts a = some d) :
    ∃ t z b, Models.GoGrpcConn.dials ts a = some (t, z) ∧ close ts a = some b ∧
      onlyRead ts a b = true ∧ d.start = a ∧ d.stop = z ∧ d.fin = b ∧ d.dial = textAt ts (a + 7) ∧
      d.conn = textAt ts a ∧ d.key = literalAt ts (t + 4) := by
  unfold dialAt at h
  split at h
  · rename_i t z b h1 h2
    split at h
    · rename_i hc
      cases h
      exact ⟨t, z, b, h1, h2, (Bool.and_eq_true_iff.1 hc).1, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  · cases h

theorem dials_row {ts : List Token} {a : Nat} {p : Nat × Nat}
    (h : Models.GoGrpcConn.dials ts a = some p) :
    (∃ t, ts[a]? = some t ∧ t.kind = .ident) ∧ a < p.2 := by
  have hz := (dials_target (t := p.1) (z := p.2) h).2.1
  refine ⟨?_, Nat.lt_of_lt_of_le (by omega) (close_bounds hz).1⟩
  unfold Models.GoGrpcConn.dials at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    exact at_ident hc.1.1
  · cases h

/-- What the file says of a name up to some place: one more than the last place that has it, and
than the last one that takes its address, where no dot stands before it, and the statements that a
later use may take, last first. -/
structure Var where
  seen : Nat := 0
  taken : Nat := 0
  dials : List Dial := []

/-- `v` is right for the name `x` before `i`. -/
structure VarAt (ts : List Token) (i : Nat) (x : List Char) (v : Var) : Prop where
  seen (w : Nat) : (∃ j, w ≤ j ∧ j < i ∧ TextIs ts j x ∧ After ts j (.punct '.') = false) ↔
    w < v.seen
  taken (w : Nat) : (∃ j, w ≤ j ∧ j < i ∧ TextIs ts j x ∧ After ts j (.punct '.') = false ∧
    addressed ts j = true) ↔ w < v.taken
  dials (d : Dial) : d ∈ v.dials → ∃ a < i, TextIs ts a x ∧ dialAt ts a = some d
  kept (d : Dial) (a : Nat) : a < i → TextIs ts a x → dialAt ts a = some d →
    (∀ j, a < j → j < i → TextIs ts j x → sets ts j = false) → d.dead i (funcAt ts i) = false →
    d ∈ v.dials
  nodup : v.dials.Pairwise fun d e => d.start ≠ e.start

theorem VarAt.zero (ts : List Token) (x : List Char) : VarAt ts 0 x {} := by
  constructor <;> simp

theorem last_succ {P : Nat → Prop} {i m : Nat} (h : ∀ w, (∃ j, w ≤ j ∧ j < i ∧ P j) ↔ w < m)
    {n : Nat} (hn : P i ∧ n = i + 1 ∨ ¬ P i ∧ n = m) (w : Nat) :
    (∃ j, w ≤ j ∧ j < i + 1 ∧ P j) ↔ w < n := by
  rcases hn with ⟨hp, rfl⟩ | ⟨hp, rfl⟩
  · exact ⟨fun ⟨j, h1, h2, _⟩ => by omega, fun hw => ⟨i, by omega, by omega, hp⟩⟩
  · rw [← h w]
    refine ⟨fun ⟨j, h1, h2, h3⟩ => ⟨j, h1, ?_, h3⟩, fun ⟨j, h1, h2, h3⟩ => ⟨j, h1, by omega, h3⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
    · exact h2
    · exact absurd h3 hp

/-- `addressed` of the model. -/
def isAddressed (a : Array Token) (j : Nat) : Bool :=
  after a j (.punct '&') ||
    (after a j (.punct '(') && row a (j + 1) [.punct ')'] && !after a (j - 1) .ident)

theorem isAddressed_eq (a : Array Token) (j : Nat) :
    isAddressed a j = addressed a.toList j := by
  simp only [isAddressed, addressed, after_eq, row_eq]

/-- `dialAt`, with what the passes say of the name at `i`. -/
def File.dialAt (f : File) (names : Names) (i : Nat) (m : Mark) (ok : Bool) (v : Var) :
    Option Dial :=
  if ok && decide (v.taken ≤ m.floor) then
    match f.dials names i with
    | none => none
    | some (t, z) =>
      match f.close i with
      | none => none
      | some b => some ⟨i, z, b, m.floor, decide (m.floor < v.seen), text f.tokens (i + 7),
          text f.tokens i, f.tokens[t + 4]?.bind Token.path?⟩
  else none

theorem File.Right.dialAt {f : File} (h : f.Right) {names : Names} (hn : names.Right f.tokens)
    {i : Nat} {t : Token} (ht : f.tokens.toList[i]? = some t) {v : Var}
    (hv : VarAt f.tokens.toList i t.text v) :
    f.dialAt names i (markAt f.tokens.toList i) (steady f.tokens.toList i) v =
      GoGrpcConn.dialAt f.tokens.toList i := by
  unfold File.dialAt GoGrpcConn.dialAt
  rw [h.dials hn, h.close]
  cases hd : Models.GoGrpcConn.dials f.tokens.toList i with
  | none => simp
  | some p =>
    obtain ⟨⟨t', ht', hk⟩, -⟩ := dials_row hd
    cases ht.symm.trans ht'
    cases hb : Models.GoScope.close f.tokens.toList i with
    | none => simp
    | some b =>
      have e1 : steady f.tokens.toList i = onlyRead f.tokens.toList i b := by
        rw [steady, hb, Option.any_some, ht, Option.any_some, onlyRead]
        congr 1
        funext j
        have : same f.tokens.toList i j = f.tokens.toList[j]?.any fun u => t.text == u.text := by
          simp [same, ht, hk]
        rw [this, GoGrpcConn.sets, Bool.not_not]
      have e2 : usedBefore f.tokens.toList i =
          decide (floorAt f.tokens.toList (i + 1) < v.seen) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, ← hv.seen, usedBefore, someFrom_iff]
        simp only [Bool.and_eq_true, Bool.not_eq_true', same_iff ht hk]
      have e3 : takenBefore f.tokens.toList i =
          decide (floorAt f.tokens.toList (i + 1) < v.taken) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, ← hv.taken, takenBefore, someFrom_iff]
        simp only [Bool.and_eq_true, Bool.not_eq_true', same_iff ht hk, and_assoc]
      simp only [e1, e2, e3, markAt, text_eq, literalAt, Array.getElem?_toList]
      congr 4
      · rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
        exact decide_eq_true_iff
      · cases f.tokens[p.1 + 4]? <;> rfl

/-- What the token at `i` adds to what is known of its name. -/
def File.step (f : File) (names : Names) (i : Nat) (m : Mark) (ok : Bool) (v : Var) : Var :=
  let bare := !after f.tokens i (.punct '.')
  let dials := if m.sets then [] else v.dials.dropWhile (·.dead i m.func)
  { seen := if bare then i + 1 else v.seen
    taken := if bare && isAddressed f.tokens i then i + 1 else v.taken
    dials := match f.dialAt names i m ok v with
      | some d => d :: dials
      | none => dials }

theorem VarAt.other {ts : List Token} {i : Nat} {x : List Char} {v : Var} (hv : VarAt ts i x v)
    (hx : ¬ TextIs ts i x) : VarAt ts (i + 1) x v where
  seen := last_succ hv.seen (.inr ⟨fun h => hx h.1, rfl⟩)
  taken := last_succ hv.taken (.inr ⟨fun h => hx h.1, rfl⟩)
  dials d hd := (hv.dials d hd).imp fun _ h => ⟨Nat.lt_succ_of_lt h.1, h.2⟩
  kept d a ha hax hd hj hl := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
    · exact hv.kept d a ha hax hd (fun j h1 h2 => hj j h1 (by omega)) (Dial.dead_succ hl)
    · exact absurd hax hx
  nodup := hv.nodup

theorem File.Right.step {f : File} (h : f.Right) {names : Names} (hn : names.Right f.tokens)
    {i : Nat} {t : Token} (ht : f.tokens.toList[i]? = some t) {v : Var}
    (hv : VarAt f.tokens.toList i t.text v) :
    VarAt f.tokens.toList (i + 1) t.text
      (f.step names i (markAt f.tokens.toList i) (steady f.tokens.toList i) v) := by
  have hx : TextIs f.tokens.toList i t.text := ⟨t, ht, rfl⟩
  have hsub : (if GoGrpcConn.sets f.tokens.toList i then [] else
      v.dials.dropWhile (·.dead i (funcAt f.tokens.toList i))).Sublist v.dials := by
    split
    · exact List.nil_sublist _
    · exact List.dropWhile_sublist _
  have hs : (markAt f.tokens.toList i).sets = GoGrpcConn.sets f.tokens.toList i := rfl
  have hf : (markAt f.tokens.toList i).func = funcAt f.tokens.toList i := rfl
  constructor
  · refine last_succ hv.seen ?_
    simp only [File.step, after_eq]
    cases After f.tokens.toList i (.punct '.')
    · exact .inl ⟨⟨hx, rfl⟩, rfl⟩
    · exact .inr ⟨fun h => (by cases h.2), rfl⟩
  · refine last_succ hv.taken ?_
    simp only [File.step, after_eq, isAddressed_eq]
    cases After f.tokens.toList i (.punct '.')
    · cases addressed f.tokens.toList i
      · exact .inr ⟨fun h => (by cases h.2.2), rfl⟩
      · exact .inl ⟨⟨hx, rfl, rfl⟩, rfl⟩
    · exact .inr ⟨fun h => (by cases h.2.1), rfl⟩
  · intro d
    simp only [File.step, h.dialAt hn ht hv, hs, hf]
    have old (hd : d ∈ v.dials) : ∃ a < i + 1, TextIs f.tokens.toList a t.text ∧
        GoGrpcConn.dialAt f.tokens.toList a = some d :=
      (hv.dials d hd).imp fun _ h => ⟨Nat.lt_succ_of_lt h.1, h.2⟩
    cases hd : GoGrpcConn.dialAt f.tokens.toList i with
    | none => exact fun hm => old (hsub.subset hm)
    | some e =>
      intro hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨i, Nat.lt_succ_self i, hx, hd⟩
      · exact old (hsub.subset hm)
  · intro d a ha hax hd hj hl
    simp only [File.step, h.dialAt hn ht hv, hs, hf]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
    · have hl := Dial.dead_succ hl
      have hm := hv.kept d a ha hax hd (fun j h1 h2 => hj j h1 (Nat.lt_succ_of_lt h2)) hl
      rw [hj i ha (Nat.lt_succ_self i) hx]
      have hm : d ∈ v.dials.dropWhile (·.dead i (funcAt f.tokens.toList i)) := by
        rw [← List.takeWhile_append_dropWhile (p := (·.dead i (funcAt f.tokens.toList i)))
          (l := v.dials)] at hm
        refine (List.mem_append.1 hm).resolve_left fun hm => ?_
        rw [List.all_eq_true.1 (List.all_takeWhile) d hm] at hl
        cases hl
      cases GoGrpcConn.dialAt f.tokens.toList i with
      | none => exact hm
      | some e => exact .tail _ hm
    · rw [hd]
      exact .head _
  · simp only [File.step, h.dialAt hn ht hv, hs, hf]
    have hp := hv.nodup.sublist hsub
    cases hd : GoGrpcConn.dialAt f.tokens.toList i with
    | none => exact hp
    | some e =>
      refine List.Pairwise.cons (fun d hm => ?_) hp
      obtain ⟨a, ha, -, hd'⟩ := hv.dials d (hsub.subset hm)
      obtain ⟨_, _, _, -, -, -, h1, -⟩ := dialAt_parts hd
      obtain ⟨_, _, _, -, -, -, h2, -⟩ := dialAt_parts hd'
      omega

/-- The one statement that the use at `u` can take, among `one` and the list, or none if there are
two. `one` is a statement found before, which the use can take. -/
def onlyTaken (u func : Nat) : List Dial → (one : Option Dial) → Option Dial
  | [], one => one
  | d :: ds, one =>
    if d.takes u func then
      match one with
      | none => onlyTaken u func ds (some d)
      | some _ => none
    else onlyTaken u func ds one

theorem onlyTaken_eq (u func : Nat) (l : List Dial) (one : Option Dial) :
    onlyTaken u func l one = match one.toList ++ l.filter (·.takes u func) with
      | [d] => some d
      | _ => none := by
  induction l generalizing one with
  | nil => cases one <;> rfl
  | cons d l ih =>
    unfold onlyTaken
    split
    · rename_i hd
      rw [List.filter_cons, ite_eq_left hd]
      cases one with
      | none => exact ih (some d)
      | some e => rfl
    · rename_i hd
      rw [List.filter_cons, ite_eq_right hd]
      exact ih one

/-- The only statement that the use at `u` can take. -/
def Var.dial (v : Var) (u func : Nat) : Option Dial :=
  onlyTaken u func v.dials none

/-- `connection` of the model. -/
def File.connection (f : File) (constructor : Option Stretch) (u func : Nat) (v : Var) :
    Option Entry :=
  if after f.tokens u (.punct '.') then none
  else match v.dial u func with
    | some ⟨_, _, _, _, _, some dial, some conn, some key⟩ =>
      match text f.tokens u with
      | some use => some (.connection dial conn key constructor use)
      | none => none
    | _ => none

theorem one_dial {ts : List Token} {u : Nat} {t : Token} (ht : ts[u]? = some t) {v : Var}
    (hv : VarAt ts u t.text v) (hu : After ts u (.punct '.') = false) :
    match v.dial u (funcAt ts u) with
    | some d => ∃ a, one ts (holds ts u) = some a ∧ dialAt ts a = some d
    | none => one ts (holds ts u) = none := by
  have mem (d : Dial) : d ∈ v.dials.filter (·.takes u (funcAt ts u)) ↔
      ∃ a, holds ts u a = true ∧ dialAt ts a = some d := by
    rw [List.mem_filter]
    constructor
    · rintro ⟨hm, hk⟩
      obtain ⟨a, ha, hax, hd⟩ := hv.dials d hm
      refine ⟨a, holds_iff.2 ⟨?_, hu, d, hd, hk⟩, hd⟩
      obtain ⟨_, _, _, hd, -⟩ := dialAt_parts hd
      obtain ⟨⟨x, hx, hi⟩, -⟩ := dials_row hd
      obtain ⟨y, hy, he⟩ := hax
      cases hx.symm.trans hy
      exact (same_iff hx hi).2 ⟨t, ht, he.symm⟩
    · rintro ⟨a, ha, hd⟩
      obtain ⟨hs, -, e, he, hk⟩ := holds_iff.1 ha
      cases hd.symm.trans he
      obtain ⟨t', z, b, hd', hb, hr, -, hz, hf, -⟩ := dialAt_parts hd
      obtain ⟨⟨x, hx, hi⟩, haz⟩ := dials_row hd'
      obtain ⟨y, hy, hxy⟩ := (same_iff hx hi).1 hs
      cases ht.symm.trans hy
      have hk' := hk
      simp only [Dial.takes, Bool.and_eq_true, decide_eq_true_eq, hz, hf] at hk
      simp only at haz
      refine ⟨hv.kept d a (by omega) ⟨x, hx, hxy.symm⟩ hd (fun j h1 h2 h3 => ?_)
        (Dial.dead_of_takes hk'), hk'⟩
      · have := allFrom_iff.1 hr j (by omega) (by omega)
        rw [(same_iff hx hi).2 (hxy ▸ h3)] at this
        simpa [sets] using this
  have start {a : Nat} {d : Dial} (h : dialAt ts a = some d) : d.start = a := by
    obtain ⟨_, _, _, -, -, -, h, -⟩ := dialAt_parts h
    exact h
  have ex {a : Nat} (h : holds ts u a = true) : ∃ d, dialAt ts a = some d :=
    (holds_iff.1 h).2.2.imp fun _ h => h.1
  have nodup := hv.nodup.filter (·.takes u (funcAt ts u))
  unfold Var.dial
  rw [onlyTaken_eq, Option.toList_none, List.nil_append]
  generalize v.dials.filter (·.takes u (funcAt ts u)) = l at mem nodup
  match l, mem, nodup with
  | [], mem, _ =>
    refine Option.eq_none_iff_forall_ne_some.2 fun a ha => ?_
    have ha := (one_eq_some_iff.1 ha).2.1
    obtain ⟨d, hd⟩ := ex ha
    exact absurd ((mem d).2 ⟨a, ha, hd⟩) List.not_mem_nil
  | [d], mem, _ =>
    obtain ⟨a, ha, hd⟩ := (mem d).1 (.head _)
    refine ⟨a, one_eq_some_iff.2 ⟨?_, ha, fun b _ hb => ?_⟩, hd⟩
    · obtain ⟨_, _, _, hd, -⟩ := dialAt_parts hd
      obtain ⟨⟨x, hx, -⟩, -⟩ := dials_row hd
      exact (List.getElem?_eq_some_iff.1 hx).1
    · obtain ⟨e, he⟩ := ex hb
      cases List.mem_singleton.1 ((mem e).2 ⟨b, hb, he⟩)
      exact (start he).symm.trans (start hd)
  | d :: e :: l, mem, nodup =>
    refine Option.eq_none_iff_forall_ne_some.2 fun a ha => ?_
    obtain ⟨-, -, hu⟩ := one_eq_some_iff.1 ha
    have all (x : Dial) (hx : x ∈ d :: e :: l) : x.start = a := by
      obtain ⟨b, hb, hd⟩ := (mem x).1 hx
      rw [start hd]
      refine hu b ?_ hb
      obtain ⟨_, _, _, hd, -⟩ := dialAt_parts hd
      obtain ⟨⟨x, hx, -⟩, -⟩ := dials_row hd
      exact (List.getElem?_eq_some_iff.1 hx).1
    exact absurd ((all d (.head _)).trans (all e (.tail _ (.head _))).symm)
      ((List.pairwise_cons.1 nodup).1 e (.head _))

theorem File.connection_eq {f : File} {u : Nat} {t : Token} (ht : f.tokens.toList[u]? = some t)
    {v : Var} (hv : VarAt f.tokens.toList u t.text v) (c : Option Stretch) :
    f.connection c u (funcAt f.tokens.toList u) v =
      Models.GoGrpcConn.connection f.tokens.toList c u := by
  unfold File.connection Models.GoGrpcConn.connection
  rw [after_eq, text_eq]
  cases hu : After f.tokens.toList u (.punct '.')
  · have := one_dial ht hv hu
    simp only [Bool.false_eq_true, ite_false]
    generalize v.dial u (funcAt f.tokens.toList u) = o at this
    cases o with
    | none => simp only at this; rw [this]; rfl
    | some d =>
      obtain ⟨a, ha, hd⟩ := this
      obtain ⟨t, z, b, h1, -, -, -, -, -, h2, h3, h4⟩ := dialAt_parts hd
      obtain ⟨_, _, _, _, _, x, y, k⟩ := d
      simp only at h2 h3 h4
      rw [ha]
      simp only [Option.bind_eq_bind, Option.bind_some, h1, ← h2, ← h3, ← h4]
      cases x <;> cases y <;> cases k <;> cases textAt f.tokens.toList u <;> rfl
  · have : one f.tokens.toList (holds f.tokens.toList u) = none := by
      refine Option.eq_none_iff_forall_ne_some.2 fun a ha => ?_
      have := (holds_iff.1 (one_eq_some_iff.1 ha).2.1).2.1
      rw [hu] at this
      cases this
    rw [this]
    rfl

/-- `rawReceiver` of the model. -/
def File.rawReceiver (f : File) (u : Nat) : Bool :=
  let a := f.tokens
  row a u [.ident, .punct '.'] &&
    ((row a (u + 2) [.word "Invoke"] && isCalled a (u + 2) && (f.argument (u + 4) 3).isSome) ||
      (row a (u + 2) [.word "NewStream"] && isCalled a (u + 2) && (f.argument (u + 4) 2).isSome))

theorem at_some {ts : List Token} {i : Nat} {p : Pat} {ps : List Pat}
    (h : At ts i (p :: ps) = true) : ∃ x, textAt ts i = some x := by
  cases ht : ts[i]? with
  | none =>
    rw [At, List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 ht)] at h
    cases h
  | some t => exact ⟨_, by rw [textAt, ht]; rfl⟩

theorem File.Right.rawReceiver {f : File} (h : f.Right) (u : Nat) :
    f.rawReceiver u = Models.GoGrpcConn.rawReceiver f.tokens.toList u := by
  have two : At f.tokens.toList u [.ident, .punct '.'] =
      (At f.tokens.toList u [.ident] && At f.tokens.toList (u + 1) [.punct '.']) := by
    unfold At
    cases ht : f.tokens.toList[u]? with
    | none => rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 ht)]; rfl
    | some t => rw [drop_of_getElem? ht]; simp [Row]
  have key (p q : Bool) (o : Option Stretch) (g : Stretch → Models.GoGrpcClient.Entry)
      (ho : q = true → ∃ x, o = some x) :
      (if p && q then o.map g else none).isSome = (p && q) := by
    cases p <;> cases q <;> simp
    obtain ⟨x, rfl⟩ := ho rfl
    rfl
  unfold File.rawReceiver Models.GoGrpcConn.rawReceiver Models.GoGrpcClient.rawAt
  rw [key]
  · simp only [row_eq, two, isCalled_eq, h.argument, After,
      show u + 2 - 1 = u + 1 from rfl, Nat.zero_lt_succ, decide_true, Bool.true_and, Bool.and_assoc]
  · intro hq
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hq
    rcases hq with hq | hq <;> exact at_some hq.1.1

/-- `said` of the model in a file that imports grpc. -/
def File.said (f : File) (constructor : Option Stretch) (u func : Nat) (v : Var) (named : Bool) :
    Option Entry :=
  match if named then f.connection constructor u func v else none with
  | some e => some e
  | none =>
    match text f.tokens u with
    | some use => some (.gap constructor use)
    | none => none

/-- `useAt` of the model in a file that imports grpc. -/
def File.useAt (f : File) (u : Nat) (m : Mark) (v : Var) : Option Entry :=
  if m.built then f.said (text f.tokens (u - 2)) u m.func v (row f.tokens u [.ident, .punct ')'])
  else if f.rawReceiver u then f.said none u m.func v true
  else none

theorem File.Right.useAt {f : File} (h : f.Right) (hi : importsGrpc f.tokens.toList = true)
    {u : Nat} {t : Token} (ht : f.tokens.toList[u]? = some t) {v : Var}
    (hv : VarAt f.tokens.toList u t.text v) :
    f.useAt u (markAt f.tokens.toList u) v = Models.GoGrpcConn.useAt f.tokens.toList u := by
  have hs (c : Option Stretch) (b : Bool) : f.said c u (funcAt f.tokens.toList u) v b =
      Models.GoGrpcConn.said f.tokens.toList c u b := by
    unfold File.said Models.GoGrpcConn.said
    rw [File.connection_eq ht hv, hi, text_eq]
    generalize (if b then Models.GoGrpcConn.connection f.tokens.toList c u else none) = o
    cases o
    · cases textAt f.tokens.toList u <;> rfl
    · rfl
  simp only [File.useAt, Models.GoGrpcConn.useAt, markAt, hs, text_eq, row_eq, h.rawReceiver]

/-- `mainAt` of the model. -/
def mainEntry (a : Array Token) (i : Nat) : Option Entry :=
  if i == 1 && row a 0 [.word "package", .word "main"] then
    match text a 1 with
    | some p => some (.main p)
    | none => none
  else none

theorem mainEntry_eq (a : Array Token) (i : Nat) : mainEntry a i = mainAt a.toList i := by
  unfold mainEntry mainAt
  rw [row_eq, text_eq]
  cases textAt a.toList 1 <;> rfl

/-- `e` before `out`, if it is there. -/
def cons (e : Option Entry) (out : List Entry) : List Entry :=
  match e with
  | some e => e :: out
  | none => out

theorem cons_eq (e : Option Entry) (out : List Entry) : cons e out = e.toList ++ out := by
  cases e <;> rfl

/-- What the file states from `i` on, last first, before `out`. -/
def File.scan (f : File) (names : Names) : List (Mark × Bool) → (i : Nat) →
    Std.HashMap (List Char) Var → List Entry → List Entry
  | [], _, _, out => out
  | (m, ok) :: rest, i, vars, out =>
    match f.tokens[i]? with
    | none => out
    | some t =>
      let v := vars.getD t.text {}
      let out := cons (mainEntry f.tokens i) (cons (f.useAt i m v) out)
      f.scan names rest (i + 1) (vars.insert t.text (f.step names i m ok v)) out

theorem File.Right.scan {f : File} (h : f.Right) {names : Names} (hn : names.Right f.tokens)
    (hi : importsGrpc f.tokens.toList = true) (n i : Nat) (hl : i + n = f.tokens.size)
    (vars : Std.HashMap (List Char) Var) (out : List Entry)
    (hv : ∀ x, VarAt f.tokens.toList i x (vars.getD x {})) :
    f.scan names ((List.range' i n).map (factAt f.tokens.toList)) i vars out =
      ((List.range' i n).flatMap (entriesAt f.tokens.toList)).reverse ++ out := by
  induction n generalizing i vars out with
  | zero => simp [File.scan]
  | succ n ih =>
    have ha : f.tokens[i]? = some (f.tokens[i]'(by omega)) := by simp
    have ht : f.tokens.toList[i]? = some (f.tokens[i]'(by omega)) := by
      rw [Array.getElem?_toList, ha]
    have hvt := hv (f.tokens[i]'(by omega)).text
    simp only [List.range'_succ, List.map_cons, factAt, File.scan, ha, h.useAt hi ht hvt,
      mainEntry_eq, cons_eq]
    refine (ih (i + 1) (by omega) _ _ fun x => ?_).trans ?_
    · rw [Std.HashMap.getD_insert]
      split
      · rename_i hx
        cases beq_iff_eq.1 hx
        exact h.step hn ht hvt
      · rename_i hx
        refine (hv x).other fun ⟨t, ht', hx'⟩ => hx ?_
        cases ht.symm.trans ht'
        exact beq_iff_eq.2 hx'
    · rw [List.flatMap_cons, List.reverse_append, entriesAt, List.reverse_append]
      cases Models.GoGrpcConn.useAt f.tokens.toList i <;> cases mainAt f.tokens.toList i <;> simp

end GoGrpcConn
