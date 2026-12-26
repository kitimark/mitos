module

public import Plugins.GoGrpcServer.Forwards

@[expose] public section

/-!
# The entries

`Flow.entries` answers at each position with a few reads. `entries_model` says that the entries are
the model's, in the same order.
-/

namespace GoGrpcServer

open Models.GoLex Models.GoPattern Models.GoScope Models.GoGrpcServer
open Shared.Go (readTokens readTokens_eq size size_eq)

/-- The number of `cs`, added to `o`. -/
def charsGo : List Char → Nat → Nat
  | [], o => o
  | _ :: cs, o => charsGo cs (o + 1)

theorem charsGo_eq (cs : List Char) (o : Nat) : charsGo cs o = o + cs.length := by
  induction cs generalizing o with
  | nil => simp [charsGo]
  | cons c cs ih => rw [charsGo, ih, List.length_cons]; omega

def namedF (a : Array Token) (r : Nat) : Bool :=
  match a[r]? with
  | some t => wRegister.isPrefixOf t.text && wServer.isSuffixOf t.text &&
      decide (14 < charsGo t.text 0)
  | none => false

def Flow.qualified (x : Flow) (r : Nat) : Bool :=
  let a := x.n.s.b.a
  decide (2 ≤ r) && I a (r - 2) && !PB a (r - 2) '.' && clean a x.n.packages (r - 2)

/-- The entry for the call or the use of a `Register…Server` at `r`, which is not declared there. -/
def Flow.registration (x : Flow) (r : Nat) (n : Stretch) : Entry :=
  let a := x.n.s.b.a
  if calledF a r then
    if PB a r '.' then
      if x.qualified r then
        match textF a (r - 2) with
        | some q => .registration (some q) n
        | none => .registrationGap n
      else .registrationGap n
    else if clean a x.n.functions r then .registration none n
    else .registrationGap n
  else .registrationGap n

/-- The type of the last argument of the call at `r`. -/
def Flow.handles (x : Flow) (r : Nat) : Option Nat :=
  let a := x.n.s.b.a
  match x.n.s.b.comma (r + 2) with
  | some c =>
    match x.n.literal (c + 1) with
    | some (t, z) => if isLastF a z then some t else none
    | none => if isLastF a (c + 1) then x.T.getD (c + 1) none else none
  | none => none

def Flow.handler (x : Flow) (r : Nat) (n : Stretch) : Entry :=
  let a := x.n.s.b.a
  match x.handles r with
  | some t =>
    match textF a t with
    | some u => .handler n (if PB a t '.' then textF a (t - 2) else none) u
    | none => .handlerGap n
  | none => .handlerGap n

/-- The type before the bracket of a receiver at `t`. -/
def receiverF (a : Array Token) (t : Nat) : Bool :=
  I a t && P a (t + 1) ')' &&
    ((decide (4 ≤ t) && P a (t - 1) '*' && I a (t - 2) && P a (t - 3) '(' && W a (t - 4) wFunc) ||
      (decide (3 ≤ t) && I a (t - 1) && P a (t - 2) '(' && W a (t - 3) wFunc) ||
      (decide (3 ≤ t) && P a (t - 1) '*' && P a (t - 2) '(' && W a (t - 3) wFunc) ||
      (decide (2 ≤ t) && P a (t - 1) '(' && W a (t - 2) wFunc))

def exportedF (a : Array Token) (i : Nat) : Bool :=
  match a[i]? with
  | some t => match t.text with
    | c :: _ => c.isUpper
    | [] => false
  | none => false

def startsResultF (a : Array Token) (i : Nat) : Bool := PB a i '(' || PB a i ','

def isErrorF (a : Array Token) (z : Nat) : Bool :=
  WB a z wError && (startsResultF a (z - 1) ||
    (decide (0 < z - 1) && I a (z - 1 - 1) && !W a (z - 1 - 1) wChan && startsResultF a (z - 2)))

def Base.failsLast (x : Base) (e : Nat) : Bool :=
  W x.a (e + 1) wError || (P x.a (e + 1) '(' &&
    match x.close (e + 2) with
    | some z => isErrorF x.a z || (PB x.a z ',' && isErrorF x.a (z - 1))
    | none => false)

def Flow.method (x : Flow) (m : Nat) (n : Stretch) : Option Entry :=
  let a := x.n.s.b.a
  if decide (2 ≤ m) && P a (m - 1) ')' && P a (m + 1) '(' && exportedF a m &&
      receiverF a (m - 2) then
    match x.n.s.b.close (m + 2) with
    | some e =>
      if x.n.s.b.failsLast e then
        match x.package, textF a (m - 2) with
        | some p, some t => some (.method p t n)
        | _, _ => none
      else none
    | none => none
  else none

def Flow.loose (x : Flow) (r : Nat) : Bool :=
  let a := x.n.s.b.a
  W a r wService && PB a r '.' && !(P a (r + 1) '(' && P a (r + 2) ')') && !x.forwards r

/-- The entries at `i`, before `l`. -/
def Flow.entries (x : Flow) (i : Nat) (l : List Entry) : List Entry :=
  let a := x.n.s.b.a
  match a[i]? with
  | none => l
  | some t =>
    let n : Stretch := (t.start, t.text)
    let l := match (if t.kind == .ident then x.method i n else none) with
      | some e => e :: l
      | none => l
    if namedF a i then
      if x.n.s.declared i then l
      else if calledF a i then x.registration i n :: x.handler i n :: l
      else x.registration i n :: l
    else if x.loose i then .registrationGap n :: l
    else l

def fieldF (name : String) (s : Stretch) : Mitos.Field :=
  { name := name, span := { start := s.1, len := size s.2 0 }, text := String.ofList s.2 }

def observationF : Entry → Mitos.Observation
  | .registration none r => { type := "grpc.registration", fields := [fieldF "register" r] }
  | .registration (some q) r =>
    { type := "grpc.registration", fields := [fieldF "package" q, fieldF "register" r] }
  | .registrationGap r =>
    { type := "grpc.registration-gap", fields := [fieldF "register" r] }
  | .handler r none t =>
    { type := "grpc.handler", fields := [fieldF "register" r, fieldF "type" t] }
  | .handler r (some q) t =>
    { type := "grpc.handler"
      fields := [fieldF "register" r, fieldF "package" q, fieldF "type" t] }
  | .handlerGap r => { type := "grpc.handler-gap", fields := [fieldF "register" r] }
  | .method p t m =>
    { type := "go.method", fields := [fieldF "package" p, fieldF "type" t, fieldF "method" m] }

def Flow.go (x : Flow) : Nat → List Entry → List Entry
  | 0, l => l
  | i + 1, l => x.go i (x.entries i l)

def entries (s : List Char) : List Entry :=
  let x := flow (names (scopes (base (readTokens s))))
  x.go x.n.s.b.a.size []

def run (s : String) : List Mitos.Observation := (entries s.toList).map observationF

/-! ## The handler of a call -/

theorem literal_not_last {x : Base} {p : Nat} {r : Nat × Nat}
    (hl : (names (scopes x)).literal p = some r) :
    isLastF x.a p = false ∧ x.a[p]?.any isClose = false := by
  unfold Names.literal at hl
  dsimp only [s_names, b_scopes] at hl
  rw [Option.ite_none_right_eq_some] at hl
  obtain ⟨h1, h2⟩ := hl
  have h3 : P x.a p '&' = true ∨ (I x.a p = true ∧ (P x.a (p + 1) '{' = true ∨
      P x.a (p + 1) '.' = true)) := by
    by_cases hc : P x.a p '&' = true
    · exact .inl hc
    · simp only [hc, Bool.false_eq_true, ite_false] at h1 h2
      refine .inr ⟨h1, ?_⟩
      by_cases h4 : P x.a (p + 1) '{' = true
      · exact .inl h4
      · simp only [h4, Bool.false_eq_true, ite_false] at h2
        rw [Option.ite_none_right_eq_some] at h2
        simp only [Bool.and_eq_true] at h2
        exact .inr h2.1.1.1.1.1
  constructor
  · unfold isLastF
    rcases h3 with hc | ⟨-, h4 | h4⟩
    · simp only [hc, ite_true] at h1
      cases hq : P x.a (p + 1) ')' with
      | true => rw [P_not_I hq] at h1; cases h1
      | false =>
        cases hq : P x.a (p + 1) ',' with
        | true => rw [P_not_I hq] at h1; cases h1
        | false => rfl
    · rw [P_ne h4 (by decide), P_ne h4 (by decide)]; rfl
    · rw [P_ne h4 (by decide), P_ne h4 (by decide)]; rfl
  · cases hx : x.a[p]? with
    | none => rfl
    | some u =>
      rcases h3 with hc | ⟨hc, -⟩
      · simp only [P, hx, Bool.and_eq_true, beq_iff_eq] at hc
        simp [isClose, Token.isPunct, hc]
      · simp only [I, hx, beq_iff_eq] at hc
        simp [isClose, Token.isPunct, hc]

theorem handles_iff {x : Base} (h : x.Ok) (r t : Nat) :
    handles x.a.toList r t = true ↔ ∃ c, x.comma (r + 2) = some c ∧
    x.a[c + 1]?.any isClose = false ∧
    ((∃ z, (names (scopes x)).literal (c + 1) = some (t, z) ∧ isLastF x.a z = true) ∨
      (isLastF x.a (c + 1) = true ∧ someFrom (fun v => setTo x.a.toList (c + 1) (c + 1) v t ||
        receives x.a.toList (c + 1) (c + 1) v t) 0 (c + 1) = true)) := by
  unfold handles
  simp only [argument, ← h.comma, Array.getElem?_toList, Option.any_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, literal_eq h, ← isLastF_eq, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨a, ⟨c, hc, ha⟩, hb⟩
    split at ha
    · cases ha
    · rename_i hn
      cases ha
      exact ⟨c, hc, by rw [← Bool.not_eq_true, Option.any_eq_true]; exact hn, hb⟩
  · rintro ⟨c, hc, hn, hb⟩
    exact ⟨c + 1, ⟨c, hc, ite_eq_right (by rw [← Option.any_eq_true, hn]; simp)⟩, hb⟩

theorem handles_lt {x : Base} (h : x.Ok) {r t : Nat} (ht : handles x.a.toList r t = true) :
    t < x.a.toList.length := by
  rw [Array.length_toList]
  obtain ⟨c, -, -, ⟨z, hz, -⟩ | ⟨-, hs⟩⟩ := (handles_iff h r t).1 ht
  · have := literal_bounds ((literal_eq h _ _ _).2 hz)
    omega
  · obtain ⟨v, -, -, hv⟩ := someFrom_iff.1 hs
    rw [Bool.or_eq_true] at hv
    rcases hv with hv | hv
    · simp only [setTo, Bool.and_eq_true, Option.any_eq_true] at hv
      obtain ⟨-, z, hz, -⟩ := hv
      have := literal_bounds hz
      omega
    · simp only [receives, Bool.and_eq_true, At_cons, fit_ident] at hv
      have := hv.1.1.2.1
      cases hx : x.a[t]? with
      | none => simp [I, hx] at this
      | some u => exact (Array.getElem?_eq_some_iff.1 hx).1

theorem handles_eq {x : Base} (h : x.Ok) (r : Nat) :
    (flow (names (scopes x))).handles r = one x.a.toList (handles x.a.toList r) := by
  apply Option.ext
  intro t
  have e : one x.a.toList (handles x.a.toList r) = some t ↔ handles x.a.toList r t = true ∧
      ∀ t', handles x.a.toList r t' = true → t' = t := by
    rw [one_eq_some_iff]
    exact ⟨fun h1 => ⟨h1.2.1, fun t' ht => h1.2.2 t' (handles_lt h ht) ht⟩,
      fun h1 => ⟨handles_lt h h1.1, h1.1, fun t' _ ht => h1.2 t' ht⟩⟩
  rw [e]
  simp only [handles_iff h]
  unfold Flow.handles
  simp only [n_flow, s_names, b_scopes]
  cases hc : x.comma (r + 2) with
  | none => simp
  | some c =>
    simp only [Option.some.injEq, exists_eq_left']
    cases hl : (names (scopes x)).literal (c + 1) with
    | some p =>
      obtain ⟨t0, z0⟩ := p
      obtain ⟨h1, h2⟩ := literal_not_last hl
      simp only [h1, h2, Bool.false_eq_true, false_and, or_false, true_and, Option.some.injEq,
        Prod.mk.injEq]
      refine Option.ite_none_right_eq_some.trans ?_
      rw [Option.some.injEq]
      constructor
      · rintro ⟨h3, rfl⟩
        exact ⟨⟨z0, ⟨rfl, rfl⟩, h3⟩, fun t' ⟨_, ⟨e1, _⟩, _⟩ => e1.symm⟩
      · rintro ⟨⟨z, ⟨rfl, rfl⟩, h3⟩, -⟩
        exact ⟨h3, rfl⟩
    | none =>
      simp only [reduceCtorEq, false_and, exists_false, false_or]
      refine Option.ite_none_right_eq_some.trans ?_
      constructor
      · rintro ⟨h1, h2⟩
        have hlt : c + 1 < x.a.size := by
          rcases Nat.lt_or_ge (c + 1) x.a.size with h3 | h3
          · exact h3
          · have e1 : ∀ d, P x.a (c + 1 + 1) d = false := fun d => by
              simp [P, Array.getElem?_eq_none (show x.a.size ≤ c + 1 + 1 by omega)]
            simp [isLastF, e1] at h1
        have h3 := (slots_iff h hlt t).1 h2
        refine ⟨⟨?_, h1, h3.2.1⟩, fun t' ht => h3.2.2 t' ht.2.2⟩
        obtain ⟨-, y, ⟨u, hu, hk, -⟩, -⟩ := (slots_spec h hlt t).1 h2
        simp [hu, isClose, Token.isPunct, hk]
      · rintro ⟨⟨h0, h1, h2⟩, h3⟩
        have hlt : c + 1 < x.a.size := by
          rcases Nat.lt_or_ge (c + 1) x.a.size with h3 | h3
          · exact h3
          · have e1 : ∀ d, P x.a (c + 1 + 1) d = false := fun d => by
              simp [P, Array.getElem?_eq_none (show x.a.size ≤ c + 1 + 1 by omega)]
            simp [isLastF, e1] at h1
        exact ⟨h1, (slots_iff h hlt t).2 ⟨(isLastF_eq _ _).symm.trans h1, h2,
          fun t' ht => h3 t' ⟨h0, h1, ht⟩⟩⟩

/-! ## The entries are the model's -/

theorem namedF_eq (a : Array Token) (r : Nat) :
    namedF a r = named a.toList r "Register" "Server" := by
  unfold namedF named
  rw [Array.getElem?_toList, s_register, s_server]
  cases a[r]? with
  | none => rfl
  | some t =>
    simp only [Option.any_some, charsGo_eq, Nat.zero_add]
    rfl

theorem service_not_named {a : Array Token} {r : Nat} (hw : W a r wService = true) :
    namedF a r = false := by
  unfold W at hw
  unfold namedF
  cases hx : a[r]? with
  | none => rfl
  | some t =>
    simp only [hx, Bool.and_eq_true, beq_iff_eq] at hw
    simp only [hw.2]
    decide

theorem exportedF_eq (a : Array Token) (i : Nat) : exportedF a i = exported a.toList i := by
  unfold exportedF exported
  rw [Array.getElem?_toList]
  cases a[i]? with
  | none => rfl
  | some t =>
    simp only [Option.any_some]
    cases t.text <;> rfl

theorem receiverF_eq (a : Array Token) (t : Nat) : receiverF a t = receiver a.toList t := by
  rw [Bool.eq_iff_iff]
  unfold receiverF receiver
  simp only [At_cons, At_nil, fit_word, fit_punct, fit_ident, Bool.and_true, s_func,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  match t with
  | 0 => simp
  | 1 => simp
  | 2 => simp; grind
  | 3 => simp; grind
  | s + 4 => simp; grind

theorem startsResultF_eq (a : Array Token) (i : Nat) :
    startsResultF a i = startsResult a.toList i := by
  simp only [startsResultF, startsResult, After_punct]

theorem isErrorF_eq (a : Array Token) (z : Nat) : isErrorF a z = isError a.toList z := by
  simp only [isErrorF, isError, After_word, After_ident, startsResultF_eq, s_error, s_chan, WB]
  cases decide (0 < z - 1) <;> simp

theorem failsLast_eq {x : Base} (h : x.Ok) (e : Nat) : x.failsLast e = failsLast x.a.toList e := by
  unfold Base.failsLast failsLast
  simp only [At_cons, At_nil, fit_word, fit_punct, Bool.and_true, s_error, ← h.close, After_punct,
    isErrorF_eq]
  cases x.close (e + 2) <;> rfl

theorem textAt_some {x : Base} {i : Nat} (hi : i < x.a.size) :
    textAt x.a.toList i = some (x.a[i].start, x.a[i].text) := by
  simp [textAt, Array.getElem?_eq_getElem hi]

theorem I_lt {a : Array Token} {i : Nat} (hi : I a i = true) : i < a.size := by
  cases hx : a[i]? with
  | none => simp [I, hx] at hi
  | some u => exact (Array.getElem?_eq_some_iff.1 hx).1

theorem method_eq {x : Base} (h : x.Ok) {i : Nat} (hi : i < x.a.size) :
    (if x.a[i].kind == .ident then
      (flow (names (scopes x))).method i (x.a[i].start, x.a[i].text) else none) =
      methodAt x.a.toList i := by
  have hI : (x.a[i].kind == .ident) = I x.a i := by simp [I, Array.getElem?_eq_getElem hi]
  have hp : (flow (names (scopes x))).package = packageName x.a.toList := by
    simp only [packageName, At_cons, At_nil, fit_word, fit_ident, Bool.and_true, s_package, flow,
      textF_eq]
    rfl
  have hc : (decide (2 ≤ i) && P x.a (i - 1) ')' && P x.a (i + 1) '(' && exportedF x.a i &&
      receiverF x.a (i - 2) && I x.a i) = (decide (2 ≤ i) && receiver x.a.toList (i - 2) &&
        At x.a.toList i [.ident, .punct '('] && exported x.a.toList i) := by
    rw [← receiverF_eq, ← exportedF_eq, Bool.eq_iff_iff]
    simp only [At_cons, At_nil, fit_punct, fit_ident, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      exact ⟨⟨⟨h1, h5⟩, h6, h3⟩, h4⟩
    · rintro ⟨⟨⟨h1, h5⟩, h6, h3⟩, h4⟩
      refine ⟨⟨⟨⟨⟨h1, ?_⟩, h3⟩, h4⟩, h5⟩, h6⟩
      simp only [receiverF, Bool.and_eq_true] at h5
      have := h5.1.2
      rwa [show i - 2 + 1 = i - 1 by omega] at this
  have hm : methodAt x.a.toList i = if (decide (2 ≤ i) && receiver x.a.toList (i - 2) &&
        At x.a.toList i [.ident, .punct '('] && exported x.a.toList i) = true then
      (x.close (i + 2)).bind (fun e => if x.failsLast e then
        (packageName x.a.toList).bind fun p => (textAt x.a.toList (i - 2)).bind fun t =>
          (textAt x.a.toList i).map (.method p t) else none) else none := by
    unfold methodAt
    simp only [← h.close]
    generalize (decide (2 ≤ i) && receiver x.a.toList (i - 2) &&
        At x.a.toList i [.ident, .punct '('] && exported x.a.toList i) = c
    cases c with
    | false => simp
    | true =>
      cases x.close (i + 2) with
      | none => simp
      | some e => simp [failsLast_eq h]
  rw [hm, ← hc, hI]
  unfold Flow.method
  simp only [n_flow, s_names, b_scopes, hp, textF_eq, textAt_some hi]
  cases I x.a i with
  | false => simp
  | true =>
    simp only [ite_true, Bool.and_true]
    generalize (decide (2 ≤ i) && P x.a (i - 1) ')' && P x.a (i + 1) '(' && exportedF x.a i &&
      receiverF x.a (i - 2)) = c
    cases c with
    | false => rfl
    | true =>
      simp only [ite_true]
      cases x.close (i + 2) with
      | none => rfl
      | some e =>
        simp only [Option.bind_some]
        cases x.failsLast e with
        | false => rfl
        | true =>
          simp only [ite_true]
          cases packageName x.a.toList with
          | none => rfl
          | some p => cases textAt x.a.toList (i - 2) <;> rfl

theorem registers_eq {x : Base} (h : x.Ok) {i : Nat} (hi : i < x.a.size) : registers x.a.toList i =
    (namedF x.a i && calledF x.a i && !(scopes x).declared i) := by
  rw [registers, namedF_eq, calledF_eq, declared_eq h hi]

theorem registration_called {x : Base} (h : x.Ok) {i : Nat} (hi : i < x.a.size)
    (hr : registers x.a.toList i = true) : registrationAt x.a.toList i =
      some ((flow (names (scopes x))).registration i (x.a[i].start, x.a[i].text)) := by
  have hc : calledF x.a i = true := by
    rw [registers_eq h hi] at hr
    simp only [Bool.and_eq_true] at hr
    exact hr.1.2
  unfold registrationAt Flow.registration
  simp only [hr, ite_true, n_flow, s_names, b_scopes, hc, After_punct, ofFunction_eq h,
    textAt_some hi, Option.map_some]
  cases hp : PB x.a i '.' with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases ofFunction x.a.toList i <;> rfl
  | true =>
    simp only [ite_true]
    have hq : (flow (names (scopes x))).qualified i = qualified x.a.toList i := by
      unfold Flow.qualified qualified
      simp only [n_flow, s_names, b_scopes, imported_eq h, At_cons, At_nil, fit_ident, fit_punct,
        Bool.and_true, After_punct]
      by_cases h2 : 2 ≤ i
      · have : P x.a (i - 2 + 1) '.' = true := by
          simp only [PB, Bool.and_eq_true] at hp
          rw [show i - 2 + 1 = i - 1 by omega]; exact hp.2
        rw [this, Bool.and_true]
      · simp [h2]
    rw [hq, textF_eq]
    cases hq' : qualified x.a.toList i with
    | false => rfl
    | true =>
      simp only [ite_true]
      have : i - 2 < x.a.size := by omega
      rw [textAt_some this]
      rfl

theorem handler_called {x : Base} (h : x.Ok) {i : Nat} (hi : i < x.a.size)
    (hr : registers x.a.toList i = true) : handlerAt x.a.toList i =
      some ((flow (names (scopes x))).handler i (x.a[i].start, x.a[i].text)) := by
  unfold handlerAt Flow.handler
  simp only [hr, ite_true, n_flow, s_names, b_scopes, After_punct, textF_eq, handles_eq h]
  cases ho : one x.a.toList (handles x.a.toList i) with
  | none => simp only [textAt_some hi, Option.map_some]
  | some t =>
    have ht : t < x.a.size := by simpa using (one_eq_some_iff.1 ho).1
    simp only [textAt_some hi, textAt_some ht, Option.map_some, Option.bind_some]

theorem entries_eq {x : Base} (h : x.Ok) {i : Nat} (hi : i < x.a.size) (l : List Entry) :
    (flow (names (scopes x))).entries i l = entriesAt x.a.toList i ++ l := by
  have hm : (match methodAt x.a.toList i with
      | some e => e :: l
      | none => l) = (methodAt x.a.toList i).toList ++ l := by
    cases methodAt x.a.toList i <;> rfl
  unfold Flow.entries entriesAt
  simp only [n_flow, s_names, b_scopes, Array.getElem?_eq_getElem hi, method_eq h hi]
  have hreg := registers_eq h hi
  cases hn : namedF x.a i with
  | false =>
    have hr : registers x.a.toList i = false := by rw [hreg, hn]; rfl
    have hl : loose x.a.toList i = (flow (names (scopes x))).loose i := by
      unfold loose Flow.loose
      rw [← namedF_eq, hn, forwards_eq h hi]
      simp only [n_flow, s_names, b_scopes, At_cons, At_nil, fit_word, fit_punct, Bool.and_true,
        After_punct, s_service, Bool.false_and, Bool.false_or, Nat.add_assoc]
    simp only [registrationAt, handlerAt, hr, hl, Bool.false_eq_true, ite_false, textAt_some hi,
      Option.map_some]
    cases (flow (names (scopes x))).loose i <;> simp <;> exact hm
  | true =>
    have hs : W x.a i wService = false := by
      cases hw : W x.a i wService with
      | false => rfl
      | true => rw [service_not_named hw] at hn; cases hn
    have hl : loose x.a.toList i = (!calledF x.a i && !(scopes x).declared i) := by
      unfold loose
      rw [← namedF_eq, hn, ← calledF_eq, ← declared_eq h hi]
      simp only [At_cons, At_nil, fit_word, s_service, hs, Bool.false_and, Bool.or_false,
        Bool.true_and]
    simp only [ite_true]
    cases hd : (scopes x).declared i with
    | true =>
      have hr : registers x.a.toList i = false := by rw [hreg, hd]; simp
      simp [registrationAt, handlerAt, hr, hl, hd]
      exact hm
    | false =>
      cases hc : calledF x.a i with
      | true =>
        have hr : registers x.a.toList i = true := by rw [hreg, hd, hn, hc]; rfl
        rw [registration_called h hi hr, handler_called h hi hr]
        simp
        exact hm
      | false =>
        have hr : registers x.a.toList i = false := by rw [hreg, hc]; simp
        have hreg' : (flow (names (scopes x))).registration i (x.a[i].start, x.a[i].text) =
            .registrationGap (x.a[i].start, x.a[i].text) := by
          unfold Flow.registration
          simp only [n_flow, s_names, b_scopes, hc, Bool.false_eq_true, ite_false]
        rw [hreg']
        simp [registrationAt, handlerAt, hr, hl, hd, hc, textAt_some hi]
        exact hm

theorem go_eq {x : Base} (h : x.Ok) (i : Nat) (hi : i ≤ x.a.size) (l : List Entry) :
    (flow (names (scopes x))).go i l =
      (List.range i).flatMap (entriesAt x.a.toList) ++ l := by
  induction i generalizing l with
  | zero => simp [Flow.go]
  | succ i ih =>
    rw [Flow.go, ih (by omega), entries_eq h (by omega), List.range_succ, List.flatMap_append]
    simp

/-- The plugin's entries are the model's, in the order of their positions. -/
theorem entries_model (s : List Char) :
    entries s = (List.range (tokens s).length).flatMap (entriesAt (tokens s)) := by
  have := go_eq (base_ok s) (base (readTokens s)).a.size (Nat.le_refl _) []
  rw [List.append_nil] at this
  refine this.trans ?_
  change (List.range (readTokens s).size).flatMap (entriesAt (readTokens s).toList) = _
  rw [readTokens_eq, ← Array.length_toList, readTokens_eq]

theorem fieldF_eq (name : String) (s : Stretch) : fieldF name s = field name s := by
  simp [fieldF, field, size_eq]

theorem observationF_eq (e : Entry) : observationF e = e.observation := by
  rcases e with ⟨_ | _, _⟩ | _ | ⟨_, _ | _, _⟩ | _ | _ <;>
    simp only [observationF, Entry.observation, fieldF_eq]

theorem mem_run {s : String} {o : Mitos.Observation} : o ∈ run s ↔ model.Holds s o := by
  unfold run
  simp only [entries_model, model, States, List.mem_map, List.mem_flatMap, List.mem_range,
    observationF_eq, eq_comm]

end GoGrpcServer
