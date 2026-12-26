module

public import Plugins.GoGrpcClient.Questions

@[expose] public section

/-!
# One constructor for each method

`callersLoop` follows the variable of each `New…Client` once and notes the methods called on it. From
that, `callFast`, `gapFast` and `rawFast` give the entries at a position.
-/

namespace GoGrpcClient

open Models.GoLex Models.GoPattern Models.GoScope Models.GoGrpcClient
open Shared.Go (Brackets brackets brackets_right close_bounds close_end row row_eq after after_eq
  isCalled isCalled_eq size size_eq text text_eq)

/-- What is known of a method's constructor: nothing, the only one, or `none` for two of them. -/
abbrev Callers := Std.HashMap Nat (Option Nat)

def noteCaller (c m : Nat) (s : Callers) : Callers :=
  match s[m]? with
  | none => s.insert m (some c)
  | some (some c') => if c' = c then s else s.insert m none
  | some none => s

def noteCallers (c : Nat) : List Nat → Callers → Callers
  | [], s => s
  | m :: ms, s => noteCallers c ms (noteCaller c m s)

def callersLoop (x : Index) : Nat → Callers → Callers
  | 0, s => s
  | c + 1, s =>
    callersLoop x c (if namedAt x.toks c then noteCallers c (x.methodsOf c) s else s)

def callerAt (x : Index) (s : Callers) (m : Nat) : Option Nat :=
  if 1 ≤ m && row x.toks (m - 1) [.punct '.', .ident] && isCalled x.toks m then s[m]?.join
  else none

/-- The constructors that some method has. -/
def servedLoop (x : Index) (s : Callers) : Nat → Std.HashSet Nat → Std.HashSet Nat
  | 0, out => out
  | m + 1, out =>
    servedLoop x s m (match callerAt x s m with | some c => out.insert c | none => out)

def callFast (x : Index) (s : Callers) (m : Nat) : Option Entry :=
  match callerAt x s m with
  | none => none
  | some c =>
    match text x.toks (c - 2), text x.toks c, text x.toks m with
    | some q, some n, some t =>
      if (x.buildsAt c).any (· + 2 == m) then some (.call none q n t)
      else match text x.toks (c - 5), text x.toks (m - 2) with
        | some v, some r => some (.call (some (v, r)) q n t)
        | _, _ => none
    | _, _, _ => none

def looseAt (x : Index) (c : Nat) : Bool :=
  namedAt x.toks c && !isCalled x.toks c && !x.declaredAt c &&
    (after x.toks c (.punct '.') || row x.toks (c + 1) [.punct '('])

def gapFast (x : Index) (served : Std.HashSet Nat) (c : Nat) : Option Entry :=
  if namedAt x.toks c then
    if (x.constructsAt c && (!served.contains c || x.escapesAt c)) || looseAt x c then
      match text x.toks c with
      | some n => some (.gap n)
      | none => none
    else none
  else none

def rawFast (x : Index) (i : Nat) : Option Entry :=
  if after x.toks i (.punct '.') &&
      ((row x.toks i [.word "Invoke"] && isCalled x.toks i &&
          (x.argumentAt (i + 2) 3).isSome) ||
        (row x.toks i [.word "NewStream"] && isCalled x.toks i &&
          (x.argumentAt (i + 2) 2).isSome)) then
    match text x.toks i with
    | some c =>
      some (.raw (if row x.toks (i - 2) [.ident] then text x.toks (i - 2) else none) c)
    | none => none
  else none

/-- What the map says of a method when `P` holds of its constructors: of none, one or more. -/
def Knows (P : Nat → Prop) : Option (Option Nat) → Prop
  | none => ∀ c, ¬P c
  | some (some c) => P c ∧ ∀ d, P d → d = c
  | some none => ∃ c d, c ≠ d ∧ P c ∧ P d

theorem Knows.congr {P Q : Nat → Prop} {o : Option (Option Nat)} (h : Knows P o)
    (hpq : ∀ c, P c ↔ Q c) : Knows Q o := by
  have : P = Q := funext fun c => propext (hpq c)
  exact this ▸ h

def Known (S : Nat → Nat → Prop) (s : Callers) : Prop := ∀ m, Knows (S m) s[m]?

theorem Known.congr {S T : Nat → Nat → Prop} {s : Callers} (h : Known S s)
    (hst : ∀ m c, S m c ↔ T m c) : Known T s := fun m => (h m).congr (hst m)

theorem Known.note {S : Nat → Nat → Prop} {s : Callers} (h : Known S s) (c m : Nat) :
    Known (fun n d => S n d ∨ (n = m ∧ d = c)) (noteCaller c m s) := by
  have hm := h m
  -- the other methods keep what they had
  have same (n : Nat) (hn : n ≠ m) : Knows (fun d => S n d ∨ (n = m ∧ d = c)) s[n]? :=
    (h n).congr fun d => by simp only [hn, false_and, or_false]
  have other (v : Option Nat) (n : Nat) (hn : n ≠ m) :
      Knows (fun d => S n d ∨ (n = m ∧ d = c)) (s.insert m v)[n]? := by
    rw [Std.HashMap.getElem?_insert, ite_eq_right (by simpa using fun h => hn h.symm)]
    exact same n hn
  unfold noteCaller
  split
  · rename_i hs
    rw [hs] at hm
    intro n
    by_cases hn : n = m
    · subst hn
      rw [Std.HashMap.getElem?_insert_self]
      exact ⟨.inr ⟨rfl, rfl⟩, fun d hd => hd.elim (fun hd => absurd hd (hm d)) (·.2)⟩
    · exact other _ n hn
  · rename_i b hs
    rw [hs] at hm
    split
    · rename_i hb
      subst hb
      refine h.congr fun n d => ⟨.inl, ?_⟩
      rintro (hd | ⟨rfl, rfl⟩)
      · exact hd
      · exact hm.1
    · rename_i hb
      intro n
      by_cases hn : n = m
      · subst hn
        rw [Std.HashMap.getElem?_insert_self]
        exact ⟨b, c, hb, .inl hm.1, .inr ⟨rfl, rfl⟩⟩
      · exact other _ n hn
  · rename_i hs
    intro n
    by_cases hn : n = m
    · subst hn
      rw [hs] at hm ⊢
      obtain ⟨b, d, hbd, h1, h2⟩ := hm
      exact ⟨b, d, hbd, .inl h1, .inl h2⟩
    · exact same n hn

theorem Known.notes {S : Nat → Nat → Prop} (c : Nat) (ms : List Nat) {s : Callers}
    (h : Known S s) : Known (fun n d => S n d ∨ (d = c ∧ n ∈ ms)) (noteCallers c ms s) := by
  induction ms generalizing S s with
  | nil => exact h.congr fun n d => by simp
  | cons m ms ih =>
    rw [noteCallers]
    refine (ih (h.note c m)).congr fun n d => ?_
    rw [List.mem_cons]
    constructor
    · rintro ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact .inl h
      · exact .inr ⟨h2, .inl h1⟩
      · exact .inr ⟨h1, .inr h2⟩
    · rintro (h | ⟨h1, h2 | h2⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨h2, h1⟩)
      · exact .inr ⟨h1, h2⟩

/-- The model's test of a constructor `c` for a method `m`. -/
def Calls (ts : List Token) (m c : Nat) : Bool :=
  named ts c "New" "Client" && (callsBuilt ts c m || callsBound ts c m)

theorem callersLoop_spec {x : Index} {ts : List Token} (h : x.Ok ts) (n : Nat)
    {S : Nat → Nat → Prop} {s : Callers} (hs : Known S s) :
    Known (fun m c => S m c ∨ (c < n ∧ Calls ts m c = true)) (callersLoop x n s) := by
  induction n generalizing S s with
  | zero => exact hs.congr fun m c => by simp
  | succ n ih =>
    rw [callersLoop, h.name_eq]
    split
    · rename_i hn
      refine (ih (hs.notes n (x.methodsOf n))).congr fun m c => ?_
      rw [h.methods_eq]
      constructor
      · rintro ((h | ⟨rfl, h2⟩) | ⟨h1, h2⟩)
        · exact .inl h
        · exact .inr ⟨Nat.lt_succ_self _, by rw [Calls, hn, h2]; rfl⟩
        · exact .inr ⟨by omega, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact .inl (.inl h)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | rfl
          · exact .inr ⟨h1, h2⟩
          · rw [Calls, Bool.and_eq_true] at h2
            exact .inl (.inr ⟨rfl, h2.2⟩)
    · rename_i hn
      refine (ih hs).congr fun m c => ?_
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact .inl h
        · exact .inr ⟨by omega, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact .inl h
        · rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | rfl
          · exact .inr ⟨h1, h2⟩
          · rw [Calls, Bool.and_eq_true] at h2
            exact absurd h2.1 hn

/-- The callers of a file. -/
theorem callers_ok {x : Index} {ts : List Token} (h : x.Ok ts) :
    Known (fun m c => c < ts.length ∧ Calls ts m c = true)
      (callersLoop x x.toks.size Std.HashMap.emptyWithCapacity) := by
  rw [h.size_eq]
  refine (callersLoop_spec h ts.length (S := fun _ _ => False) fun m => ?_).congr fun m c => by simp
  rw [Std.HashMap.getElem?_emptyWithCapacity]
  exact fun _ h => h

theorem callerAt_eq {x : Index} {ts : List Token} (h : x.Ok ts) {s : Callers}
    (hs : Known (fun m c => c < ts.length ∧ Calls ts m c = true) s) (m : Nat) :
    callerAt x s m = caller ts m := by
  unfold callerAt caller
  rw [h.row_eq, h.call_eq]
  split
  · refine Option.ext fun c => ?_
    rw [one_eq_some_iff]
    change _ ↔ c < ts.length ∧ Calls ts m c = true ∧ ∀ j < ts.length, Calls ts m j = true → j = c
    have := hs m
    unfold Knows at this
    split at this
    · rename_i hn
      rw [hn]
      exact ⟨fun h => (by cases h), fun h => absurd ⟨h.1, h.2.1⟩ (this c)⟩
    · rename_i b hn
      rw [hn]
      constructor
      · intro hc
        cases hc
        exact ⟨this.1.1, this.1.2, fun j h1 h2 => this.2 j ⟨h1, h2⟩⟩
      · intro hc
        rw [this.2 c ⟨hc.1, hc.2.1⟩]
        rfl
    · rename_i hn
      rw [hn]
      refine ⟨fun h => (by cases h), fun h => ?_⟩
      obtain ⟨b, d, hbd, h1, h2⟩ := this
      exact absurd ((h.2.2 b h1.1 h1.2).trans (h.2.2 d h2.1 h2.2).symm) hbd
  · rfl

theorem servedLoop_spec {x : Index} {ts : List Token} (h : x.Ok ts) {s : Callers}
    (hs : Known (fun m c => c < ts.length ∧ Calls ts m c = true) s) (n : Nat)
    (out : Std.HashSet Nat) (c : Nat) :
    c ∈ servedLoop x s n out ↔ c ∈ out ∨ ∃ m < n, caller ts m = some c := by
  induction n generalizing out with
  | zero => simp [servedLoop]
  | succ n ih =>
    rw [servedLoop, callerAt_eq h hs, ih]
    have split : (∃ m < n + 1, caller ts m = some c) ↔
        caller ts n = some c ∨ ∃ m < n, caller ts m = some c := by
      constructor
      · rintro ⟨m, hm, hc⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
        · exact .inr ⟨m, hm, hc⟩
        · exact .inl hc
      · rintro (hc | ⟨m, hm, hc⟩)
        · exact ⟨n, by omega, hc⟩
        · exact ⟨m, by omega, hc⟩
    rw [split, ← or_assoc]
    refine or_congr ?_ Iff.rfl
    cases caller ts n with
    | none => simp
    | some d => simp [Std.HashSet.mem_insert, or_comm]

theorem callFast_eq {x : Index} {ts : List Token} (h : x.Ok ts) {s : Callers}
    (hs : Known (fun m c => c < ts.length ∧ Calls ts m c = true) s) (m : Nat) :
    callFast x s m = callAt ts m := by
  unfold callFast callAt callsBuilt
  rw [callerAt_eq h hs]
  cases caller ts m with
  | none => rfl
  | some c =>
    simp only [h.stretch_eq, h.builds_eq, Option.bind_eq_bind, Option.bind_some]
    cases textAt ts (c - 2) with
    | none => rfl
    | some q =>
      cases textAt ts c with
      | none => rfl
      | some n =>
        cases textAt ts m with
        | none => rfl
        | some t =>
          simp only [Option.bind_some]
          split
          · rfl
          · cases textAt ts (c - 5) with
            | none => rfl
            | some v => cases textAt ts (m - 2) <;> rfl

theorem gapFast_eq {x : Index} {ts : List Token} (h : x.Ok ts) {served : Std.HashSet Nat}
    (hs : ∀ c, c ∈ served ↔ ∃ m < ts.length, caller ts m = some c) (c : Nat) :
    gapFast x served c = gapAt ts c := by
  have hall : (!served.contains c) = allFrom (fun m => caller ts m != some c) 0 ts.length := by
    rw [Bool.eq_iff_iff, allFrom_iff, Bool.not_eq_true', ← Bool.not_eq_true,
      Std.HashSet.contains_iff_mem, hs]
    simp
  unfold gapFast gapAt
  rw [h.name_eq]
  split
  · rename_i hn
    have hl : looseAt x c = loose ts c := by
      unfold looseAt loose
      rw [h.name_eq, h.call_eq, h.after_eq, h.row_eq,
        h.declared_eq (Index.named_lt hn)]
    rw [h.constructs_eq, h.escapes_eq, hall, hl, h.stretch_eq]
    cases textAt ts c <;> rfl
  · rename_i hn
    rw [Bool.not_eq_true] at hn
    simp [constructs, loose, hn]

theorem rawFast_eq {x : Index} {ts : List Token} (h : x.Ok ts) (i : Nat) :
    rawFast x i = rawAt ts i := by
  unfold rawFast rawAt
  simp only [h.after_eq, h.row_eq, h.call_eq, h.argument_eq, h.stretch_eq]
  cases textAt ts i <;> rfl

end GoGrpcClient
