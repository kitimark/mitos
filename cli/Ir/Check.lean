module

public import Ir.Mean
public import Std.Data.HashMap

public section

/-!
# The check of an answer

Somebody gives the values (`vals`) and says which places the question needs (`need`). Nobody trusts them. `check` looks at the units that were read, and
`found` says: then nothing that can happen in the WHOLE program is missing at these places, also if most of it was never read.
-/

namespace Ir
open Std

/-! ### Tables that are quick to ask -/

section Group
variable {α κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] [LawfulHashable κ]

@[expose] def group (key : α → κ) (xs : List α) : HashMap κ (List α) :=
  xs.foldr (fun x m => m.insert (key x) (x :: m.getD (key x) [])) ∅

theorem mem_group (key : α → κ) (xs : List α) (k : κ) (a : α) : a ∈ (group key xs).getD k [] ↔ a ∈ xs ∧ key a = k := by
  induction xs with
  | nil => simp [group]
  | cons x xs ih =>
    simp only [group, List.foldr_cons] at ih ⊢
    rw [HashMap.getD_insert]
    by_cases h : key x = k
    · subst h; simp [ih]; constructor
      · rintro (h | h)
        · subst h; exact ⟨.inl rfl, rfl⟩
        · exact ⟨.inr h.1, h.2⟩
      · rintro ⟨h | h, e⟩
        · exact .inl h
        · exact .inr ⟨h, e⟩
    · simp [h, ih]
      rintro e rfl
      exact absurd e h
theorem some_group (key : α → κ) (xs : List α) (k : κ) : (!((group key xs).getD k []).isEmpty) = true ↔ ∃ x ∈ xs, key x = k := by
  have := mem_group key xs k
  cases h : (group key xs).getD k [] with
  | nil => simp only [h] at this; simpa using fun x hx e => by simpa [hx, e] using this x
  | cons a r => simp only [h] at this; simpa using ⟨a, (this a).1 (by simp)⟩
end Group

@[expose] def Step.inst? : Step → Option String | .is _ (.inst t) => some t | _ => none
theorem Step.inst?_eq {s : Step} {t} : s.inst? = some t ↔ ∃ d, .is d (.inst t) = s := by
  constructor
  · intro h; unfold Step.inst? at h; split at h
    · cases h; exact ⟨_, rfl⟩
    · cases h
  · rintro ⟨d, rfl⟩; rfl

/-! ### What was read -/

structure Read where
  units : List Unit
  /-- The names of all units of the project. -/
  names : List String
  /-- Which units have this word. -/
  having : String → List String

/-- The tables are made once. Each field says what it holds. -/
structure Tables (R : Read) where
  fns : Name → List Fn
  fns_ok : ∀ f F, F ∈ fns f ↔ (∃ u ∈ R.units, F ∈ u.fns) ∧ F.name = f
  impls : String × String → List Impl
  impls_ok : ∀ k i, i ∈ impls k ↔ (∃ u ∈ R.units, i ∈ u.impls) ∧ (i.type, i.word) = k
  loaded : String → Bool
  loaded_ok : ∀ n, loaded n = true ↔ ∃ u ∈ R.units, u.name = n
  insts : String → Bool
  insts_ok : ∀ t, insts t = true ↔ ∃ u ∈ R.units, ∃ d, .is d (.inst t) ∈ u.steps
  known : String → Bool
  known_ok : ∀ n, known n = true ↔ n ∈ R.names

@[expose] def Read.tables (R : Read) : Tables R :=
  let f := group (·.name) (R.units.flatMap (·.fns))
  let i := group (fun i : Impl => (i.type, i.word)) (R.units.flatMap (·.impls))
  let l := group (·.name) R.units
  let k := group id R.names
  let t := group id (R.units.flatMap fun u => u.steps.filterMap Step.inst?)
  { fns := fun n => f.getD n []
    fns_ok := fun n F => by simp [f, mem_group]
    impls := fun n => i.getD n []
    impls_ok := fun n F => by simp [i, mem_group]
    loaded := fun n => !(l.getD n []).isEmpty
    loaded_ok := fun n => by rw [some_group]
    insts := fun n => !(t.getD n []).isEmpty
    insts_ok := fun n => by rw [some_group]; simp [List.mem_flatMap, List.mem_filterMap, Step.inst?_eq]; exact
      ⟨fun ⟨u, hu, _, hs, d, e⟩ => ⟨u, hu, d, e ▸ hs⟩, fun ⟨u, hu, d, hs⟩ => ⟨u, hu, _, hs, d, rfl⟩⟩
    known := fun n => !(k.getD n []).isEmpty
    known_ok := fun n => by rw [some_group]; simp }

structure Sol where
  vals : Name → List Val
  need : Name → Bool
  /-- A table of a server is not known as a whole. Then each handler gets anything. -/
  loose : Bool

variable (T : Protocol) {R : Read} (B : Tables R) (S : Sol)

/-- Each unit that can write `p` was read. -/
@[expose] def Ready (p : Name) : Prop := (B.known p.unit = true → B.loaded p.unit = true) ∧ (p.word ≠ "" → ∀ n ∈ R.having p.word, B.loaded n = true)
instance (p : Name) : Decidable (Ready B p) := by unfold Ready; infer_instance

@[expose] def Open (p : Name) : Prop := Val.any ∈ S.vals p
instance (p : Name) : Decidable (Open S p) := by unfold Open; infer_instance

/-- All that is at `a` is also at `q`. -/
@[expose] def Into (a q : Name) : Prop := Open S q ∨ (S.need a = true ∧ ∀ v ∈ S.vals a, v ∈ S.vals q)
instance (a q : Name) : Decidable (Into S a q) := by unfold Into; infer_instance

/-- Where a call can go, by the values. -/
@[expose] def targets (c : Call) : List Name :=
  match c.callee with
  | .known f => [f]
  | .value p => (S.vals p).filterMap fun | .func f => some f | _ => none
  | .method p m => (S.vals p).flatMap fun | .inst t => (B.impls (t, m.word)).map (·.fn) | _ => []

@[expose] def Val.inst? : Val → Option String | .inst t => some t | _ => none

/-- It is known where the call can go. -/
@[expose] def Clear (c : Call) : Prop :=
  match c.callee with
  | .known _ => True
  | .value p => S.need p = true ∧ ¬ Open S p
  | .method p _ => (S.need p = true ∧ ¬ Open S p) ∧ ∀ v ∈ S.vals p, v.inst?.all B.insts = true
instance (c : Call) : Decidable (Clear B S c) := by unfold Clear; split <;> infer_instance

@[expose] def texts (p : Name) : List String := (S.vals p).filterMap fun | .text s => some s | _ => none
@[expose] def funcs (p : Name) : List Name := (S.vals p).filterMap fun | .func s => some s | _ => none
@[expose] def objs (p : Name) : List (Name × Nat) := (S.vals p).filterMap fun | .obj o n => some (o, n) | _ => none

/-- The rows of a call with a table. -/
@[expose] def rows (r : Serves) (c : Call) : List (String × Name) :=
  match c.args[r.table]? with
  | none => []
  | some a => (objs S a).flatMap fun (o, _) => (texts S (o.sub r.service)).flatMap fun s => (objs S (o.sub r.list)).flatMap fun (l, k) =>
      (List.range k).flatMap fun i => (texts S (l.sub (elem i r.op))).flatMap fun m => (funcs S (l.sub (elem i r.handler))).map fun h => (s!"/{s}/{m}", h)

/-- All texts there are known as a whole. -/
@[expose] def Exact (p : Name) : Prop := ∀ v ∈ S.vals p, v.words = true → ∃ s ∈ texts S p, v = .text s
instance (p : Name) : Decidable (Exact S p) := by unfold Exact; infer_instance

/-- No row of it can be missing. -/
@[expose] def Whole (r : Serves) (c : Call) : Prop :=
  ∀ a ∈ c.args[r.table]?.toList, ¬ Open S a ∧ S.need a = true ∧ ∀ o ∈ objs S a,
    (S.need (o.1.sub r.service) = true ∧ ¬ Open S (o.1.sub r.service) ∧ Exact S (o.1.sub r.service)) ∧ (S.need (o.1.sub r.list) = true ∧ ¬ Open S (o.1.sub r.list)) ∧
    ∀ l ∈ objs S (o.1.sub r.list), ∀ i ∈ List.range l.2,
      (S.need (l.1.sub (elem i r.op)) = true ∧ ¬ Open S (l.1.sub (elem i r.op)) ∧ Exact S (l.1.sub (elem i r.op))) ∧
      (S.need (l.1.sub (elem i r.handler)) = true ∧ ¬ Open S (l.1.sub (elem i r.handler)))
instance (r : Serves) (c : Call) : Decidable (Whole S r c) := by unfold Whole; infer_instance

/-- All parameters of `f` from number `k` on are open, if the question needs them. -/
@[expose] def Loose (f : Name) (k : Nat) : Prop := ∀ F ∈ B.fns f, ∀ q ∈ F.params.drop k, S.need q = true → Open S q
instance (f : Name) (k : Nat) : Decidable (Loose B S f k) := by unfold Loose; infer_instance

@[expose] def OutsOk (c : Call) : Prop := ∀ o ∈ c.outs, S.need o = true → Open S o ∨ (Clear B S c ∧ ∀ f ∈ targets B S c, B.loaded f.unit = true ∧
  B.fns f ≠ [] ∧ ∀ F ∈ B.fns f, ∀ x ∈ c.outs.zip F.outs, x.1 = o → Into S x.2 o)
instance (c : Call) : Decidable (OutsOk B S c) := by unfold OutsOk; infer_instance

@[expose] def ArgsOk (c : Call) : Prop :=
  match c.callee with
  | .known f => ∀ F ∈ B.fns f, ∀ x ∈ c.args.zip F.params, S.need x.2 = true → Into S x.1 x.2
  | _ => True
instance (c : Call) : Decidable (ArgsOk B S c) := by unfold ArgsOk; split <;> infer_instance

@[expose] def ServesOk (c : Call) : Prop := ∀ r ∈ T.serves, c.callee.static = some r.callee → S.loose = true ∨ (Whole S r c ∧
  ∀ row ∈ rows S r c, ∀ F ∈ B.fns row.2, ∀ q ∈ F.params[0]?.toList, S.need q = true → ∀ a ∈ c.args[r.on]?.toList, Into S a q)
instance (c : Call) : Decidable (ServesOk T B S c) := by unfold ServesOk; infer_instance

@[expose] def LoadOk (d p : Name) (f : String) : Prop := S.need d = true → Open S d ∨ ((S.need p = true ∧ ¬ Open S p) ∧
  ∀ o ∈ objs S p, ∀ x ∈ parts f o.2, Into S (o.1.sub x) d)
instance (d p : Name) (f : String) : Decidable (LoadOk S d p f) := by unfold LoadOk; infer_instance

@[expose] def JoinOk (d a b : Name) : Prop := S.need d = true → Open S d ∨ ((S.need a = true ∧ S.need b = true) ∧ ∀ v ∈ S.vals a, ∀ w ∈ S.vals b, v.join w ∈ S.vals d)
instance (d a b : Name) : Decidable (JoinOk S d a b) := by unfold JoinOk; infer_instance

/-- A store with this path can write this place. -/
@[expose] def Hit (f : String) (q : Name) : Bool := f.toList.isSuffixOf q.text.toList

/-- All that a store can write is open, as it is not known where it goes. -/
@[expose] def AllOpen (needs : List Name) (f : String) : Prop := ∀ q ∈ needs, Hit f q = true → Open S q
instance (needs : List Name) (f : String) : Decidable (AllOpen S needs f) := by unfold AllOpen; infer_instance

@[expose] def StoreOk (needs : List Name) : Step → Prop
  | .store p f s => ((S.need p = true ∧ ¬ Open S p) ∧ ∀ o ∈ objs S p, S.need (o.1.sub f) = true → Into S s (o.1.sub f)) ∨ AllOpen S needs f
  | _ => True
instance (needs : List Name) : (s : Step) → Decidable (StoreOk S needs s)
  | .store .. => by unfold StoreOk; infer_instance
  | .is .. | .copy .. | .call .. | .load .. | .join .. | .dark .. => .isTrue trivial

@[expose] def StepOk : Step → Prop
  | .store .. => True
  | .dark d _ => S.need d = true → Open S d
  | .join d a b => JoinOk S d a b
  | .load d p f => LoadOk S d p f
  | .is d v => (S.need d = true → Open S d ∨ v ∈ S.vals d) ∧
      match v with
      | .func f => if kept T d && !S.loose then Loose B S f 1 else Loose B S f 0
      | _ => True
  | .copy d s => S.need d = true → Into S s d
  | .call c => OutsOk B S c ∧ ArgsOk B S c ∧ ServesOk T B S c
instance : (s : Step) → Decidable (StepOk T B S s)
  | .load d p f => by unfold StepOk; infer_instance
  | .join d a b => by unfold StepOk; infer_instance
  | .store .. => .isTrue trivial
  | .dark d _ => by unfold StepOk; infer_instance
  | .is d v => by unfold StepOk; cases v <;> infer_instance
  | .copy d s => by unfold StepOk; infer_instance
  | .call c => by unfold StepOk; infer_instance

/-- `needs` lists the places that the question needs. -/
structure Checked (needs : List Name) : Prop where
  ready : (∀ n ∈ R.names, B.loaded n = true) ∨ ∀ p ∈ needs, Open S p ∨ Ready B p
  words : ∀ r ∈ T.words, ∀ n ∈ R.having r.2, B.loaded n = true
  steps : ∀ u ∈ R.units, ∀ s ∈ u.steps, StepOk T B S s
  stores : ∀ u ∈ R.units, ∀ s ∈ u.steps, StoreOk S needs s
  /-- Each unit that stores was read, or nothing is needed. -/
  storing : needs = [] ∨ ∀ n ∈ R.having storeWord, B.loaded n = true
  method : ∀ u ∈ R.units, ∀ F ∈ u.fns, F.method = true → ∀ q ∈ F.params, S.need q = true → Open S q

@[expose] def check (needs : List Name) : Bool :=
  decide ((∀ n ∈ R.names, B.loaded n = true) ∨ ∀ p ∈ needs, Open S p ∨ Ready B p) && decide (∀ r ∈ T.words, ∀ n ∈ R.having r.2, B.loaded n = true) &&
  decide (∀ u ∈ R.units, ∀ s ∈ u.steps, StepOk T B S s) && decide (∀ u ∈ R.units, ∀ s ∈ u.steps, StoreOk S needs s) &&
  decide (needs = [] ∨ ∀ n ∈ R.having storeWord, B.loaded n = true) &&
  decide (∀ u ∈ R.units, ∀ F ∈ u.fns, F.method = true → ∀ q ∈ F.params, S.need q = true → Open S q)

theorem Checked.of {needs} (h : check T B S needs = true) : Checked T B S needs := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

end Ir
