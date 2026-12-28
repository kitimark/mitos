module

public import Lean.CoreM
public import Lean.Compiler.CSimpAttr
public import Lean.Compiler.ImplementedByAttr
public import Lean.DeclarationRange
public import Lean.Util.CollectAxioms
public import Lean.Util.Recognizers
public import Mathlib.Logic.Relation
public import MitosGate.CtorIdx
public import Std.Data.HashSet.Lemmas

@[expose] public section

/-!
What the two audits of compiled code share (`MitosGate.SuitesAudit`, `MitosGate.Yaml`): the search
for the constants to check (`closure`), and the check of a `csimp` theorem (`proofReasons`). Both
audits first compute the reached names, then judge them in that order, so the first refusal is the
one that a search which judged each name on arrival would give.

A pair that Lean generated has no declaration range, and a range is read in `CoreM`. So the
decisions take the names without one as a function, which `unranged` answers for the names of
`rangeNames`. A name it was not asked about counts as having a range, and that only adds refusals.
-/

namespace MitosGate.CodeAudit

/-! ## The search -/

section Search

variable {α : Type} [BEq α] [Hashable α]

/-- The names of `pending` from `cursor` on, and what they lead to, each once and in the order it is
first met. Only a name that leads somewhere uses fuel. `none` means the fuel ran out. -/
def closureLoop (next : α → Array α) (pending : Array α) (cursor : Nat) (seen : Std.HashSet α)
    (order : Array α) (fuel : Nat) : Option (Array α) :=
  if h : cursor < pending.size then
    let a := pending[cursor]
    if seen.contains a then closureLoop next pending (cursor + 1) seen order fuel
    else
      let new := next a
      if new.isEmpty then
        closureLoop next pending (cursor + 1) (seen.insert a) (order.push a) fuel
      else match fuel with
        | 0 => none
        | fuel + 1 =>
          closureLoop next (pending ++ new) (cursor + 1) (seen.insert a) (order.push a) fuel
  else some order
termination_by (fuel, pending.size - cursor)

/-- Every name that `roots` lead to through `next`, breadth first. -/
def closure (next : α → Array α) (roots : Array α) (fuel : Nat) : Option (Array α) :=
  closureLoop next roots 0 ∅ #[] fuel

/-- `a` is a root, or a chain of `next` leads from a root to it. -/
def Reached (next : α → Array α) (roots : Array α) (a : α) : Prop :=
  ∃ r ∈ roots, Relation.ReflTransGen (fun a b => b ∈ next a) r a

variable [LawfulBEq α] [LawfulHashable α]

/-- What holds each time `closureLoop` runs: the names already passed are in `order`, everything
that a name of `order` leads to is pending, and nothing is there without a reason. -/
private structure Inv (next : α → Array α) (roots pending : Array α) (cursor : Nat)
    (seen : Std.HashSet α) (order : Array α) : Prop where
  seen_iff : ∀ a, a ∈ seen ↔ a ∈ order
  roots_sub : ∀ a ∈ roots, a ∈ pending
  passed : ∀ i (h : i < pending.size), i < cursor → pending[i] ∈ order
  closed : ∀ a ∈ order, ∀ b ∈ next a, b ∈ pending
  sound : ∀ a ∈ pending, Reached next roots a
  order_sub : ∀ a ∈ order, a ∈ pending

omit [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] in
theorem Reached.step {next : α → Array α} {roots : Array α} {a b : α}
    (h : Reached next roots a) (hb : b ∈ next a) : Reached next roots b := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨r, hr, h.tail hb⟩

private theorem Inv.visit {next : α → Array α} {roots pending : Array α} {cursor : Nat}
    {seen : Std.HashSet α} {order : Array α} (inv : Inv next roots pending cursor seen order)
    (h : cursor < pending.size) :
    Inv next roots (pending ++ next pending[cursor]) (cursor + 1) (seen.insert pending[cursor])
      (order.push pending[cursor]) where
  seen_iff a := by
    rw [Std.HashSet.mem_insert, inv.seen_iff, Array.mem_push, beq_iff_eq]
    exact ⟨fun h => h.symm.imp id Eq.symm, fun h => h.symm.imp Eq.symm id⟩
  roots_sub a ha := Array.mem_append_left _ (inv.roots_sub a ha)
  passed i hi hc := by
    rw [Array.mem_push]
    by_cases hic : i = cursor
    · subst hic
      exact .inr (Array.getElem_append_left h)
    · have hlt : i < cursor := by omega
      rw [Array.getElem_append_left (Nat.lt_trans hlt h)]
      exact .inl (inv.passed i _ hlt)
  closed a ha b hb := by
    rcases Array.mem_push.1 ha with ha | rfl
    · exact Array.mem_append_left _ (inv.closed a ha b hb)
    · exact Array.mem_append_right _ hb
  sound a ha := by
    rcases Array.mem_append.1 ha with ha | ha
    · exact inv.sound a ha
    · exact (inv.sound _ (Array.getElem_mem h)).step ha
  order_sub a ha := by
    rcases Array.mem_push.1 ha with ha | rfl
    · exact Array.mem_append_left _ (inv.order_sub a ha)
    · exact Array.mem_append_left _ (Array.getElem_mem h)

omit [LawfulBEq α] [LawfulHashable α] in
private theorem Inv.skip {next : α → Array α} {roots pending : Array α} {cursor : Nat}
    {seen : Std.HashSet α} {order : Array α} (inv : Inv next roots pending cursor seen order)
    (h : cursor < pending.size) (hs : pending[cursor] ∈ seen) :
    Inv next roots pending (cursor + 1) seen order :=
  { inv with
    passed := fun i hi hc => by
      by_cases hic : i = cursor
      · subst hic
        exact (inv.seen_iff _).1 hs
      · exact inv.passed i hi (by omega) }

private theorem closureLoop_spec {next : α → Array α} {roots : Array α} (pending : Array α)
    (cursor : Nat) (seen : Std.HashSet α) (order : Array α) (fuel : Nat)
    (inv : Inv next roots pending cursor seen order) (out : Array α)
    (h : closureLoop next pending cursor seen order fuel = some out) (a : α) :
    a ∈ out ↔ Reached next roots a := by
  fun_induction closureLoop next pending cursor seen order fuel with
  | case1 pending cursor seen order fuel hlt x hs ih =>
    exact ih (inv.skip hlt (Std.HashSet.mem_iff_contains.2 hs)) h
  | case2 pending cursor seen order fuel hlt x hs new hnew ih =>
    have := inv.visit hlt
    rw [show next pending[cursor] = #[] from Array.isEmpty_iff.1 hnew, Array.append_empty] at this
    exact ih this h
  | case3 => cases h
  | case4 pending cursor seen order hlt x hs new hnew fuel ih => exact ih (inv.visit hlt) h
  | case5 pending cursor seen order fuel hge =>
    cases h
    refine ⟨fun ha => inv.sound a (inv.order_sub a ha), ?_⟩
    have all : ∀ b ∈ pending, b ∈ out := fun b hb => by
      obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hb
      exact inv.passed i hi (by omega)
    rintro ⟨r, hr, hpath⟩
    induction hpath with
    | refl => exact all _ (inv.roots_sub r hr)
    | tail _ hstep ih => exact all _ (inv.closed _ ih _ hstep)

/-- **The search is complete and sound.** What it returns holds a name exactly when the roots lead
to it. -/
theorem mem_closure_iff {next : α → Array α} {roots : Array α} {fuel : Nat} {out : Array α}
    (h : closure next roots fuel = some out) (a : α) : a ∈ out ↔ Reached next roots a := by
  refine closureLoop_spec roots 0 ∅ #[] fuel ⟨by simp, fun _ h => h, by simp, by simp, ?_, by simp⟩
    out h a
  exact fun a ha => ⟨a, ha, .refl⟩

/-- The names of `univ` not seen yet, which bound the fuel that the search can still use. -/
private def unseen (univ : List α) (seen : Std.HashSet α) : Nat :=
  univ.countP fun a => !seen.contains a

private theorem unseen_insert_le (univ : List α) (seen : Std.HashSet α) (a : α) :
    unseen univ (seen.insert a) ≤ unseen univ seen := by
  refine List.countP_mono_left fun b _ h => ?_
  simp_all [Std.HashSet.contains_insert]

private theorem unseen_insert_lt {univ : List α} {seen : Std.HashSet α} {a : α} (ha : a ∈ univ)
    (hs : seen.contains a = false) : unseen univ (seen.insert a) < unseen univ seen := by
  induction univ with
  | nil => simp at ha
  | cons b bs ih =>
    have hle := unseen_insert_le bs seen a
    unfold unseen at ih hle ⊢
    simp only [List.countP_cons]
    by_cases hb : b = a
    · subst hb
      simp_all
      omega
    · have := ih ((List.mem_cons.1 ha).resolve_left (Ne.symm hb))
      have hc : (seen.insert a).contains b = seen.contains b := by
        simp [Std.HashSet.contains_insert, Ne.symm hb]
      rw [hc]
      omega

private theorem closureLoop_isSome {next : α → Array α} {univ : List α}
    (huniv : ∀ a, next a ≠ #[] → a ∈ univ) (pending : Array α) (cursor : Nat)
    (seen : Std.HashSet α) (order : Array α) (fuel : Nat) (hfuel : unseen univ seen ≤ fuel) :
    (closureLoop next pending cursor seen order fuel).isSome := by
  fun_induction closureLoop next pending cursor seen order fuel with
  | case1 pending cursor seen order fuel hlt x hs ih => exact ih hfuel
  | case2 pending cursor seen order fuel hlt x hs new hnew ih =>
    exact ih (Nat.le_trans (unseen_insert_le _ _ _) hfuel)
  | case3 pending cursor seen order hlt x hs new hnew =>
    have := unseen_insert_lt (huniv x (by simpa [new] using hnew)) (by simpa using hs)
    omega
  | case4 pending cursor seen order hlt x hs new hnew fuel ih =>
    have := unseen_insert_lt (huniv x (by simpa [new] using hnew)) (by simpa using hs)
    exact ih (by omega)
  | case5 => rfl

/-- The fuel does not run out when it is at least the number of names that lead somewhere. -/
theorem closure_isSome {next : α → Array α} {univ : List α} (huniv : ∀ a, next a ≠ #[] → a ∈ univ)
    (roots : Array α) {fuel : Nat} (hfuel : univ.length ≤ fuel) :
    (closure next roots fuel).isSome :=
  closureLoop_isSome huniv _ _ _ _ _ (Nat.le_trans List.countP_le_length hfuel)

end Search

/-! ## The facts of one constant -/

open Lean

-- One of the two alternatives never runs, whichever Lean builds this.
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The axioms `n` depends on, as `Lean.collectAxioms` finds them in `env`.

From Lean 4.38 an imported constant whose body is not loaded is reported apart from the axioms. It
counts as an axiom here, so `otherAxioms` refuses it: what it depends on is not known. The first
alternative is for 4.38 and the second for 4.37, which has no `collectAxiomsCore`. -/
@[no_expose]
def axiomsOf (env : Environment) (n : Name) : Array Name :=
  let _ : MonadEnv (StateM Environment) := { getEnv := get, modifyEnv := modify }
  by first
    | exact ((do let r ← collectAxiomsCore n; return r.axioms ++ r.unresolved) :
        StateM Environment (Array Name)).run' env
    | exact (collectAxioms n : StateM Environment (Array Name)).run' env

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The axioms of `axioms` that are not standard. -/
def otherAxioms (axioms : Array Name) : List Name :=
  axioms.toList.filter (!standardAxioms.contains ·)

theorem otherAxioms_eq_nil_iff {axioms : Array Name} :
    otherAxioms axioms = [] ↔ ∀ a ∈ axioms, a ∈ standardAxioms := by
  simp [otherAxioms, List.filter_eq_nil_iff]

def csimp? (env : Environment) (n : Name) : Option Compiler.CSimp.Entry :=
  (Compiler.CSimp.ext.getState env).map.find? n

/-- The constants of `c`'s type and body, in that order. -/
def constantsOf (c : ConstantInfo) : Array Name :=
  c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]

theorem mem_constantsOf {c : ConstantInfo} {m : Name} :
    m ∈ constantsOf c ↔ m ∈ c.type.getUsedConstants ∨
      ∃ v, c.value? (allowOpaque := true) = some v ∧ m ∈ v.getUsedConstants := by
  unfold constantsOf
  cases c.value? (allowOpaque := true) <;> simp

/-! ## A `csimp` theorem -/

/-- `type` states `@from = @to` for the entry's two constants, with the same distinct universe
parameters on both sides. -/
def statesSwap (e : Compiler.CSimp.Entry) (type : Expr) : Bool :=
  match type.eq? with
  | some (_, .const src us, .const dst vs) =>
    src == e.fromDeclName && dst == e.toDeclName && us == vs && us.all Level.isParam &&
      us.eraseDups.length == us.length
  | _ => false

/-- `==` on `Level` is an opaque function of Lean's kernel, so it stays in the statement. -/
theorem statesSwap_iff {e : Compiler.CSimp.Entry} {type : Expr} :
    statesSwap e type = true ↔ ∃ ty us vs,
      type.eq? = some (ty, .const e.fromDeclName us, .const e.toDeclName vs) ∧
        (us == vs) = true ∧ us.all Level.isParam = true ∧ us.eraseDups.length = us.length := by
  unfold statesSwap
  split
  · rename_i ty src us dst vs h
    simp only [h, Bool.and_eq_true, beq_iff_eq (α := Name), beq_iff_eq (α := Nat)]
    constructor
    · rintro ⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩
      exact ⟨_, _, _, rfl, h1, h2, h3⟩
    · rintro ⟨_, _, _, heq, h1, h2, h3⟩
      cases heq
      exact ⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩
  · rename_i hne
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨_, _, _, heq, -⟩
    exact hne _ _ _ _ _ heq

/-- Why the theorem of a `csimp` entry does not justify it. -/
def proofReasons (e : Compiler.CSimp.Entry) (info : ConstantInfo) (axioms : Array Name) :
    List String :=
  (if info.isTheorem then [] else [s!"csimp {e.thmName} is not a theorem"]) ++
    (if statesSwap e info.type then []
      else [s!"csimp {e.thmName} does not state @{e.fromDeclName} = @{e.toDeclName}"]) ++
    (otherAxioms axioms).map (s!"csimp {e.thmName} uses axiom {·}")

theorem proofReasons_eq_nil_iff {e : Compiler.CSimp.Entry} {info : ConstantInfo}
    {axioms : Array Name} :
    proofReasons e info axioms = [] ↔
      info.isTheorem = true ∧ statesSwap e info.type = true ∧ ∀ a ∈ axioms, a ∈ standardAxioms := by
  simp [proofReasons, otherAxioms_eq_nil_iff]

/-! ## Declaration ranges -/

/-- The declaration and the implementation of the `implemented_by` pair that `n` belongs to, where
`T.ctorIdx._impl` belongs to the pair of `T.ctorIdx`. -/
def implPair? (env : Environment) (n : Name) : Option (Name × Name) :=
  match n, Compiler.getImplementedBy? env n with
  | .str p "_impl", none => some (p, n)
  | _, some t => some (n, t)
  | _, none => none

/-- `CtorIdx.generatedCtorIdxImpl`, with the names that have no declaration range given. -/
def generated (env : Environment) (unranged : Name → Bool) (n target : Name) : Bool :=
  CtorIdx.generatedPair env n target && unranged n && unranged target

/-- The names whose declaration range a decision about `n` reads. -/
def rangeNames (env : Environment) (n : Name) : List Name :=
  (if (env.find? n).any (·.isPartial) then [n] else []) ++
    ((implPair? env n).map fun (a, b) => [a, b]).getD []

/-- The names of `rangeNames` for `ns` that have no declaration range. IO glue. -/
@[no_expose]
def unranged (env : Environment) (ns : Array Name) : CoreM (Std.HashSet Name) := do
  let mut found : Std.HashSet Name := {}
  for n in ns do
    for m in rangeNames env n do
      if (← findDeclarationRanges? m).isNone then found := found.insert m
  return found

theorem generated_congr {env : Environment} {u v : Name → Bool} {n a b : Name}
    (h : ∀ m ∈ rangeNames env n, u m = v m) (hp : implPair? env n = some (a, b)) :
    generated env u a b = generated env v a b := by
  have ha : u a = v a := h a (by simp [rangeNames, hp])
  have hb : u b = v b := h b (by simp [rangeNames, hp])
  simp only [generated, ha, hb]

/-! ## Fixtures -/

namespace Fixture

/-- 0 leads to 1 and 2, both lead to 3, and 3 leads back to 0. Nothing leads to 4 or 5. -/
def edges : Nat → Array Nat
  | 0 => #[1, 2]
  | 1 => #[3]
  | 2 => #[3, 3]
  | 3 => #[0]
  | 4 => #[5]
  | _ => #[]

#guard closure edges #[0] 4 == some #[0, 1, 2, 3]
#guard closure edges #[4, 2] 9 == some #[4, 2, 5, 3, 0, 1]
#guard closure edges #[0] 3 == none
#guard closure edges #[5, 6, 5] 0 == some #[5, 6]
#guard closure edges #[] 0 == some #[]

end Fixture

end MitosGate.CodeAudit
