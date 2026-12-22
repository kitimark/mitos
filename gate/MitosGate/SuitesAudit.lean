module

public import Lean.Meta.Basic
public import Lean.Compiler.CSimpAttr
public import Lean.Compiler.ExternAttr
public import Lean.Compiler.ImplementedByAttr
public import Lean.Compiler.InitAttr
public import Lean.Util.CollectAxioms
public import Lean.Util.Recognizers
public import MitosGate.AuditRun
public import MitosGate.AuditView
public import MitosGate.Base.Lookup
public import MitosGate.Base.Text
public import MitosGate.CodeAudit
public import MitosGate.CtorIdx
public import MitosGate.DecideList
public import MitosGate.Imports
public import MitosGate.IndexMod
public import MitosGate.Parallel.Reorder
public import MitosGate.Parallel.Sched
public import MitosGate.ShardAggregate
public import MitosGate.SuitesRecord
public import MitosGate.SuitesVerify

public section

/-!
Whether the proved code of the suites is what runs. `audit` reads the environment, and `verdict`
decides: `verdict_eq_none_iff` says what an accepted audit has checked, and `reached_clean` is the
part about the search. The search itself is `CodeAudit.closure`.

Glue, with no theorem: `declared` lists the environment's constants, `CodeAudit.unranged` reads the
declaration ranges that `verdict_congr` says are enough, and `Refusal.throw` prints.

`CodeAudit` is audited too, but by its own code. An override there that also makes the audit answer
wrongly, such as one of `closure` that leaves names out, hides itself. This module is not audited.
-/

namespace MitosGate.SuitesAudit

open Lean CodeAudit

def auditedRoots : List Name :=
  [`MitosGate.Base.Lookup, `MitosGate.Base.Text, `MitosGate.DecideList, `MitosGate.IndexMod,
    `MitosGate.Parallel, `MitosGate.ShardAggregate, `MitosGate.SuitesRecord, `MitosGate.SuitesVerify,
    `MitosGate.Imports, `MitosGate.AuditView, `MitosGate.AuditRun, `MitosGate.CodeAudit]

def fixtureRoots : List Name :=
  [`MitosGate.IndexMod.Fixture, `MitosGate.Parallel.Fixture, `MitosGate.ShardAggregate.Fixture,
    `MitosGate.SuitesRecord.Fixture, `MitosGate.SuitesVerify.Fixture, `MitosGate.AuditRun.Fixture]

/-- Every constant of `env`, in the order of its map. -/
def declared (env : Environment) : Array (Name × ConstantInfo) :=
  env.constants.fold (fun acc n c => acc.push (n, c)) #[]

/-- A constant of the toolchain's own modules, which the search does not enter. -/
def trusted (env : Environment) (n : Name) : Bool :=
  (env.getModuleIdxFor? n).any fun i =>
    [`Init, `Std, `Lean].contains (env.header.moduleNames[i.toNat]!).getRoot

/-! ## One constant -/

/-- For the compiled body of a recursive definition, whether that definition is a safe one. -/
def companionOfSafe? (env : Environment) (n : Name) : Option Bool :=
  (Compiler.isUnsafeRecName? n).map fun p =>
    (env.find? p).any (· matches .defnInfo { safety := .safe, .. })

/-- `n` belongs to an `implemented_by` pair that Lean generated. -/
def byLean (env : Environment) (unranged : Name → Bool) (n : Name) : Bool :=
  (implPair? env n).any fun (a, b) => generated env unranged a b

def hasInit (env : Environment) (n : Name) : Bool :=
  (getInitFnNameFor? env n).isSome || isIOUnitInitFn env n ||
    (getBuiltinInitFnNameFor? env n).isSome || isIOUnitBuiltinInitFn env n

/-- Why `n` may run other code than its definition. -/
def otherCode (env : Environment) (unranged : Name → Bool) (n : Name) (c : ConstantInfo) :
    List String :=
  let total := companionOfSafe? env n
  let lean := byLean env unranged n
  (if c.isUnsafe && !lean then ["unsafe"] else []) ++
    (if total == some false then ["the body of a partial definition"] else []) ++
    (if total == some true && !(c.isPartial && unranged n) then
      ["a compiled body written by hand"] else []) ++
    (if lean then [] else (Compiler.getImplementedBy? env n).toList.map (s!"implemented_by {·}")) ++
    (if (getExternAttrData? env n).isSome then ["extern"] else []) ++
    (if hasInit env n then ["init"] else [])

theorem otherCode_eq_nil_iff {env : Environment} {unranged : Name → Bool} {n : Name}
    {c : ConstantInfo} :
    otherCode env unranged n c = [] ↔
      (c.isUnsafe = true → byLean env unranged n = true) ∧
      (∀ safe, companionOfSafe? env n = some safe →
        safe = true ∧ c.isPartial = true ∧ unranged n = true) ∧
      (∀ t, Compiler.getImplementedBy? env n = some t → byLean env unranged n = true) ∧
      getExternAttrData? env n = none ∧ hasInit env n = false := by
  unfold otherCode
  rcases companionOfSafe? env n with _ | _ | _ <;>
    rcases Compiler.getImplementedBy? env n with _ | t <;>
    cases byLean env unranged n <;> cases c.isUnsafe <;> cases c.isPartial <;>
    cases unranged n <;> simp

/-- Why the `csimp` replacement of `n`, if it has one, is not justified. -/
def csimpReasons (env : Environment) (unranged : Name → Bool) (n : Name) : List String :=
  match csimp? env n with
  | none => []
  | some e =>
    (match env.find? e.thmName with
      | none => [s!"csimp theorem {e.thmName} is missing"]
      | some info => proofReasons e info (axiomsOf env e.thmName)) ++
    (match env.find? e.toDeclName with
      | none => [s!"csimp replacement {e.toDeclName} is missing"]
      | some repl => (otherCode env unranged e.toDeclName repl).map
          (s!"csimp replacement {e.toDeclName}: {·}")) ++
    (if (csimp? env e.toDeclName).isSome then
      [s!"csimp replacement {e.toDeclName} is itself replaced by csimp"] else [])

theorem csimpReasons_eq_nil_iff {env : Environment} {unranged : Name → Bool} {n : Name} :
    csimpReasons env unranged n = [] ↔ ∀ e, csimp? env n = some e →
      (∃ info, env.find? e.thmName = some info ∧ info.isTheorem = true ∧
        statesSwap e info.type = true ∧ ∀ a ∈ axiomsOf env e.thmName, a ∈ standardAxioms) ∧
      (∃ repl, env.find? e.toDeclName = some repl ∧
        otherCode env unranged e.toDeclName repl = []) ∧
      csimp? env e.toDeclName = none := by
  unfold csimpReasons
  cases csimp? env n with
  | none => simp
  | some e =>
    cases h1 : env.find? e.thmName <;> cases h2 : env.find? e.toDeclName <;>
      simp [h1, h2, proofReasons_eq_nil_iff, and_assoc]

/-! ## The search -/

/-- What the search reads after `n`: its `csimp` replacement, the constants of its type and body,
and the name that Lean gives the compiled body of a recursive definition. -/
def successors (env : Environment) (n : Name) : Array Name :=
  if trusted env n then #[] else
    match env.find? n with
    | none => #[]
    | some c => ((csimp? env n).map (·.toDeclName)).toArray ++ constantsOf c |>.push
        (Compiler.mkUnsafeRecName n)

/-- The constants under `auditedRoots`. -/
def audited (decls : Array (Name × ConstantInfo)) : Array (Name × ConstantInfo) :=
  decls.filter fun (n, _) => auditedRoots.any (·.isPrefixOf (privateToUserName n))

/-- The constants outside the toolchain that state `f = g` for two constants, each with `g`. -/
def swaps (env : Environment) (decls : Array (Name × ConstantInfo)) : Array (Name × Name) :=
  decls.filterMap fun (n, c) => match c.type.eq? with
    | some (_, .const _ _, .const g _) => if trusted env n then none else some (n, g)
    | _ => none

/-- The constants that a `csimp` theorem outside the toolchain replaces. -/
def overridden (env : Environment) : List Name :=
  let entries := (Compiler.CSimp.ext.getState env).map.toList
  (entries.filter fun (_, e) => !trusted env e.thmName).map (·.1)

/-- Where the search starts. -/
def searchRoots (env : Environment) (decls : Array (Name × ConstantInfo)) : Array Name :=
  (audited decls).map (·.1) ++ (swaps env decls).map (·.2) ++
    ((overridden env).filterMap fun n => (csimp? env n).map (·.toDeclName)).toArray

/-- The names the search reaches, in the order it reaches them. -/
def reach (env : Environment) (decls : Array (Name × ConstantInfo)) : Option (Array Name) :=
  closure (successors env) (searchRoots env decls) decls.size

/-- The search should reach `n`: it is audited, it can replace compiled code, or a reached constant
outside the toolchain that is declared leads to it. This names what the environment holds, not the
functions of the search, so `reached_iff` breaks when the search drops a step. -/
inductive Reaches (env : Environment) (decls : Array (Name × ConstantInfo)) : Name → Prop
  | audited {n c r} : (n, c) ∈ decls → r ∈ auditedRoots →
      r.isPrefixOf (privateToUserName n) = true → Reaches env decls n
  | swap {n c ty f us g vs} : (n, c) ∈ decls → trusted env n = false →
      c.type.eq? = some (ty, .const f us, .const g vs) → Reaches env decls g
  | override {n e e'} : (n, e) ∈ (Compiler.CSimp.ext.getState env).map.toList →
      trusted env e.thmName = false → csimp? env n = some e' → Reaches env decls e'.toDeclName
  | type {n c m} : Reaches env decls n → trusted env n = false → env.find? n = some c →
      m ∈ c.type.getUsedConstants → Reaches env decls m
  | body {n c v m} : Reaches env decls n → trusted env n = false → env.find? n = some c →
      c.value? (allowOpaque := true) = some v → m ∈ v.getUsedConstants → Reaches env decls m
  | csimp {n c e} : Reaches env decls n → trusted env n = false → env.find? n = some c →
      csimp? env n = some e → Reaches env decls e.toDeclName
  | compiled {n c} : Reaches env decls n → trusted env n = false → env.find? n = some c →
      Reaches env decls (Compiler.mkUnsafeRecName n)

theorem mem_successors {env : Environment} {n m : Name} :
    m ∈ successors env n ↔ trusted env n = false ∧ ∃ c, env.find? n = some c ∧
      ((∃ e, csimp? env n = some e ∧ e.toDeclName = m) ∨ m ∈ constantsOf c ∨
        m = Compiler.mkUnsafeRecName n) := by
  unfold successors
  cases trusted env n <;> cases env.find? n <;> simp

theorem mem_searchRoots {env : Environment} {decls : Array (Name × ConstantInfo)} {m : Name} :
    m ∈ searchRoots env decls ↔
      (∃ c, (m, c) ∈ decls ∧ ∃ r ∈ auditedRoots, r.isPrefixOf (privateToUserName m) = true) ∨
      (∃ n c ty f us vs, (n, c) ∈ decls ∧ trusted env n = false ∧
        c.type.eq? = some (ty, .const f us, .const m vs)) ∨
      ∃ n e e', (n, e) ∈ (Compiler.CSimp.ext.getState env).map.toList ∧
        trusted env e.thmName = false ∧ csimp? env n = some e' ∧ e'.toDeclName = m := by
  have hs : (∃ n, (n, m) ∈ swaps env decls) ↔ ∃ n c ty f us vs, (n, c) ∈ decls ∧
      trusted env n = false ∧ c.type.eq? = some (ty, .const f us, .const m vs) := by
    simp only [swaps, Array.mem_filterMap]
    constructor
    · rintro ⟨n, ⟨k, c⟩, hd, h⟩
      split at h
      · rename_i heq
        split at h
        · cases h
        · rename_i ht
          cases h
          exact ⟨_, _, _, _, _, _, hd, by simpa using ht, heq⟩
      · cases h
    · rintro ⟨n, c, ty, f, us, vs, hd, ht, heq⟩
      exact ⟨n, (n, c), hd, by simp [heq, ht]⟩
  have ho : (∃ n ∈ overridden env, ∃ e', csimp? env n = some e' ∧ e'.toDeclName = m) ↔
      ∃ n e e', (n, e) ∈ (Compiler.CSimp.ext.getState env).map.toList ∧
        trusted env e.thmName = false ∧ csimp? env n = some e' ∧ e'.toDeclName = m := by
    simp only [overridden, List.mem_map, List.mem_filter, Bool.not_eq_true']
    constructor
    · rintro ⟨_, ⟨⟨n, e⟩, ⟨h1, h2⟩, rfl⟩, e', h3, h4⟩
      exact ⟨n, e, e', h1, h2, h3, h4⟩
    · rintro ⟨n, e, e', h1, h2, h3, h4⟩
      exact ⟨n, ⟨(n, e), ⟨h1, h2⟩, rfl⟩, e', h3, h4⟩
  rw [← hs, ← ho]
  simp [searchRoots, audited]

/-- The search visits exactly the names it should reach. -/
theorem reached_iff {env : Environment} {decls : Array (Name × ConstantInfo)} {n : Name} :
    Reached (successors env) (searchRoots env decls) n ↔ Reaches env decls n := by
  constructor
  · rintro ⟨r, hr, hpath⟩
    induction hpath with
    | refl =>
      rcases mem_searchRoots.1 hr with ⟨c, hd, r, hr, hp⟩ | ⟨n, c, ty, f, us, vs, hd, ht, h⟩ |
        ⟨n, e, e', hm, ht, he, rfl⟩
      · exact .audited hd hr hp
      · exact .swap hd ht h
      · exact .override hm ht he
    | tail _ hstep ih =>
      obtain ⟨ht, c, hc, ⟨e, he, rfl⟩ | hm | rfl⟩ := mem_successors.1 hstep
      · exact .csimp ih ht hc he
      · rcases mem_constantsOf.1 hm with hm | ⟨v, hv, hm⟩
        · exact .type ih ht hc hm
        · exact .body ih ht hc hv hm
      · exact .compiled ih ht hc
  · have root {m} (h : m ∈ searchRoots env decls) :
        Reached (successors env) (searchRoots env decls) m := ⟨m, h, .refl⟩
    intro h
    induction h with
    | audited hd hr hp => exact root (mem_searchRoots.2 (.inl ⟨_, hd, _, hr, hp⟩))
    | swap hd ht h =>
      exact root (mem_searchRoots.2 (.inr (.inl ⟨_, _, _, _, _, _, hd, ht, h⟩)))
    | override hm ht he =>
      exact root (mem_searchRoots.2 (.inr (.inr ⟨_, _, _, hm, ht, he, rfl⟩)))
    | type _ ht hc hm ih =>
      exact ih.step (mem_successors.2 ⟨ht, _, hc, .inr (.inl (mem_constantsOf.2 (.inl hm)))⟩)
    | body _ ht hc hv hm ih =>
      exact ih.step
        (mem_successors.2 ⟨ht, _, hc, .inr (.inl (mem_constantsOf.2 (.inr ⟨_, hv, hm⟩)))⟩)
    | csimp _ ht hc he ih =>
      exact ih.step (mem_successors.2 ⟨ht, _, hc, .inl ⟨_, he, rfl⟩⟩)
    | compiled _ ht hc ih => exact ih.step (mem_successors.2 ⟨ht, _, hc, .inr (.inr rfl)⟩)

/-- What the search returns holds exactly the names it should reach. -/
theorem mem_reach_iff {env : Environment} {decls : Array (Name × ConstantInfo)}
    {order : Array Name} (h : reach env decls = some order) {n : Name} :
    n ∈ order ↔ Reaches env decls n :=
  (mem_closure_iff h n).trans reached_iff

/-! ## The verdict -/

inductive Refusal where
  | noDeclaration (root : Name)
  | noFixture (root : Name)
  | usesAxiom (n a : Name)
  | swapUsesAxiom (n a : Name)
  | badOverride (n : Name) (reasons : List String)
  | otherCode (n : Name) (reasons : List String)
  | badCSimp (n : Name) (reasons : List String)
  | unfinished

def Refusal.throw : Refusal → CoreM Unit
  | .noDeclaration r => throwError "SuitesAudit: no declaration found under {r}"
  | .noFixture r => throwError "SuitesAudit: no fixture theorem found under {r}"
  | .usesAxiom n a => throwError "SuitesAudit: {n} depends on non-standard axiom {a}"
  | .swapUsesAxiom n a =>
    throwError "SuitesAudit: {n} can swap compiled code and depends on axiom {a}"
  | .badOverride n reasons | .badCSimp n reasons =>
    throwError "SuitesAudit: {n} has invalid csimp override: {reasons}"
  | .otherCode n reasons =>
    throwError "SuitesAudit: {n} may run other code than its definition: {reasons}"
  | .unfinished => throwError "SuitesAudit: the search did not finish"

/-- The first root that no constant of `decls` is under. -/
def missing? (roots : List Name) (decls : Array (Name × ConstantInfo)) : Option Name :=
  roots.find? fun r => !decls.any fun (n, _) => r.isPrefixOf (privateToUserName n)

/-- The first name that depends on a non-standard axiom, with the first such axiom. -/
def firstAxiom? (env : Environment) (ns : Array Name) : Option (Name × Name) :=
  ns.toList.findSome? fun n => (otherAxioms (axiomsOf env n)).head?.map (n, ·)

/-- The refusal of one name that the search reached. -/
def refusal? (env : Environment) (unranged : Name → Bool) (n : Name) : Option Refusal :=
  if trusted env n then none else
    match env.find? n with
    | none => none
    | some c =>
      match otherCode env unranged n c, csimpReasons env unranged n with
      | [], [] => none
      | [], reasons => some (.badCSimp n reasons)
      | reasons, _ => some (.otherCode n reasons)

/-- The refusal of one constant that a `csimp` theorem from outside the toolchain replaces. -/
def overrideRefusal? (env : Environment) (unranged : Name → Bool) (n : Name) : Option Refusal :=
  match csimpReasons env unranged n with
  | [] => none
  | reasons => some (.badOverride n reasons)

/-- Why the audit refuses, given the names the search reached. `none` accepts. -/
def verdict (env : Environment) (unranged : Name → Bool) (decls : Array (Name × ConstantInfo))
    (order? : Option (Array Name)) : Option Refusal :=
  let everything := audited decls
  ((missing? auditedRoots everything).map .noDeclaration).or <|
  ((missing? fixtureRoots (everything.filter (·.2.isTheorem))).map .noFixture).or <|
  ((firstAxiom? env (everything.map (·.1))).map fun (n, a) => .usesAxiom n a).or <|
  ((firstAxiom? env ((swaps env decls).map (·.1))).map fun (n, a) => .swapUsesAxiom n a).or <|
  ((overridden env).findSome? (overrideRefusal? env unranged)).or <|
  match order? with
  | none => some .unfinished
  | some order => order.toList.findSome? (refusal? env unranged)

/-- `n` runs its own definition, or a `csimp` replacement that a checked theorem justifies. -/
def Clean (env : Environment) (unranged : Name → Bool) (n : Name) : Prop :=
  ∀ c, env.find? n = some c → otherCode env unranged n c = [] ∧ csimpReasons env unranged n = []

theorem missing?_eq_none_iff {roots : List Name} {decls : Array (Name × ConstantInfo)} :
    missing? roots decls = none ↔
      ∀ r ∈ roots, ∃ d ∈ decls, r.isPrefixOf (privateToUserName d.1) = true := by
  simp only [missing?, List.find?_eq_none, Bool.not_eq_true', Bool.not_eq_false, Array.any_eq_true']

theorem firstAxiom?_eq_none_iff {env : Environment} {ns : Array Name} :
    firstAxiom? env ns = none ↔ ∀ n ∈ ns, ∀ a ∈ axiomsOf env n, a ∈ standardAxioms := by
  simp [firstAxiom?, otherAxioms_eq_nil_iff]

theorem refusal?_eq_none_iff {env : Environment} {unranged : Name → Bool} {n : Name} :
    refusal? env unranged n = none ↔ (trusted env n = false → Clean env unranged n) := by
  unfold refusal? Clean
  cases trusted env n with
  | true => simp
  | false =>
    cases env.find? n with
    | none => simp
    | some c =>
      cases h1 : otherCode env unranged n c <;> cases h2 : csimpReasons env unranged n <;>
        simp [h1]

/-- Only a constant outside the toolchain leads anywhere, so the search has fuel for all of them. -/
theorem reach_isSome {env : Environment} {decls : Array (Name × ConstantInfo)}
    (hdecls : ∀ n c, env.find? n = some c → (n, c) ∈ decls) : (reach env decls).isSome := by
  refine closure_isSome (univ := decls.toList.map (·.1)) (fun n hn => ?_) _ (by simp)
  unfold successors at hn
  split at hn
  · simp at hn
  · split at hn
    · simp at hn
    · rename_i c hc
      exact List.mem_map.2 ⟨(n, c), by simpa using hdecls n c hc, rfl⟩

theorem overrideRefusal?_eq_none_iff {env : Environment} {unranged : Name → Bool} {n : Name} :
    overrideRefusal? env unranged n = none ↔ csimpReasons env unranged n = [] := by
  unfold overrideRefusal?
  cases csimpReasons env unranged n <;> simp

/-- **An accepted audit has checked every constant that its search should reach.** Each one outside
the toolchain runs its own definition or a justified replacement. -/
theorem reached_clean {env : Environment} {unranged : Name → Bool}
    {decls : Array (Name × ConstantInfo)}
    (h : verdict env unranged decls (reach env decls) = none) {n : Name}
    (hn : Reaches env decls n) (ht : trusted env n = false) : Clean env unranged n := by
  simp only [verdict, Option.or_eq_none_iff] at h
  obtain ⟨-, -, -, -, -, h⟩ := h
  split at h
  · cases h
  · rename_i order ho
    exact refusal?_eq_none_iff.1
      (List.findSome?_eq_none_iff.1 h n (by simpa using (mem_reach_iff ho).2 hn)) ht

/-- What the audit accepts, when `decls` lists the environment's constants: every audited module is
there with its fixtures, no audited constant and no theorem that can swap code uses another axiom,
every `csimp` entry from outside the toolchain is justified, and every reached constant is clean.
So the search's fuel never runs out, and running out is never the reason for a refusal. -/
theorem verdict_eq_none_iff {env : Environment} {unranged : Name → Bool}
    {decls : Array (Name × ConstantInfo)} (hdecls : ∀ n c, env.find? n = some c → (n, c) ∈ decls) :
    verdict env unranged decls (reach env decls) = none ↔
      (∀ r ∈ auditedRoots, ∃ d ∈ audited decls, r.isPrefixOf (privateToUserName d.1) = true) ∧
      (∀ r ∈ fixtureRoots, ∃ d ∈ audited decls, d.2.isTheorem = true ∧
        r.isPrefixOf (privateToUserName d.1) = true) ∧
      (∀ d ∈ audited decls, ∀ a ∈ axiomsOf env d.1, a ∈ standardAxioms) ∧
      (∀ s ∈ swaps env decls, ∀ a ∈ axiomsOf env s.1, a ∈ standardAxioms) ∧
      (∀ n ∈ overridden env, csimpReasons env unranged n = []) ∧
      ∀ n, Reaches env decls n → trusted env n = false → Clean env unranged n := by
  obtain ⟨order, ho⟩ := Option.isSome_iff_exists.1 (reach_isSome hdecls)
  have hmem : ∀ n, n ∈ order ↔ Reaches env decls n := fun _ => mem_reach_iff ho
  simp only [verdict, Option.or_eq_none_iff, Option.map_eq_none_iff, missing?_eq_none_iff,
    firstAxiom?_eq_none_iff, overrideRefusal?_eq_none_iff, ho, List.findSome?_eq_none_iff,
    refusal?_eq_none_iff, Array.mem_toList_iff, hmem, Array.mem_filter, Array.forall_mem_map,
    and_assoc]

/-! ## The ranges it reads -/

private theorem otherCode_congr {env : Environment} {u v : Name → Bool} {n : Name}
    {c : ConstantInfo} (hc : env.find? n = some c) (h : ∀ m ∈ rangeNames env n, u m = v m) :
    otherCode env u n c = otherCode env v n c := by
  have h1 : byLean env u n = byLean env v n := by
    unfold byLean
    cases hp : implPair? env n with
    | none => rfl
    | some p => simpa using generated_congr h hp
  have h2 : (c.isPartial && u n) = (c.isPartial && v n) := by
    cases hpart : c.isPartial with
    | false => rfl
    | true => rw [h n (by simp [rangeNames, hc, hpart])]
  simp only [otherCode, h1, h2]

private theorem csimpReasons_congr {env : Environment} {u v : Name → Bool} {n : Name}
    (h : ∀ e, csimp? env n = some e → ∀ m ∈ rangeNames env e.toDeclName, u m = v m) :
    csimpReasons env u n = csimpReasons env v n := by
  unfold csimpReasons
  cases he : csimp? env n with
  | none => rfl
  | some e =>
    cases hr : env.find? e.toDeclName with
    | none => simp only [hr]
    | some repl => simp only [hr, otherCode_congr hr (h e he)]

/-- The verdict reads declaration ranges only for `rangeNames` of the reached names, so `audit`
looks up no others. -/
theorem verdict_congr {env : Environment} {u v : Name → Bool} {decls : Array (Name × ConstantInfo)}
    {order : Array Name} (ho : reach env decls = some order)
    (h : ∀ n ∈ order, ∀ m ∈ rangeNames env n, u m = v m) :
    verdict env u decls (some order) = verdict env v decls (some order) := by
  have hmem := mem_closure_iff ho
  have h1 : ∀ n ∈ overridden env, csimpReasons env u n = csimpReasons env v n := fun n hn =>
    csimpReasons_congr fun e he => h _ <| (hmem _).2 ⟨_, by
      simp only [searchRoots, Array.mem_append, List.mem_toArray, List.mem_filterMap]
      exact .inr ⟨n, hn, by rw [he]; rfl⟩, .refl⟩
  have h2 : ∀ n ∈ order.toList, refusal? env u n = refusal? env v n := by
    intro n hn
    have hn : n ∈ order := by simpa using hn
    unfold refusal?
    split
    · rfl
    · rename_i ht
      cases hc : env.find? n with
      | none => rfl
      | some c =>
        have h3 : csimpReasons env u n = csimpReasons env v n :=
          csimpReasons_congr fun e he => h _ <| by
            obtain ⟨r, hr, hp⟩ := (hmem n).1 hn
            refine (hmem _).2 ⟨r, hr, hp.tail ?_⟩
            simp [successors, ht, hc, he]
        simp only [otherCode_congr hc (h n hn), h3]
  have h4 : ∀ (l : List Name) (f g : Name → Option Refusal), (∀ n ∈ l, f n = g n) →
      l.findSome? f = l.findSome? g := by
    intro l f g hfg
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.findSome?_cons, List.findSome?_cons, hfg a (by simp),
        ih fun n hn => hfg n (List.mem_cons_of_mem _ hn)]
  simp only [verdict]
  rw [h4 _ _ _ h2, h4 (overridden env) _ (overrideRefusal? env v) fun n hn => by
    simp only [overrideRefusal?, h1 n hn]]

def audit (_ : AuditView.PrivateView) : CoreM Unit := do
  let env ← getEnv
  let decls := declared env
  let order? := reach env decls
  let found ← unranged env (order?.getD #[])
  if let some refusal := verdict env found.contains decls order? then refusal.throw

end MitosGate.SuitesAudit
