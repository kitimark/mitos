module

public import Mitos.Core.Spec.Rules
public import Mitos.Proofs.Rules

@[expose] public section

/-!
# Links through a code index, for any list of protocols

An index says where each symbol is defined, used and implemented. It knows no protocol: a call of a
generated client and the method that answers it share no symbol. A `Protocol` says how to get from one
to the other, as steps over observations that some model states. The table below puts the two together.

It has no proof of its own beyond `table_ok`, which holds for every list of well-formed protocols.
`Proofs.rules_correct` then gives soundness, completeness, the exact assumptions and the exact gaps.
What they say is relative to the observations, so the index stays an assumption of each answer.
-/

namespace CodeIndex

open Mitos Mitos.Rules
open Mitos.Run (Placed)

def symbol (s : String) : Identity := ⟨"symbol", s⟩

/-- The text of a field of the last observation of the chain. -/
def lastField (n : String) (c : List Placed) : Option String :=
  c.getLast?.bind fun p => (p.obs.field? n).map (·.text)

def lastSymbol (n : String) (c : List Placed) : Option Identity := (lastField n c).map symbol

/-- The place is in the file of the last observation. -/
def sameFile (c : List Placed) (repo path : String) : Bool :=
  c.getLast?.any fun p => p.repo == repo && p.path == path

/-- How a protocol links a client symbol to a server symbol. -/
structure Protocol where
  name     : String
  gapTypes : List String := []
  /-- From the implementation of the client method to the use of the server type. -/
  out      : List Step
  /-- The server method, once `out` is done. -/
  server   : List Placed → Option Identity
  /-- From the server method to the implementation of the client method. -/
  back     : List Step
  /-- The client method, once `back` is done. -/
  client   : List Placed → Option Identity

def StepOk (gapTypes : List String) (st : Step) : Prop :=
  (∀ t ∈ gapTypes, t ∈ st.gaps ∨ t ∈ st.waived) ∧
    ∀ rs ∈ st.roles, ∀ c p, st.takes c p = true ∨ st.gapped c p = true → p.role ∈ rs

def allGaps (ps : List Protocol) : List String := ps.flatMap (·.gapTypes)

structure Protocol.Ok (all : List String) (p : Protocol) : Prop where
  out  : ∀ st ∈ p.out, StepOk all st
  back : ∀ st ∈ p.back, StepOk all st

/-! ## Steps of the index -/

def use (all : List String) (key : List Placed → Option Identity) : Step :=
  { types := ["code.ref"], join := some key, waived := all }

/-- The generated client is the implementation of its own interface. -/
def generatedImpl (all : List String) (key : List Placed → Option Identity) : Step :=
  { types := ["code.impl"], join := some key, ok := fun _ p => p.role == .generated
    waived := all, roles := some [.generated] }

/-- Generated stubs that answer "unimplemented" are not the handler, and mocks in tests are not. -/
def sourceImpl (all : List String) (key : List Placed → Option Identity) : Step :=
  { types := ["code.impl"], join := some key, ok := fun _ p => p.role == .source
    waived := all, roles := some [.source] }

/-! ## Questions

`Question` is closed and in the spec, so the experiment borrows two of its constructors. -/

/-- From the call of a client method to the methods that answer it. -/
def handlers : Question := .destination "code-index"
/-- From a method to the calls that reach it through a protocol. -/
def callers : Question := .source "code-index"
/-- From a definition to its uses. -/
def uses : Question := .definitions

def Protocol.handlerRule (all : List String) (p : Protocol) : Rule where
  name := "handler"
  param := [p.name]
  steps := { types := ["code.ref"] } :: generatedImpl all (lastSymbol "symbol") ::
    (p.out ++ [sourceImpl all p.server])
  value := lastOccurrence

def Protocol.callerRule (all : List String) (p : Protocol) : Rule where
  name := "caller"
  param := [p.name]
  steps := { types := ["code.impl"] } :: (p.back ++ [use all p.client])
  value := lastOccurrence

def useRules (all : List String) : List Rule :=
  [{ name := "use", steps := [{ types := ["code.def"] }, use all (lastSymbol "symbol")]
     value := lastOccurrence },
   { name := "use-through-interface"
     steps := [{ types := ["code.impl"] }, use all (lastSymbol "implements")], value := lastOccurrence }]

def table (ps : List Protocol) (subjects : List Nat) : Table where
  rules
    | .destination "code-index" => ps.map (·.handlerRule (allGaps ps))
    | .source "code-index" => ps.map (·.callerRule (allGaps ps))
    | .definitions => useRules (allGaps ps)
    | _ => []
  asks q p := q != .dependency && subjects.contains p.id
  gapTypes := allGaps ps

/-! ## The table is well-formed, for every list of protocols -/

theorem use_ok (all : List String) (k) : StepOk all (use all k) := by
  simp [StepOk, use]

theorem generatedImpl_ok (all : List String) (k) : StepOk all (generatedImpl all k) := by
  refine ⟨fun t h => .inr h, fun rs h c p hp => ?_⟩
  simp only [generatedImpl, Option.mem_def, Option.some.injEq] at h
  subst h
  rcases hp with hp | hp
  · simp only [Step.takes, generatedImpl, Bool.and_eq_true, beq_iff_eq] at hp; simp [hp.2]
  · simp [Step.gapped, generatedImpl] at hp

theorem sourceImpl_ok (all : List String) (k) : StepOk all (sourceImpl all k) := by
  refine ⟨fun t h => .inr h, fun rs h c p hp => ?_⟩
  simp only [sourceImpl, Option.mem_def, Option.some.injEq] at h
  subst h
  rcases hp with hp | hp
  · simp only [Step.takes, sourceImpl, Bool.and_eq_true, beq_iff_eq] at hp; simp [hp.2]
  · simp [Step.gapped, sourceImpl] at hp

theorem rules_cases (ps : List Protocol) (is : List Nat) (q : Question) :
    ((table ps is).rules q = ps.map (·.handlerRule (allGaps ps)) ∧ q = handlers) ∨
    ((table ps is).rules q = ps.map (·.callerRule (allGaps ps)) ∧ q = callers) ∨
    ((table ps is).rules q = useRules (allGaps ps) ∧ q = uses) ∨ (table ps is).rules q = [] := by
  simp only [table]
  split
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  · exact .inr (.inr (.inr rfl))

/-- A rule's name says its question. -/
theorem question_of_name {ps : List Protocol} {is : List Nat} {q : Question} {r : Rule}
    (h : r ∈ (table ps is).rules q) :
    (r.name = "handler" ∧ q = handlers) ∨ (r.name = "caller" ∧ q = callers) ∨
      ((r.name = "use" ∨ r.name = "use-through-interface") ∧ q = uses) := by
  rcases rules_cases ps is q with ⟨e, hq⟩ | ⟨e, hq⟩ | ⟨e, hq⟩ | e <;> rw [e] at h
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; exact .inl ⟨rfl, hq⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; exact .inr (.inl ⟨rfl, hq⟩)
  · simp only [useRules, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [hq]
  · simp at h

theorem steps_ok {ps : List Protocol} (ok : ∀ p ∈ ps, p.Ok (allGaps ps)) {is : List Nat}
    {q : Question} {r : Rule} (h : r ∈ (table ps is).rules q) :
    ∀ st ∈ r.steps.tail, StepOk (allGaps ps) st := by
  rcases rules_cases ps is q with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | e <;> rw [e] at h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    intro st hst
    simp only [Protocol.handlerRule, List.tail_cons, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hst
    rcases hst with rfl | hst | rfl
    · exact generatedImpl_ok _ _
    · exact (ok p hp).out st hst
    · exact sourceImpl_ok _ _
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    intro st hst
    simp only [Protocol.callerRule, List.tail_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hst
    rcases hst with hst | rfl
    · exact (ok p hp).back st hst
    · exact use_ok _ _
  · simp only [useRules, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> (intro st hst; simp only [List.tail_cons, List.mem_cons,
      List.not_mem_nil, or_false] at hst; subst hst; exact use_ok _ _)
  · simp at h

/-- The one theorem of the experiment: any protocols with distinct names and well-formed steps give a
table that the proved resolver takes. -/
theorem table_ok {ps : List Protocol} (names : (ps.map (·.name)).Nodup)
    (ok : ∀ p ∈ ps, p.Ok (allGaps ps)) (is : List Nat) : (table ps is).Ok where
  rule_unique q := by
    have key (f : Protocol → Rule) (n : String) (h : ∀ p, ((f p).name, (f p).param) = (n, [p.name])) :
        ((ps.map f).map fun r => (r.name, r.param)).Nodup := by
      rw [List.map_map, show ((fun r : Rule => (r.name, r.param)) ∘ f) =
        (fun x : String => (n, [x])) ∘ (·.name) from funext h, ← List.map_map]
      exact names.map fun a b h => by simpa using h
    rcases rules_cases ps is q with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | e <;> rw [e]
    · exact key _ "handler" fun _ => rfl
    · exact key _ "caller" fun _ => rfl
    · simp [useRules]
    · simp
  rule_question q q' r h r' h' hn _ := by
    rcases question_of_name h with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a | a, rfl⟩ <;>
      rcases question_of_name h' with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b | b, rfl⟩ <;>
      first | rfl | (rw [a, b] at hn; simp at hn)
  rests_trans := by simp [table]
  rests_irrefl := by simp [table]
  gaps_named q steps h st hst := by
    obtain ⟨r, hr, rfl⟩ : ∃ r ∈ (table ps is).rules q, r.steps = steps := by
      simpa [Table.paths, table] using h
    exact (steps_ok ok hr st hst).1
  roles_right q steps h st hst := by
    obtain ⟨r, hr, rfl⟩ : ∃ r ∈ (table ps is).rules q, r.steps = steps := by
      simpa [Table.paths, table] using h
    exact (steps_ok ok hr st hst).2
  dependency_ident s h := by simp [table] at h
  dependency_value r h := by simp [table] at h

end CodeIndex
