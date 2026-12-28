module

public import Mitos.Core.Spec.Run
public import Mathlib.Data.List.Dedup

@[expose] public section

/-!
# Rules over typed observations

A `Table` says, for each `Question`, which chains of observations answer it. A rule is a list of
steps, and each step sees only the observations that its own chain has already taken, so taking an
observation away can never make a new answer. The resolver is specified, and later proved, once for
any table that is `Ok`. A new relation adds rows.
-/

namespace Mitos.Rules

open Run (Placed)

/-! ## Questions, values and keys -/

inductive Question where
  | dependency
  | operation
  | contract
  | registrations
  | definitions
  | destination (env : String)
  | source (env : String)
  /-- The files that a module name can mean in one build context. -/
  | provider (context : String)
  deriving DecidableEq, Repr

/-- What an answer says. It holds only text and occurrence ids. -/
inductive Value where
  | occurrence (id : Nat)
  | operation (name : String)
  /-- `program` is given once a rule can tell it, and then for every answer of that rule. -/
  | registration (id : Nat) (program : Option String)
  | definition (name : String)
  | destination (env service : String)
  | source (program definition : String)
  | file (repo path : String)
  deriving DecidableEq, Repr

/-- The name of an answer: the rule, its parameters, and the ids of its chain from the subject on. -/
structure Key where
  rule    : String
  param   : List String
  support : List Nat
  deriving DecidableEq, Repr

/-! ## Tables -/

/-- One place in a chain. `near` says where the observation may be, `join` which identity it must
have (`some` of nothing takes nothing), and `ok` the rest. -/
structure Step where
  types  : List String
  join   : Option (List Placed → Option Identity) := none
  near   : List Placed → (repo path : String) → Bool := fun _ _ _ => true
  ok     : List Placed → Placed → Bool := fun _ _ => true
  /-- The gap types that can stand for this step, and which gaps of them do. -/
  gaps   : List String := []
  gapOk  : List Placed → Placed → Bool := fun _ _ => true
  /-- Where such a gap can be. By default anywhere, since the form that unsettles a step can be in
  another file than the step. -/
  gapNear : List Placed → (repo path : String) → Bool := fun _ _ _ => true
  /-- The gap types that a review found cannot hide this step. -/
  waived : List String := []
  /-- The roles of the files that the step looks in, or `none` for any. A file that was not read and has
  another role hides nothing from it (`Table.Ok.roles_right`). -/
  roles  : Option (List Role) := none

/-- The first step takes the subject of the question. -/
structure Rule where
  name  : String
  param : List String := []
  steps : List Step
  value : List Placed → Value

/-- Every chain of `upto` must go on by one of `ways`. One that cannot keeps the question open, so a
registration that nothing links is reported and does not vanish. The first step of `upto` takes the
subject, and a way sees the whole chain so far. -/
structure Debt where
  upto : List Step
  ways : List (List Step)

structure Table where
  rules    : Question → List Rule
  /-- The subjects of the question, answered or not. -/
  asks     : Question → Placed → Bool
  /-- The questions that must be settled too before an answer is confirmed, all of them: the list
  holds what its own members rest on. -/
  restsOn  : Question → List Question := fun _ => []
  debts    : Question → List Debt := fun _ => []
  /-- Every gap type that the models of this table declare. -/
  gapTypes : List String := []

/-! ## What a scan gives -/

/-- A file that the scan did not read. `none` stands for any path, or any type. -/
structure Skip where
  repo  : String
  path  : Option String
  types : Option (List String)
  /-- The role that the path gives the file. `none` stands for any role. -/
  role  : Option Role := none
  deriving DecidableEq, Repr

/-- A question that the scan could not state in full, such as one about a build context with a Lake
file that is a program. It hides rules and not observations, so it names its question. -/
structure Incomplete where
  question : Question
  why      : String
  deriving DecidableEq, Repr

structure Scan where
  placed     : List Placed
  skipped    : List Skip := []
  incomplete : List Incomplete := []

def Scan.WellFormed (S : Scan) : Prop := (S.placed.map (·.id)).Nodup

instance (S : Scan) : Decidable S.WellFormed := by unfold Scan.WellFormed; infer_instance

/-- The scan without the observations whose id is in `ids`. -/
def Scan.withdraw (ids : List Nat) (S : Scan) : Scan :=
  { S with placed := S.placed.filter fun p => !ids.contains p.id }

inductive Gap where
  /-- An observation of a gap type. -/
  | form (id : Nat)
  | file (skip : Skip)
  | question (what : Incomplete)
  deriving DecidableEq, Repr

/-! ## Chains -/

def Step.joins (st : Step) (c : List Placed) (p : Placed) : Bool :=
  match st.join with
  | none => true
  | some f => (f c).any fun i => p.ident == some i

/-- `p` can be the next observation of the chain `c`. A gap never is. -/
def Step.takes (st : Step) (c : List Placed) (p : Placed) : Bool :=
  !p.gap && st.types.contains p.obs.type && st.near c p.repo p.path && st.joins c p && st.ok c p

/-- Every way to go on from `c` by `steps`. -/
def extend (ps : List Placed) : List Step → List Placed → List (List Placed)
  | [], c => [c]
  | st :: rest, c => (ps.filter (st.takes c)).flatMap fun p => extend ps rest (c ++ [p])

/-- Every chain of `steps` whose first observation is `s`. -/
def chainsAt (ps : List Placed) (steps : List Step) (s : Placed) : List (List Placed) :=
  match steps with
  | [] => []
  | st :: rest => if st.takes [] s then extend ps rest [s] else []

/-- The chains from `c` that no observation carries on, each with the types it wanted next. -/
def stuck (ps : List Placed) : List Step → List Placed → List (List Placed × List String)
  | [], _ => []
  | st :: rest, c =>
    match ps.filter (st.takes c) with
    | [] => [(c, st.types)]
    | qs => qs.flatMap fun p => stuck ps rest (c ++ [p])

def stuckAt (ps : List Placed) (steps : List Step) (s : Placed) :
    List (List Placed × List String) :=
  match steps with
  | [] => []
  | st :: rest => if st.takes [] s then stuck ps rest [s] else []

def ids (c : List Placed) : List Nat := c.map (·.id)

def Rule.key (r : Rule) (c : List Placed) : Key := ⟨r.name, r.param, ids c⟩

/-- One chain of one rule. -/
structure Derivation where
  rule  : Rule
  chain : List Placed

def Derivation.key (d : Derivation) : Key := d.rule.key d.chain

def Derivation.value (d : Derivation) : Value := d.rule.value d.chain

def Derivation.origins (d : Derivation) : List Assumption := d.chain.map (·.origin)

/-- The reference: every answer of `q` about `s`, one for each chain. -/
def derivations (T : Table) (ps : List Placed) (q : Question) (s : Placed) : List Derivation :=
  if T.asks q s then
    (T.rules q).flatMap fun r => (chainsAt ps r.steps s).map (⟨r, ·⟩)
  else []

/-! ## Open items -/

/-- A chain that had to go on and did not: its ids, and the types that could have carried it on, each
once. -/
structure Unlinked where
  support : List Nat
  wants   : List String
  deriving DecidableEq, Repr

/-- An AI's word can open an item and cannot close one. A closed item shows in no answer's
assumptions, so nothing would say that an AI is behind it. -/
def Debt.unlinked (ps : List Placed) (d : Debt) (s : Placed) : List Unlinked :=
  let known := ps.filter (!·.origin.isAI)
  ((chainsAt ps d.upto s).filter fun c => d.ways.all fun w => (extend known w c).isEmpty).map
    fun c => ⟨ids c, (d.ways.flatMap fun w => (stuck known w c).flatMap (·.2)).dedup⟩

def unlinkedAt (T : Table) (ps : List Placed) (q : Question) (s : Placed) : List Unlinked :=
  if T.asks q s then (T.debts q).flatMap fun d => d.unlinked ps s else []

/-! ## Gaps -/

/-- The gap observation `p` could stand for the step after `c`. The step's `near` does not count, and its
`gapNear` does. -/
def Step.gapped (st : Step) (c : List Placed) (p : Placed) : Bool :=
  p.gap && st.gaps.contains p.obs.type && st.gapNear c p.repo p.path && st.gapOk c p

/-- The skipped file could hold this step where the step looks, or a gap for it where that can be. So a
file that was not read never gives more confidence than the same file read. One with a role that the step
does not look for hides nothing from it. -/
def Step.skipped (st : Step) (c : List Placed) (k : Skip) : Bool :=
  let may (ts : List String) : Bool := ts.any fun t => k.types.all (·.contains t)
  (k.role.all fun r => st.roles.all (·.contains r)) &&
    ((may st.gaps && k.path.all (st.gapNear c k.repo)) || (may st.types && k.path.all (st.near c k.repo)))

def Gap.stands (ps : List Placed) (st : Step) (c : List Placed) : Gap → Bool
  | .form i => ps.any fun p => p.id == i && st.gapped c p
  | .file k => st.skipped c k
  | .question _ => false

/-- The gap stands where some chain from `c` could go on. -/
def reaches (ps : List Placed) (g : Gap) : List Step → List Placed → Bool
  | [], _ => false
  | st :: rest, c =>
    g.stands ps st c || (ps.filter (st.takes c)).any fun p => reaches ps g rest (c ++ [p])

def reachesAt (ps : List Placed) (g : Gap) (steps : List Step) (s : Placed) : Bool :=
  match steps with
  | [] => false
  | st :: rest => st.takes [] s && reaches ps g rest [s]

/-- The step lists that decide `q`: those of its rules, and the part of each debt that must go on. -/
def Table.paths (T : Table) (q : Question) : List (List Step) :=
  (T.rules q).map (·.steps) ++ (T.debts q).map (·.upto)

def Scan.gaps (S : Scan) : List Gap :=
  (S.placed.filter (·.gap)).map (.form ·.id) ++ S.skipped.map .file ++ S.incomplete.map .question

/-- The gaps that could change what `q` says about `s`. -/
def gapsAt (T : Table) (S : Scan) (q : Question) (s : Placed) : List Gap :=
  if T.asks q s then
    S.gaps.filter fun g =>
      (match g with | .question b => b.question == q | _ => false) ||
        (T.paths q).any fun steps => reachesAt S.placed g steps s
  else []

/-! ## Well-formed tables -/

/-- An occurrence that answers a dependency is the last of its chain. -/
def lastOccurrence (c : List Placed) : Value := .occurrence ((ids c).getLastD 0)

structure Table.Ok (T : Table) : Prop where
  /-- A name with its parameters is one rule of one question, so a key says which rule made it. -/
  rule_unique : ∀ q, ((T.rules q).map fun r => (r.name, r.param)).Nodup
  rule_question : ∀ q q', ∀ r ∈ T.rules q, ∀ r' ∈ T.rules q',
    r.name = r'.name → r.param = r'.param → q = q'
  rests_trans : ∀ q, ∀ q' ∈ T.restsOn q, ∀ q'' ∈ T.restsOn q', q'' ∈ T.restsOn q
  rests_irrefl : ∀ q, q ∉ T.restsOn q
  /-- Each step after the subject names or waives every gap type, so none is left out in silence. -/
  gaps_named : ∀ q, ∀ steps ∈ T.paths q, ∀ st ∈ steps.tail, ∀ t ∈ T.gapTypes,
    t ∈ st.gaps ∨ t ∈ st.waived
  /-- A step takes nothing from a file of a role that it does not name, and no gap there stands for it. -/
  roles_right : ∀ q, ∀ steps ∈ T.paths q, ∀ st ∈ steps.tail, ∀ rs ∈ st.roles, ∀ c p,
    st.takes c p = true ∨ st.gapped c p = true → p.role ∈ rs
  /-- A dependency has an identity and a provider, so each of its answers is an edge. -/
  dependency_ident : ∀ s, T.asks .dependency s = true → s.ident.isSome
  dependency_value : ∀ r ∈ T.rules .dependency, r.value = lastOccurrence ∧ 2 ≤ r.steps.length

/-! ## Results -/

structure Answer where
  key     : Key
  value   : Value
  assumes : List Assumption
  status  : Status
  deriving DecidableEq, Repr

/-- Where a chain of a rule stopped, and the types it wanted next. -/
structure Stop where
  rule    : String
  param   : List String
  support : List Nat
  wants   : List String
  deriving DecidableEq, Repr

/-- All that is known about one question on one subject. No answer and no stop means that no rule
with a step takes the subject. -/
structure Finding where
  subject  : Nat
  answers  : List Answer
  stops    : List Stop
  gaps     : List Gap
  unlinked : List Unlinked
  deriving DecidableEq, Repr

/-- One finding for each subject of the question. -/
abbrev Resolver := Table → Scan → Question → List Finding

def stopsAt (T : Table) (ps : List Placed) (q : Question) (s : Placed) : List Stop :=
  if T.asks q s then
    (T.rules q).flatMap fun r => (stuckAt ps r.steps s).map fun x =>
      ⟨r.name, r.param, ids x.1, x.2⟩
  else []

/-- One value, no gap and no open item. -/
def Clear (T : Table) (S : Scan) (q : Question) (s : Placed) : Prop :=
  (∃ v, ∀ d ∈ derivations T S.placed q s, d.value = v) ∧ gapsAt T S q s = [] ∧
    unlinkedAt T S.placed q s = []

/-- A question that another one can rest on: it is clear, and an answer stands without an AI's
word. -/
def Settled (T : Table) (S : Scan) (q : Question) (s : Placed) : Prop :=
  Clear T S q s ∧ ∃ d ∈ derivations T S.placed q s, ∀ a ∈ d.origins, a.isAI = false

/-- What an answer to `q` needs to be confirmed, apart from what its own chain assumes. -/
def Supported (T : Table) (S : Scan) (q : Question) (s : Placed) : Prop :=
  Clear T S q s ∧ ∀ q' ∈ T.restsOn q, Settled T S q' s

/-- One value for all, decided by the first. -/
theorem one_value_iff {T : Table} {ps : List Placed} {q : Question} {s : Placed} :
    (∃ v, ∀ d ∈ derivations T ps q s, d.value = v) ↔
      ∀ d ∈ derivations T ps q s, ∀ v ∈ ((derivations T ps q s).head?.map (·.value)),
        d.value = v := by
  cases h : derivations T ps q s with
  | nil => exact ⟨fun _ => by simp, fun _ => ⟨.occurrence 0, by simp⟩⟩
  | cons d ds =>
    simp only [List.head?_cons, Option.map_some, Option.mem_def, Option.some.injEq,
      forall_eq']
    exact ⟨fun ⟨v, hv⟩ x hx => (hv x hx).trans (hv d (by simp)).symm, fun h => ⟨_, h⟩⟩

instance (T : Table) (S : Scan) (q : Question) (s : Placed) : Decidable (Clear T S q s) :=
  decidable_of_iff _ (and_congr_left' one_value_iff.symm)

instance (T : Table) (S : Scan) (q : Question) (s : Placed) : Decidable (Settled T S q s) := by
  unfold Settled; infer_instance

instance (T : Table) (S : Scan) (q : Question) (s : Placed) : Decidable (Supported T S q s) := by
  unfold Supported; infer_instance

/-! ## Edges -/

/-- An edge between repositories, for one dependency answer. -/
structure Edge extends repoKey : RepoKey where
  key     : Key
  assumes : List Assumption
  status  : Status
  through : List String
  deriving DecidableEq, Repr

/-- The chain of a key, read back from its ids. -/
def chainOf (ps : List Placed) (k : Key) : Option (List Placed) :=
  k.support.mapM fun i => ps.find? (·.id == i)

/-- The edge from the first observation of a chain to the last, through those between. -/
def edgeOf (ps : List Placed) (a : Answer) : Option Edge := do
  let c ← chainOf ps a.key
  let s ← c.head?
  let p ← c.getLast?
  let i ← s.ident
  pure { requiringRepo := s.repo, providingRepo := p.repo, ident := i, scope := s.scope
         key := a.key, assumes := a.assumes, status := a.status
         through := c.tail.dropLast.map (·.repo) }

/-- What a change of `x` can affect, over nodes of any type. A pair is `(changed, dependent)`. -/
abbrev Impact := (α : Type) → [DecidableEq α] → List (α × α) → α → List α

/-- The pairs of an edge: its consumer depends on its provider and on each repository between. -/
def Edge.pairs (e : Edge) : List (String × String) :=
  (e.providingRepo :: e.through).map (·, e.requiringRepo)

/-! ## Statements -/

/-- Lists with the same members, so that Lean can decide what a statement says of one scan. -/
instance {α : Type} [DecidableEq α] (l m : List α) : Decidable (∀ x, x ∈ l ↔ x ∈ m) :=
  decidable_of_iff ((∀ x ∈ l, x ∈ m) ∧ ∀ x ∈ m, x ∈ l)
    ⟨fun h x => ⟨h.1 x, h.2 x⟩, fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩⟩

/-- `s` is the observation that `f` is about. -/
def Finding.About (f : Finding) (S : Scan) (s : Placed) : Prop := s ∈ S.placed ∧ s.id = f.subject

/-- `P` holds of every finding, with the observation it is about. -/
def Each (R : Resolver) (P : Table → Scan → Question → Placed → Finding → Prop) : Prop :=
  ∀ T S q, T.Ok → S.WellFormed → ∀ f ∈ R T S q, ∀ s, f.About S s → P T S q s f

/-- One finding for each subject, in the order of the observations. -/
def SubjectsExact (R : Resolver) : Prop :=
  ∀ T S q, T.Ok → S.WellFormed → (R T S q).map (·.subject) = ids (S.placed.filter (T.asks q))

def Sound (R : Resolver) : Prop :=
  Each R fun T S q s f => ∀ a ∈ f.answers, ∃ d ∈ derivations T S.placed q s,
    d.key = a.key ∧ d.value = a.value

def Complete (R : Resolver) : Prop :=
  Each R fun T S q s f => ∀ d ∈ derivations T S.placed q s, ∃ a ∈ f.answers, a.key = d.key

def AssumptionsExact (R : Resolver) : Prop :=
  Each R fun T S q s f => ∀ a ∈ f.answers, ∀ d ∈ derivations T S.placed q s, d.key = a.key →
    ∀ x, x ∈ a.assumes ↔ x ∈ d.origins

/-- An answer is confirmed exactly when no AI is behind it, its question is clear, and every question
that it rests on is settled. -/
def StatusHonest (R : Resolver) : Prop :=
  Each R fun T S q s f => ∀ a ∈ f.answers,
    (a.status = .confirmed ↔ (∀ x ∈ a.assumes, x.isAI = false) ∧ Supported T S q s)

def GapsExact (R : Resolver) : Prop :=
  Each R fun T S q s f => ∀ g, g ∈ f.gaps ↔ g ∈ gapsAt T S q s

def StopsExact (R : Resolver) : Prop :=
  Each R fun T S q s f => ∀ x, x ∈ f.stops ↔ x ∈ stopsAt T S.placed q s

def UnlinkedExact (R : Resolver) : Prop :=
  Each R fun T S q s f => ∀ x, x ∈ f.unlinked ↔ x ∈ unlinkedAt T S.placed q s

def AnswersNodup (R : Resolver) : Prop :=
  Each R fun _ _ _ _ f => (f.answers.map (·.key)).Nodup

def AssumptionsNodup (R : Resolver) : Prop :=
  Each R fun _ _ _ _ f => ∀ a ∈ f.answers, a.assumes.Nodup

/-- No gap, stop or open item is listed twice. -/
def ReasonsNodup (R : Resolver) : Prop :=
  Each R fun _ _ _ _ f => f.gaps.Nodup ∧ f.stops.Nodup ∧ f.unlinked.Nodup

/-- The edges are those of the dependency answers, and no others. -/
def EdgesExact (R : Resolver) (E : Table → Scan → List Edge) : Prop :=
  ∀ T S, T.Ok → S.WellFormed → ∀ e, e ∈ E T S ↔
    ∃ f ∈ R T S .dependency, ∃ a ∈ f.answers, edgeOf S.placed a = some e

def EdgesNodup (E : Table → Scan → List Edge) : Prop :=
  ∀ T S, T.Ok → S.WellFormed → ((E T S).map Edge.key).Nodup

def ImpactCorrect (I : Impact) : Prop :=
  ∀ (α : Type) [DecidableEq α] (es : List (α × α)) (x y : α),
    y ∈ I α es x ↔ Relation.TransGen (fun a b => (a, b) ∈ es) x y

def ImpactNodup (I : Impact) : Prop :=
  ∀ (α : Type) [DecidableEq α] (es : List (α × α)) (x : α), (I α es x).Nodup

/-! ## Statements that follow from those (`Mitos.Core.Spec.Rules.Theorems`) -/

/-- The findings without an answer are those of the subjects that no chain answers. -/
def UnresolvedExact (R : Resolver) : Prop :=
  ∀ T S q, T.Ok → S.WellFormed → ∀ i, (∃ f ∈ R T S q, f.subject = i ∧ f.answers = []) ↔
    ∃ s ∈ S.placed, s.id = i ∧ T.asks q s = true ∧ derivations T S.placed q s = []

/-- No subject is dropped. -/
def Total (R : Resolver) : Prop :=
  ∀ T S q, T.Ok → S.WellFormed → ∀ s ∈ S.placed, T.asks q s = true → ∃ f ∈ R T S q, f.subject = s.id

/-- The keys of the answers to `q`. -/
def keys (R : Resolver) (T : Table) (S : Scan) (q : Question) : List Key :=
  (R T S q).flatMap fun f => f.answers.map (·.key)

/-- Without any set of observations, the answers are those whose support is whole. None is new. -/
def WithdrawExact (R : Resolver) : Prop :=
  ∀ T S q, T.Ok → S.WellFormed → ∀ del k,
    k ∈ keys R T (S.withdraw del) q ↔ k ∈ keys R T S q ∧ ∀ i ∈ k.support, i ∉ del

/-- Without the observations of one origin, the answers are those that did not assume it. -/
def RetractExact (R : Resolver) : Prop :=
  ∀ T S q, T.Ok → S.WellFormed → ∀ a k,
    k ∈ keys R T { S with placed := S.placed.filter fun p => p.origin != a } q ↔
      ∃ f ∈ R T S q, ∃ x ∈ f.answers, x.key = k ∧ a ∉ x.assumes

end Mitos.Rules
