module

public import Mitos.Core.Query.Result

@[expose] public section

/-!
# Which results are well formed

`Result.Ok` reads the result alone. It says that every reference resolves, that no summary disagrees
with what it sums up, and that the order is fixed. It does not say that the answers are right:
that they are what `Mitos.Rules`
derives from the snapshot is a separate statement (#1379).
-/

namespace Mitos.Query

open Run (Placed)
open Rules (Key Value)

/-! ## Order and references -/

/-- Witnesses stand by their support, read from the first occurrence on, then by rule and
parameters. -/
def Key.order (a b : Key) : Ordering :=
  (compare a.support b.support).then ((compare a.rule b.rule).then (compare a.param b.param))

def Key.Before (a b : Key) : Prop := Key.order a b = .lt

instance (a b : Key) : Decidable (Key.Before a b) := by unfold Key.Before; infer_instance

/-- The occurrences that a value names. -/
def _root_.Mitos.Rules.Value.refs : Value → List Nat
  | .occurrence i | .registration i _ => [i]
  | _ => []

def Finding.witnesses (f : Finding) : List Witness := f.answers.flatMap (·.witnesses)

def Reason.refs : Reason → List Nat
  | .noEnvironment ks | .unknownEnvironment ks => ks.flatMap (·.support)
  | .stopped _ _ support _ | .unlinked support _ => support
  | .noRule | .restsOn .. => []

def Finding.refs (f : Finding) : List Nat :=
  f.subject :: (f.answers.flatMap fun a => a.value.refs ++ a.witnesses.flatMap (·.key.support)) ++
    f.reasons.flatMap Reason.refs

def Trace.refs : Trace → List Nat
  | .noFile .. => []
  | .noSite _ _ clients => clients.flatten
  | .choose sites => sites
  | .site i fs => i :: fs.flatMap Finding.refs

def Dependencies.refs (d : Dependencies) : List Nat :=
  d.providers ++ d.findings.flatMap Finding.refs

def Body.refs : Body → List Nat
  | .trace t => t.refs
  | .dependencies d => d.refs
  | .graph d es => d.refs ++ es.flatMap (·.key.support)
  | .imports x => x.refs

def Gap.refs : Gap → List Nat
  | .form i => [i]
  | _ => []

/-- Every occurrence that the admitted part of a result names. -/
def Result.refs (r : Result) : List Nat := r.body.refs ++ r.coverage.gaps.flatMap Gap.refs

/-- The observations that a reason follows. Those that name a known environment are no part of an
answer, so an unsupported form or a test can name one. -/
def Reason.premises : Reason → List Nat
  | .stopped _ _ support _ | .unlinked support _ => support
  | .noRule | .noEnvironment _ | .unknownEnvironment _ | .restsOn .. => []

def Finding.premises (f : Finding) : List Nat :=
  f.subject :: f.witnesses.flatMap (·.key.support) ++ f.reasons.flatMap Reason.premises

def Dependencies.premises (d : Dependencies) : List Nat :=
  d.providers ++ d.findings.flatMap Finding.premises

def Body.premises : Body → List Nat
  | .trace (.noFile ..) => []
  | .trace (.noSite _ _ clients) => clients.flatten
  | .trace (.choose sites) => sites
  | .trace (.site i fs) => i :: fs.flatMap Finding.premises
  | .dependencies d | .graph d _ => d.premises
  | .imports x => x.refs

/-- The observation with an id. -/
def look (ev : List Placed) (i : Nat) : Option Placed := ev.find? (·.id == i)

/-! ## One order for each list

Two results that say the same are then one value, and have one JSON text. -/

def FileGap.index : FileGap → Nat
  | .unaskable => 0 | .link => 1 | .submodule => 2 | .notUtf8 => 3 | .tooLarge => 4 | .failed => 5
  | .refused => 6

def roleIndex : Option Role → Nat
  | none => 0 | some .source => 1 | some .test => 2 | some .example => 3 | some .generated => 4
  | some .vendored => 5 | some .fixture => 6

def Topic.index : Topic → Nat
  | .dependency => 0 | .operation => 1 | .contract => 2 | .registrations => 3 | .definitions => 4
  | .destination => 5 | .source => 6

def Gap.order (a b : Gap) : Ordering :=
  let rank : Gap → Nat × List String × Nat
    | .file r p e o w => (0, [r, p] ++ e.toList, 7 * w.index + roleIndex o)
    | .form i => (1, [], i)
    | .question t e w => (2, w :: e.toList, t.index)
    | .unnamed _ => (3, [], 0)
  (compare (rank a).1 (rank b).1).then
    ((compare (rank a).2.1 (rank b).2.1).then (compare (rank a).2.2 (rank b).2.2))

def Reason.order (a b : Reason) : Ordering :=
  let rank : Reason → Nat × List String × List Nat × List String
    | .noRule => (0, [], [], [])
    | .noEnvironment _ => (1, [], [], [])
    | .unknownEnvironment _ => (2, [], [], [])
    | .stopped r p s ws => (3, r :: p, s, ws)
    | .unlinked s ws => (4, [], s, ws)
    | .restsOn t _ => (5, [], [t.index], [])
  (compare (rank a).1 (rank b).1).then
    ((compare (rank a).2.1 (rank b).2.1).then
      ((compare (rank a).2.2.1 (rank b).2.2.1).then (compare (rank a).2.2.2 (rank b).2.2.2)))

/-- Strictly increasing, so nothing stands twice. -/
def Increasing {α : Type} (order : α → α → Ordering) (xs : List α) : Prop :=
  xs.Pairwise fun a b => order a b = .lt

instance {α : Type} (order : α → α → Ordering) (xs : List α) : Decidable (Increasing order xs) := by
  unfold Increasing; infer_instance

/-! ## One finding -/

def Topic.takes : Topic → Value → Bool
  | .dependency, .occurrence _ | .operation, .operation _ | .contract, .operation _
  | .registrations, .registration .. | .definitions, .definition _ | .destination, .destination ..
  | .source, .source .. => true
  | _, _ => false

/-- The questions that must be settled too before an answer is confirmed (`Finding.settled`). A
table's `restsOn` leaves out `registrations` and `definitions`, which count here only through an
open item, so a table states the debts of `registrations` at `definitions` and `source` too. -/
def Topic.restsOn : Topic → List Topic
  | .operation => [.contract]
  | .registrations => [.operation, .contract]
  | .definitions => [.operation, .contract, .registrations]
  | .source => [.operation, .contract, .registrations, .definitions, .destination]
  | .dependency | .contract | .destination => []

/-- The origins of a support, each once, in the order in which the support first meets them. -/
def origins (ev : List Placed) (w : Witness) : List Assumption :=
  (w.key.support.filterMap fun i => (look ev i).map (·.origin)).eraseDups

/-- A value belongs to the environment that was asked about. -/
def InEnv (env : Option String) : Value → Prop
  | .destination e _ => env = some e
  | _ => True

instance (env : Option String) : (v : Value) → Decidable (InEnv env v)
  | .destination _ _ => by unfold InEnv; infer_instance
  | .occurrence _ | .operation _ | .registration .. | .definition _ | .source .. | .file .. =>
    .isTrue trivial

/-- An occurrence that answers ends its support, and is not the subject alone. A registration is
within it, before its links. -/
def Value.In (support : List Nat) : Value → Prop
  | .occurrence i => support.tail.getLast? = some i
  | .registration i _ => i ∈ support.tail
  | _ => True

instance (support : List Nat) : (v : Value) → Decidable (Value.In support v)
  | .occurrence _ | .registration .. => by unfold Value.In; infer_instance
  | .operation _ | .definition _ | .destination .. | .source .. | .file .. => .isTrue trivial

def Reason.isUnlinked : Reason → Bool
  | .unlinked .. => true
  | _ => false

/-- Something may belong to an answer and could not be linked. -/
def Finding.hasOpen (f : Finding) : Bool := f.reasons.any (·.isUnlinked)

/-- A support starts at the subject and holds the occurrence that it answers with. Its assumptions
are the origins of its observations. It is confirmed exactly when nothing stands against it. `free`
says that each question it rests on is settled. -/
def Witness.Ok (ev : List Placed) (f : Finding) (free : Bool) (v : Value) (w : Witness) : Prop :=
  w.key.support.head? = some f.subject ∧ Value.In w.key.support v ∧
    (∀ e ∈ f.env.toList, e ∈ w.key.param) ∧ w.assumes = origins ev w ∧
    (w.status = .confirmed ↔
      f.outcome = .one ∧ f.gaps = [] ∧ f.hasOpen = false ∧ free = true ∧
        ∀ a ∈ w.assumes, a.isAI = false)

instance Witness.decidableOk (ev : List Placed) (f : Finding) (free : Bool) (v : Value)
    (w : Witness) : Decidable (w.Ok ev f free v) := by unfold Witness.Ok; infer_instance

def Reason.isStopped : Reason → Bool
  | .stopped .. => true
  | _ => false

def KnownOk (ks : List EnvName) : Prop :=
  Increasing compare (ks.map (·.name)) ∧ ∀ k ∈ ks, k.support ≠ [] ∧ k.support.Pairwise (· < ·)

instance (ks : List EnvName) : Decidable (KnownOk ks) := by unfold KnownOk; infer_instance

/-- A reason agrees with the finding that it stands in. -/
def Reason.Ok (f : Finding) : Reason → Prop
  | .noRule => f.answers = [] ∧ ∀ r ∈ f.reasons, r.isStopped = false
  | .noEnvironment ks => f.topic.takesEnv ∧ f.env = none ∧ KnownOk ks
  | .unknownEnvironment ks =>
    f.topic.takesEnv ∧ f.answers = [] ∧ f.env ≠ none ∧ (∀ k ∈ ks, f.env ≠ some k.name) ∧ KnownOk ks
  | .stopped _ _ support wants | .unlinked support wants =>
    support.head? = some f.subject ∧ Increasing compare wants
  | .restsOn t _ => t ∈ f.topic.restsOn

instance Reason.decidableOk (f : Finding) : (r : Reason) → Decidable (r.Ok f)
  | .noRule | .noEnvironment _ | .unknownEnvironment _ | .stopped .. | .unlinked ..
  | .restsOn .. => by
    unfold Reason.Ok; infer_instance

/-- Whether the gap says that this very question is not stated in full. -/
def Finding.isAbout (f : Finding) : Gap → Bool
  | .question t e _ => f.topic = t && f.env = e
  | _ => false

def Gap.isQuestion : Gap → Bool
  | .question .. => true
  | _ => false

/-- An incomplete question is one that can be asked: it has an environment exactly when its topic
takes one. -/
def Gap.Ok : Gap → Prop
  | .question t e _ => e.isSome = t.takesEnv
  | _ => True

instance : (g : Gap) → Decidable g.Ok
  | .question .. => by unfold Gap.Ok; infer_instance
  | .file .. | .form _ | .unnamed _ => .isTrue trivial

/-- An incomplete question reaches its own findings and no others. One that no rule takes may leave
it out. -/
def Finding.GapsFit (gaps : List Gap) (f : Finding) : Prop :=
  ∀ g ∈ gaps.zipIdx, g.1.isQuestion →
    (g.2 ∈ f.gaps → f.isAbout g.1) ∧ (f.isAbout g.1 → .noRule ∉ f.reasons → g.2 ∈ f.gaps)

instance (gaps : List Gap) (f : Finding) : Decidable (f.GapsFit gaps) := by
  unfold Finding.GapsFit; infer_instance

def Finding.Ok (ev : List Placed) (gaps : List Gap) (free : Bool) (f : Finding) : Prop :=
  f.outcome = f.topic.outcome f.answers.length ∧
    (f.answers.map (·.value)).Nodup ∧
    -- One occurrence is one value, so a registration has one program or none.
    (f.answers.flatMap (·.value.refs)).Nodup ∧
    (∀ a ∈ f.answers, a.witnesses ≠ [] ∧ f.topic.takes a.value ∧ InEnv f.env a.value ∧
      (a.witnesses.map (·.key)).Pairwise Key.Before ∧ ∀ w ∈ a.witnesses, w.Ok ev f free a.value) ∧
    (f.answers.filterMap fun a => a.witnesses.head?.map (·.key)).Pairwise Key.Before ∧
    (f.witnesses.map (·.key)).Nodup ∧
    (f.answers = [] → f.reasons ≠ []) ∧ Increasing Reason.order f.reasons ∧
    (∀ r ∈ f.reasons, r.Ok f) ∧
    f.gaps.Pairwise (· < ·) ∧ (∀ g ∈ f.gaps, g < gaps.length) ∧
    f.GapsFit gaps

instance Finding.decidableOk (ev : List Placed) (gaps : List Gap) (free : Bool) (f : Finding) :
    Decidable (f.Ok ev gaps free) := by unfold Finding.Ok; infer_instance

/-! ## Each query -/

/-- Whether a byte offset is in one of the occurrence's fields. The name of the enclosing function
is a field of each call in it, so an offset there meets all of them. -/
def Covers (p : Placed) (byte : Nat) : Prop :=
  ∃ f ∈ p.obs.fields, f.span.start ≤ byte ∧ byte < f.span.start + f.span.len

def At (ev : List Placed) (repo path : String) (byte i : Nat) : Prop :=
  ∃ p ∈ look ev i, p.repo = repo ∧ p.path = path ∧ Covers p byte

instance (p : Placed) (b : Nat) : Decidable (Covers p b) := by unfold Covers; infer_instance

instance (ev : List Placed) (repo path : String) (b i : Nat) : Decidable (At ev repo path b i) := by
  unfold At; infer_instance

/-- One value that stands without an AI's word, and no gap or open item that could stand for
another. The support of the answer above need not hold what settled this one, so an AI's word here
would show in no assumption there. Several registrations can have one handler, and only one of them
runs at the target, so for `registrations` and `definitions` only an open item counts. -/
def Finding.settled (f : Finding) : Bool :=
  !f.hasOpen && (f.topic = .registrations || f.topic = .definitions ||
    (f.outcome = .one && f.gaps.isEmpty &&
      f.witnesses.any fun w => w.assumes.all (!·.isAI)))

/-- What `f` rests on and is not settled, as the reasons that `f` must give. -/
def Finding.blockers (fs : List Finding) (f : Finding) : List Reason :=
  (fs.filter fun g => g.topic ∈ f.topic.restsOn && !g.settled).map
    fun g => .restsOn g.topic g.outcome

def Reason.isRestsOn : Reason → Bool
  | .restsOn .. => true
  | _ => false

/-- Whether a gap could hide a call of a file: it is a gap of the file, of a link or submodule above
it, or an unsupported form in it. -/
def Gap.hides (ev : List Placed) (repo path : String) : Gap → Bool
  | .file r p _ _ why => r == repo && (p == path ||
      ((why == .link || why == .submodule) && (p.toList ++ ['/']).isPrefixOf path.toList))
  | .form i => (look ev i).any fun q => q.repo == repo && q.path == path
  | .question .. | .unnamed _ => false

/-- An extractor has one reason for a file, so its name orders the list. -/
def Excluded.order (a b : Excluded) : Ordering := compare a.extractor b.extractor

/-- The gaps that could hide a call of one file, as positions. -/
def fileGaps (ev : List Placed) (gaps : List Gap) (repo path : String) : List Nat :=
  (gaps.zipIdx.filter fun g => g.1.hides ev repo path).map (·.2)

/-- The value is a registration in the support, and it names no other program. -/
def Runs (program : String) (support : List Nat) : Value → Prop
  | .registration i p => i ∈ support ∧ ∀ q ∈ p, q = program
  | _ => False

instance (program : String) (support : List Nat) : (v : Value) → Decidable (Runs program support v)
  | .registration .. => by unfold Runs; infer_instance
  | .occurrence _ | .operation _ | .definition _ | .destination .. | .source .. | .file .. =>
    .isFalse id

def Finding.gives (fs : List Finding) (v : Value) : Prop := ∃ g ∈ fs, ∃ a ∈ g.answers, a.value = v

instance (fs : List Finding) (v : Value) : Decidable (Finding.gives fs v) := by
  unfold Finding.gives; infer_instance

/-- A definition is reached through one of the trace's registrations. A source joins a definition
that the trace gives too, and each of its supports holds one of the trace's registrations and a
whole support of a target. A registration that names a program names the source's. So the source of
another candidate cannot stand in. -/
def Joins (fs : List Finding) (a : Answer) : Prop :=
  match a.value with
  | .definition _ => ∀ w ∈ a.witnesses, ∃ g ∈ fs, g.topic = .registrations ∧
      ∃ r ∈ g.answers, ∃ i ∈ r.value.refs, i ∈ w.key.support
  | .source program definition =>
    Finding.gives fs (.definition definition) ∧ ∀ w ∈ a.witnesses,
      (∃ g ∈ fs, ∃ r ∈ g.answers, Runs program w.key.support r.value) ∧
        ∃ g ∈ fs, g.topic = .destination ∧ ∃ x ∈ g.witnesses, x.key.support ⊆ w.key.support
  | _ => True

instance (fs : List Finding) : (a : Answer) → Decidable (Joins fs a)
  | ⟨.source .., _⟩ | ⟨.definition _, _⟩ => by unfold Joins; infer_instance
  | ⟨.occurrence _, _⟩ | ⟨.operation _, _⟩ | ⟨.registration .., _⟩
  | ⟨.destination .., _⟩ | ⟨.file .., _⟩ => .isTrue trivial

def Trace.Ok (ev : List Placed) (gaps : List Gap) (scopes : List Scope) (repo path : String)
    (byte : Nat) (env : Option String) : Trace → Prop
  | .noFile gs xs => gs = fileGaps ev gaps repo path ∧ Increasing Excluded.order xs ∧
      ∀ p ∈ ev, p.repo = repo → p.path ≠ path
  | .noSite gs xs cs => gs = fileGaps ev gaps repo path ∧ Increasing Excluded.order xs ∧
      Increasing compare cs ∧
      -- A client is one that this file uses, and not one of another file.
      ∀ c ∈ cs, ∃ i ∈ c.head?, ∃ p ∈ look ev i, p.repo = repo ∧ p.path = path
  | .choose sites => 2 ≤ sites.length ∧ sites.Pairwise (· < ·) ∧ ∀ i ∈ sites, At ev repo path byte i
  | .site i fs =>
    At ev repo path byte i ∧ fs.map (·.topic) = Topic.ofTrace ∧
      ∀ f ∈ fs, f.Ok ev gaps (f.blockers fs).isEmpty ∧ f.subject = i ∧
        f.env = (if f.topic.takesEnv then env else none) ∧
        -- With no environment there is no routing answer, so none was chosen in silence.
        (f.topic.takesEnv ∧ env = none → f.answers = []) ∧
        -- A contract declares an operation that the trace gives.
        (f.topic = .contract → ∀ a ∈ f.answers, ∃ g ∈ fs, g.topic = .operation ∧
          a.value ∈ g.answers.map (·.value)) ∧
        -- One path to source does not hide a conflict or a gap at a question that it rests on.
        f.reasons.filter (·.isRestsOn) = f.blockers fs ∧
        (∀ a ∈ f.answers, Joins fs a) ∧
        -- A test double supports nothing that production runs, and opens no item. So the scan is
        -- cut to the scopes before its rules run.
        ∀ j ∈ f.witnesses.flatMap (·.key.support) ++ f.reasons.flatMap Reason.premises,
          ∃ p ∈ look ev j, p.scope ∈ scopes

instance Trace.decidableOk (ev : List Placed) (g : List Gap) (ss : List Scope) (repo path : String)
    (b : Nat) (env : Option String) : (t : Trace) → Decidable (t.Ok ev g ss repo path b env)
  | .noFile .. | .noSite .. | .choose _ | .site .. => by unfold Trace.Ok; infer_instance

def Dependencies.Ok (ev : List Placed) (gaps : List Gap) (scopes : List Scope) (d : Dependencies) :
    Prop :=
  d.providers.Pairwise (· < ·) ∧ (d.findings.map (·.subject)).Pairwise (· < ·) ∧
    ∀ f ∈ d.findings, f.Ok ev gaps true ∧ f.topic = .dependency ∧ f.env = none ∧
      ∃ p ∈ look ev f.subject, p.scope ∈ scopes

instance Dependencies.decidableOk (ev : List Placed) (g : List Gap) (ss : List Scope)
    (d : Dependencies) : Decidable (d.Ok ev g ss) := by unfold Dependencies.Ok; infer_instance

/-- Whether one of a finding's answers is a provider that the query is about. -/
def Reaches (d : Dependencies) (f : Finding) : Prop :=
  ∃ a ∈ f.answers, ∃ i ∈ a.value.refs, i ∈ d.providers

/-- Each declaration that answers, and that the query is about, is one that it lists. -/
def Lists (d : Dependencies) (about : Nat → Prop) : Prop :=
  ∀ f ∈ d.findings, ∀ a ∈ f.answers, ∀ i ∈ a.value.refs, i ∈ d.providers ∨ ¬ about i

instance (d : Dependencies) (about : Nat → Prop) [∀ i, Decidable (about i)] :
    Decidable (Lists d about) := by unfold Lists; infer_instance

def Names (kind : Option String) (key : String) (p : Placed) : Prop :=
  ∃ i ∈ p.ident, i.key = key ∧ ∀ k ∈ kind, i.kind = k

instance (d : Dependencies) (f : Finding) : Decidable (Reaches d f) := by
  unfold Reaches; infer_instance

instance (kind : Option String) (key : String) (p : Placed) : Decidable (Names kind key p) := by
  unfold Names; infer_instance

/-- An edge repeats what its witness and the evidence say, for a reader who wants only edges. -/
def RepoEdge.Ok (ev : List Placed) (f : Finding) (v : Value) (w : Witness) (e : RepoEdge) : Prop :=
  e.key = w.key ∧
    (∃ p ∈ look ev f.subject, e.requiringRepo = p.repo ∧ some e.ident = p.ident ∧
      e.scope = p.scope) ∧
    (∃ i ∈ v.refs, ∃ p ∈ look ev i, e.providingRepo = p.repo) ∧
    e.through = w.key.support.tail.dropLast.filterMap fun i => (look ev i).map (·.repo)

instance RepoEdge.decidableOk (ev : List Placed) (f : Finding) (v : Value) (w : Witness)
    (e : RepoEdge) : Decidable (e.Ok ev f v w) := by unfold RepoEdge.Ok; infer_instance

def Dependencies.supports (d : Dependencies) : List (Finding × Value × Witness) :=
  d.findings.flatMap fun f => f.answers.flatMap fun a => a.witnesses.map fun w => (f, a.value, w)

/-! ## Imports -/

/-- Each witness rests on this import alone, and no two have one key. They have one status. -/
def ImportStep.Ok (ev : List Placed) (s : ImportStep) : Prop :=
  s.witnesses ≠ [] ∧ (s.witnesses.map (·.key)).Nodup ∧
    ∀ w ∈ s.witnesses, w.key.support = [s.imp] ∧ w.assumes = origins ev w ∧
      ∀ w' ∈ s.witnesses, w'.status = w.status

instance (ev : List Placed) (s : ImportStep) : Decidable (s.Ok ev) := by
  unfold ImportStep.Ok; infer_instance

/-- The import stands in the file. -/
def InFile (ev : List Placed) (i : Nat) (f : FileRef) : Prop :=
  ∃ p ∈ look ev i, p.repo = f.repo ∧ p.path = f.path

def InRepo (ev : List Placed) (i : Nat) (repo : String) : Prop := ∃ p ∈ look ev i, p.repo = repo

instance (ev : List Placed) (i : Nat) (f : FileRef) : Decidable (InFile ev i f) := by
  unfold InFile; infer_instance

instance (ev : List Placed) (i : Nat) (r : String) : Decidable (InRepo ev i r) := by
  unfold InRepo; infer_instance

/-- The nearest first, each once and at least one step away. A support is a step of an import `inside` the node,
and each step is a support. A confirmed node has a support that is confirmed. -/
def Ranked {α : Type} (inside : Nat → α → Prop) (l : List (Modules.Affected α)) (ss : List ImportStep) :
    Prop :=
  (l.map (·.node)).Nodup ∧ (l.map (·.distance)).Pairwise (· ≤ ·) ∧
    (∀ m ∈ l, 1 ≤ m.distance ∧ m.supports ≠ [] ∧ m.supports.Nodup ∧
      (∀ i ∈ m.supports, inside i m.node ∧ i ∈ ss.map (·.imp)) ∧
      (m.status = .confirmed → ∃ s ∈ ss, s.imp ∈ m.supports ∧ ∃ w ∈ s.witnesses, w.status = .confirmed)) ∧
    ∀ s ∈ ss, ∃ m ∈ l, s.imp ∈ m.supports

instance {α : Type} [DecidableEq α] (inside : Nat → α → Prop) [∀ i a, Decidable (inside i a)]
    (l : List (Modules.Affected α)) (ss : List ImportStep) : Decidable (Ranked inside l ss) := by
  unfold Ranked; infer_instance

/-- The positions are those of steps that lead from `a` to `b`: each import stands in the file where the step
before it ends. -/
def Follows (ev : List Placed) (ss : List ImportStep) : List Nat → FileRef → FileRef → Prop
  | [], _, _ => False
  | [i], a, b => ∃ s ∈ ss[i]?, InFile ev s.imp a ∧ s.file = b
  | i :: j :: r, a, b => ∃ s ∈ ss[i]?, InFile ev s.imp a ∧ Follows ev ss (j :: r) s.file b

instance Follows.decidable (ev : List Placed) (ss : List ImportStep) :
    (r : List Nat) → (a b : FileRef) → Decidable (Follows ev ss r a b)
  | [], _, _ => .isFalse id
  | [i], a, b => inferInstanceAs (Decidable (∃ s ∈ ss[i]?, InFile ev s.imp a ∧ s.file = b))
  | i :: j :: r, a, b =>
    have := fun s : ImportStep => Follows.decidable ev ss (j :: r) s.file b
    inferInstanceAs (Decidable (∃ s ∈ ss[i]?, InFile ev s.imp a ∧ Follows ev ss (j :: r) s.file b))

/-- The answer is of the kind that the query asks for, and it agrees with its steps and their evidence. -/
def Reached.Ok (ev : List Placed) (ss : List ImportStep) : Query → Reached → Prop
  | _, .unknown w => w ≠ [] ∧ ss = []
  | .impact (.file _) _, .files l => Ranked (InFile ev) l ss
  | .impact (.repository _) _, .repositories l => Ranked (InRepo ev) l ss
  | .path a b n _, .routes bound listed sole => (∀ k ∈ n, bound = k) ∧
      (sole.Nodup ∧ sole ⊆ ss.map (·.imp)) ∧
      ∀ l ∈ listed, l.routes.Nodup ∧ ∀ w ∈ l.routes, w.length ≤ bound ∧ Follows ev ss w a b
  | _, _ => False

instance Reached.decidableOk (ev : List Placed) (ss : List ImportStep) :
    (q : Query) → (f : Reached) → Decidable (f.Ok ev ss q)
  | .impact (.file _) _, .files _ | .impact (.repository _) _, .repositories _
  | .path .., .routes .. => by unfold Reached.Ok; infer_instance
  | .trace .., .unknown _ | .providers, .unknown _ | .consumers .., .unknown _ | .explain .., .unknown _
  | .graph, .unknown _ | .impact .., .unknown _ | .path .., .unknown _ => by
    unfold Reached.Ok; infer_instance
  | .trace .., .files _ | .trace .., .repositories _ | .trace .., .routes ..
  | .providers, .files _ | .providers, .repositories _ | .providers, .routes ..
  | .consumers .., .files _ | .consumers .., .repositories _ | .consumers .., .routes ..
  | .explain .., .files _ | .explain .., .repositories _ | .explain .., .routes ..
  | .graph, .files _ | .graph, .repositories _ | .graph, .routes ..
  | .path .., .files _ | .path .., .repositories _
  | .impact (.file _) _, .repositories _ | .impact (.file _) _, .routes ..
  | .impact (.repository _) _, .files _ | .impact (.repository _) _, .routes .. => .isFalse id

def Reached.isUnknown : Reached → Bool
  | .unknown _ => true
  | _ => false

/-- The context that was asked for answers, whatever it knows. Else each that answers knows all that the query
names, and they stand in the order of the snapshot. That none is left out needs the snapshot, so it is not
said here. -/
def Imports.Ok (ev : List Placed) (q : Query) (x : Imports) : Prop :=
  q.aboutImports = true ∧ x.contexts.Nodup ∧ (x.answers.map (·.context)).Sublist x.contexts ∧
    (match q.context with
      | some c => x.answers.map (·.context) = [c]
      | none => ∀ a ∈ x.answers, a.found.isUnknown = false) ∧
    ∀ a ∈ x.answers, a.found.Ok ev a.steps q ∧ (a.steps.map fun s => (s.imp, s.file)).Nodup ∧
      (∀ s ∈ a.steps, s.Ok ev) ∧ a.gaps.Nodup ∧ a.likely.Nodup

instance (ev : List Placed) (q : Query) (x : Imports) : Decidable (x.Ok ev q) := by
  unfold Imports.Ok
  cases q.context <;> infer_instance

def Body.Ok (ev : List Placed) (gaps : List Gap) (r : Request) : Body → Prop
  | .trace t => match r.query with
    | .trace repo path byte env => t.Ok ev gaps r.scopes repo path byte env
    | _ => False
  | .dependencies d => d.Ok ev gaps r.scopes ∧ match r.query with
    | .providers => Lists d (fun _ => True) ∧ ∀ f ∈ d.findings, Reaches d f
    | .consumers kind key =>
      d.unlisted = 0 ∧ (∀ i ∈ d.providers, ∃ p ∈ look ev i, Names kind key p) ∧
        Lists d (fun i => ∃ p ∈ look ev i, Names kind key p) ∧
        ∀ f ∈ d.findings, Reaches d f ∨
          (f.answers = [] ∧ ∃ p ∈ look ev f.subject, Names kind key p)
    | .explain c p =>
      (∀ i ∈ d.providers, ∃ q ∈ look ev i, q.repo = p) ∧
        Lists d (fun i => ∃ q ∈ look ev i, q.repo = p) ∧
        ∀ f ∈ d.findings, Reaches d f ∧ ∃ q ∈ look ev f.subject, q.repo = c
    | _ => False
  | .graph d es => d.Ok ev gaps r.scopes ∧ r.query = .graph ∧ d.unlisted = 0 ∧
    Lists d (fun _ => True) ∧ d.supports.length = es.length ∧
    ∀ x ∈ d.supports.zip es, x.2.Ok ev x.1.1 x.1.2.1 x.1.2.2
  | .imports x => x.Ok ev r.query

instance Body.decidableOk (ev : List Placed) (g : List Gap) :
    (r : Request) → (b : Body) → Decidable (b.Ok ev g r)
  | ⟨_, .trace .., _⟩, .trace _ | ⟨_, .providers, _⟩, .dependencies _
  | ⟨_, .consumers .., _⟩, .dependencies _ | ⟨_, .explain .., _⟩, .dependencies _
  | _, .graph .. | _, .imports _ => by unfold Body.Ok; infer_instance
  | ⟨_, .providers, _⟩, .trace _ | ⟨_, .consumers .., _⟩, .trace _
  | ⟨_, .explain .., _⟩, .trace _ | ⟨_, .graph, _⟩, .trace _
  | ⟨_, .impact .., _⟩, .trace _ | ⟨_, .path .., _⟩, .trace _ => .isFalse id
  | ⟨_, .trace .., _⟩, .dependencies _ | ⟨_, .graph, _⟩, .dependencies _
  | ⟨_, .impact .., _⟩, .dependencies _ | ⟨_, .path .., _⟩, .dependencies _ => .isFalse (·.2)

/-! ## The whole result -/

/-- A field's length is the size of its text, so an offset and a text cannot drift apart. -/
def Sized (p : Placed) : Prop :=
  p.site ∈ p.obs.fields.map (·.span) ∧ ∀ f ∈ p.obs.fields, f.text.utf8ByteSize = f.span.len

def Result.Ok (r : Result) : Prop :=
  r.request.Ok ∧
    (r.evidence.map (·.id)).Pairwise (· < ·) ∧ (∀ p ∈ r.evidence, Sized p) ∧
    r.refs ⊆ r.evidence.map (·.id) ∧ r.evidence.map (·.id) ⊆ r.refs ∧
    Increasing Gap.order r.coverage.gaps ∧
    (∀ g ∈ r.coverage.gaps, g.Ok) ∧
    -- An unsupported form is a gap, and no answer rests on it or is about it. So a table asks
    -- about none.
    (∀ p ∈ r.evidence, p.gap = true ↔ .form p.id ∈ r.coverage.gaps) ∧
    (∀ p ∈ r.evidence, p.gap = true → p.id ∉ r.body.premises) ∧
    r.body.Ok r.evidence r.coverage.gaps r.request ∧
    ∀ d ∈ r.diagnostics, d.Ok

instance (p : Placed) : Decidable (Sized p) := by unfold Sized; infer_instance

instance Result.decidableOk (r : Result) : Decidable r.Ok := by unfold Result.Ok; infer_instance

def Response.Ok : Response → Prop
  | .result r => r.Ok
  | .error _ => True

instance Response.decidableOk : (r : Response) → Decidable r.Ok
  | .result r => Result.decidableOk r
  | .error _ => .isTrue trivial

/-! ## What a well-formed result gives -/

/-- Every reference finds one observation, and no other observation has its id. -/
theorem Result.Ok.resolves {r : Result} (h : r.Ok) {i : Nat} (hi : i ∈ r.refs) :
    ∃! p, p ∈ r.evidence ∧ p.id = i := by
  obtain ⟨-, hs, -, hr, -⟩ := h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hr hi)
  have hn : (r.evidence.map (·.id)).Nodup := hs.imp Nat.ne_of_lt
  exact ⟨p, ⟨hp, rfl⟩, fun q hq => List.inj_on_of_nodup_map hn hq.1 hp hq.2⟩

/-- Two values are never one answer, and neither is confirmed. -/
theorem Finding.Ok.conflict {ev : List Placed} {n : List Gap} {free : Bool} {f : Finding}
    (h : f.Ok ev n free) {a b : Answer} (ha : a ∈ f.answers) (hb : b ∈ f.answers)
    (hab : a.value ≠ b.value) : f.outcome ≠ .one ∧ ∀ w ∈ f.witnesses, w.status = .inferred := by
  obtain ⟨ho, -, -, hw, -⟩ := h
  have hlen : f.outcome ≠ .one := by
    rw [ho]
    rcases hf : f.answers with _ | ⟨x, _ | ⟨y, l⟩⟩
    · simp [hf] at ha
    · rw [hf, List.mem_singleton] at ha hb
      exact absurd (by rw [ha, hb]) hab
    · simp only [List.length_cons, Topic.outcome]
      split <;> simp
  refine ⟨hlen, fun w hm => ?_⟩
  obtain ⟨c, hc, hwc⟩ := List.mem_flatMap.1 hm
  cases hst : w.status with
  | inferred => rfl
  | confirmed => exact absurd (((hw c hc).2.2.2.2 w hwc).2.2.2.2.1 hst).1 hlen

/-- A trace with no environment gives no target and no source. -/
theorem Trace.Ok.no_environment {ev : List Placed} {gs : List Gap} {ss : List Scope} {b i : Nat}
    {repo path : String} {fs : List Finding} (h : (Trace.site i fs).Ok ev gs ss repo path b none) :
    ∀ f ∈ fs, f.topic.takesEnv = true → f.outcome = .unresolved ∧ f.reasons ≠ [] := by
  intro f hf ht
  obtain ⟨hok, -, -, hnone, -⟩ := h.2.2 f hf
  have ha := hnone ⟨ht, rfl⟩
  exact ⟨by rw [hok.1, ha]; rfl, hok.2.2.2.2.2.2.1 ha⟩

/-- While an item is open, no answer to its question is confirmed. -/
theorem Finding.Ok.unlinked {ev : List Placed} {n : List Gap} {free : Bool} {f : Finding}
    (h : f.Ok ev n free) {s : List Nat} {ts : List String} (hr : .unlinked s ts ∈ f.reasons) :
    ∀ w ∈ f.witnesses, w.status = .inferred := by
  intro w hm
  obtain ⟨c, hc, hwc⟩ := List.mem_flatMap.1 hm
  have ho : f.hasOpen = true := List.any_eq_true.2 ⟨_, hr, rfl⟩
  cases hst : w.status with
  | inferred => rfl
  | confirmed =>
    have := ((h.2.2.2.1 c hc).2.2.2.2 w hwc).2.2.2.2.1 hst
    simp [ho] at this

/-- A confirmed answer of a trace rests on settled questions only. -/
theorem Trace.Ok.settled {ev : List Placed} {gs : List Gap} {ss : List Scope} {b i : Nat}
    {repo path : String} {env : Option String} {fs : List Finding}
    (h : (Trace.site i fs).Ok ev gs ss repo path b env) {f g : Finding} (hf : f ∈ fs) (hg : g ∈ fs)
    (ht : g.topic ∈ f.topic.restsOn) {w : Witness} (hw : w ∈ f.witnesses)
    (hc : w.status = .confirmed) : g.settled = true := by
  obtain ⟨c, hcm, hwc⟩ := List.mem_flatMap.1 hw
  have he := (((h.2.2 f hf).1.2.2.2.1 c hcm).2.2.2.2 w hwc).2.2.2.2.1 hc
  have hb : f.blockers fs = [] := by simpa using he.2.2.2.1
  by_contra hn
  have : Reason.restsOn g.topic g.outcome ∈ f.blockers fs :=
    List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, by simp [ht, Bool.eq_false_iff.2 hn]⟩, rfl⟩
  simp [hb] at this

/-- The admitted part does not depend on the diagnostics. -/
theorem Result.Ok.drop_diagnostics {r : Result} (h : r.Ok) : { r with diagnostics := [] }.Ok := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, by simp⟩

theorem Response.exit_eq_zero {r : Response} : r.exit = 0 ↔ ∃ x, r = .result x := by
  cases r with
  | result x => simp [exit]
  | error e => simp only [exit]; split <;> simp

end Mitos.Query
