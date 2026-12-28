module

public import Mitos.Core.Query.Obligation
public import Mitos.Core.Respond.View
public import Mitos.Core.Snapshot.Obligation

@[expose] public section

/-!
# What an answer from a snapshot owes

`respond` takes a view, a snapshot and a request, and gives the typed response. `Query.Result.Ok`
says that a result agrees with itself. The statements here say that it agrees with the snapshot: it
holds each answer, support, gap and reason that `Mitos.Rules` derives, and no other. They leave no
choice (`Mitos.Core.Respond.Unique`).

A statement speaks of lists by their members, since `Result.Ok` fixes the order of each.
-/

namespace Mitos.Respond

open Run (Placed)
open Query (Topic Gap FileGap Reason EnvName Finding Dependencies Body Request Result Response Names
  Covers look)
open Rules (Table Scan ids derivations stopsAt unlinkedAt gapsAt)

/-! ## The gaps of a snapshot -/

/-- Not `insertionSort`, which the kernel cannot unfold from another module, so `decide` would stop in
the examples. -/
def insert (name : String) : List String → List String
  | [] => [name]
  | n :: ns => match compare name n with
    | .lt => name :: n :: ns
    | .eq => n :: ns
    | .gt => n :: insert name ns

/-- The names in the order that `Query.Increasing compare` asks for, each once. -/
def sorted (names : List String) : List String := names.foldr insert []

theorem mem_insert {name a : String} {ns : List String} :
    a ∈ insert name ns ↔ a = name ∨ a ∈ ns := by
  induction ns with
  | nil => simp [insert]
  | cons n ns ih =>
    unfold insert
    split
    · simp
    · next h => simp [Std.LawfulEqOrd.eq_of_compare h]
    · simp only [List.mem_cons, ih]; exact or_left_comm

theorem mem_sorted {a : String} {ns : List String} : a ∈ sorted ns ↔ a ∈ ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => rw [show sorted (n :: ns) = insert n (sorted ns) from rfl, mem_insert, ih,
      List.mem_cons]

theorem sorted_increasing (ns : List String) : Query.Increasing compare (sorted ns) := by
  have step {n : String} {l : List String} (h : Query.Increasing compare l) :
      Query.Increasing compare (insert n l) := by
    induction l with
    | nil => simp [insert, Query.Increasing]
    | cons m l ih =>
      obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
      unfold insert
      split
      · next hc =>
        refine List.pairwise_cons.2 ⟨fun a ha => ?_, h⟩
        rcases List.mem_cons.1 ha with rfl | ha
        · exact hc
        · exact Std.TransCmp.lt_trans hc (h1 a ha)
      · exact h
      · next hc =>
        refine List.pairwise_cons.2 ⟨fun a ha => ?_, ih h2⟩
        rcases mem_insert.1 ha with rfl | ha
        · exact Std.OrientedCmp.lt_of_gt hc
        · exact h1 a ha
  induction ns with
  | nil => exact List.Pairwise.nil
  | cons n ns ih => exact step ih

/-- A trace counts what is in scope, so its scan is cut before the rules run. A test double then
supports nothing and opens no item. -/
def cut (scopes : List Scope) (S : Scan) : Scan :=
  { S with placed := S.placed.filter fun p => scopes.contains p.scope }

def skipGap : Snapshot.Skip → FileGap
  | .unaskable => .unaskable
  | .link => .link
  | .submodule => .submodule
  | .notUtf8 => .notUtf8
  | .tooLarge => .tooLarge

/-- Why a file was not read, unless the policy left it out. -/
def fileGap (f : Snapshot.File) : Option Gap :=
  match f.outcome with
  | .skipped w _ => some (.file f.repo f.path f.extractor f.role? (skipGap w))
  | .failed .. => some (.file f.repo f.path f.extractor f.role? .failed)
  | .refused .. => some (.file f.repo f.path f.extractor f.role? .refused)
  | .read .. | .excluded _ => none

def unnamed (s : Snapshot) : Nat := (s.repos.map (·.unnamed)).sum

/-- Every gap of the snapshot, in no order. -/
def gapsOf (s : Snapshot) : List Gap :=
  s.files.filterMap fileGap ++ (s.placed.filter (·.gap)).map (.form ·.id) ++
    if unnamed s = 0 then [] else [.unnamed (unnamed s)]

/-- The gaps of the rules that a gap of the result stands for. -/
def meaning (s : Snapshot) : Gap → List Rules.Gap
  | .file r p x o _ => [.file ⟨r, some p, (x.bind s.types?).map (·.map (·.name)), o⟩]
  | .form i => [.form i]
  | .question t e w => (question t e).toList.map fun q => .question ⟨q, w⟩
  | .unnamed _ => s.repos.map fun r => .file ⟨r.name, none, none, none⟩

/-! ## One finding -/

/-- Each environment that an observation names, whatever its scope, with those that name it. -/
def known (s : Snapshot) : List EnvName :=
  (sorted (s.placed.filterMap envOf?)).map fun e =>
    ⟨e, ids (s.placed.filter fun p => envOf? p == some e)⟩

/-- What the rules say of `t` at the occurrence `i`, by a definition that takes a question. -/
def at_ {α : Type} (S : Scan) (t : Topic) (env : Option String) (i : Nat)
    (f : Rules.Question → Placed → List α) : List α :=
  (question t env).toList.flatMap fun q => (look S.placed i).toList.flatMap (f q)

/-- The reasons of a finding, but for `restsOn`, which `Result.Ok` fixes. -/
def reasonsAt (T : Table) (ks : List EnvName) (S : Scan) (t : Topic) (env : Option String)
    (i : Nat) : List Reason :=
  if t.takesEnv && env.isNone then [.noEnvironment ks] else
  (if (at_ S t env i (derivations T S.placed)).isEmpty && (at_ S t env i (stopsAt T S.placed)).isEmpty
    then [.noRule] else []) ++
  (if t.takesEnv && ks.all (some ·.name != env) then [.unknownEnvironment ks] else []) ++
  (at_ S t env i (stopsAt T S.placed)).map
    (fun x => .stopped x.rule x.param x.support (sorted x.wants)) ++
  (at_ S t env i (unlinkedAt T S.placed)).map fun x => .unlinked x.support (sorted x.wants)

/-- `f` holds what the rules say of its topic at its subject, and nothing else. -/
def FindingExact (v : View) (s : Snapshot) (gaps : List Gap) (S : Scan) (env : Option String)
    (f : Finding) : Prop :=
  let T := v.table s
  (∀ x, x ∈ (f.answers.flatMap fun a => a.witnesses.map fun w => (a.value, w.key)) ↔
    x ∈ (at_ S f.topic env f.subject (derivations T S.placed)).map fun d => (d.value, d.key)) ∧
  (∀ r, r ∈ f.reasons.filter (!·.isRestsOn) ↔
    r ∈ reasonsAt T (known s) S f.topic env f.subject) ∧
  ∀ n, n ∈ f.gaps ↔ n ∈ (gaps.zipIdx.filter fun g => (meaning s g.1).any
    (at_ S f.topic env f.subject (gapsAt T S)).contains).map (·.2)

instance (v : View) (s : Snapshot) (gaps : List Gap) (S : Scan) (env : Option String) (f : Finding) :
    Decidable (FindingExact v s gaps S env f) := by unfold FindingExact; infer_instance

/-! ## Each query -/

/-- What a chain of a dependency rule can end with. So no list of types says a second time what
declares. -/
def declares (T : Table) (p : Placed) : Bool :=
  !p.gap && (T.rules .dependency).any fun r => r.steps.getLast?.any (·.types.contains p.obs.type)

/-- The providers that the rules give a reference. -/
def providersOf (T : Table) (s : Snapshot) (p : Placed) : List Nat :=
  (derivations T s.placed .dependency p).flatMap (·.value.refs)

/-- A dependency query lists the declarations that it is `about`, and one finding for each reference
that it `lists`. It counts those that it `counts` and that have no provider. The rules see every scope,
and the scopes of the request count for the reference alone. -/
def DependsExact (v : View) (s : Snapshot) (req : Request) (gaps : List Gap)
    (about lists counts : Placed → Bool) (d : Dependencies) : Prop :=
  let T := v.table s
  let refs := s.placed.filter fun p => T.asks .dependency p && req.scopes.contains p.scope
  d.providers = ids (s.placed.filter fun p => declares T p && about p) ∧
    d.findings.map (·.subject) = ids (refs.filter lists) ∧
    (∀ f ∈ d.findings, FindingExact v s gaps s.scan none f) ∧
    d.unlisted = refs.countP fun p => counts p && (providersOf T s p).isEmpty

instance (v : View) (s : Snapshot) (req : Request) (gaps : List Gap) (a l c : Placed → Bool)
    (d : Dependencies) : Decidable (DependsExact v s req gaps a l c d) := by
  unfold DependsExact; infer_instance

/-- One of the providers of `p` is a declaration that `about` holds of. -/
def leads (T : Table) (s : Snapshot) (about : Placed → Bool) (p : Placed) : Bool :=
  (providersOf T s p).any fun i => (look s.placed i).any fun q => declares T q && about q

/-- An extractor read the file. -/
def wasRead (s : Snapshot) (repo path : String) : Bool :=
  s.files.any fun f => f.repo == repo && f.path == path && f.outcome matches .read ..

/-- The extractors that the file policy kept from the file. -/
def excludedAt (s : Snapshot) (repo path : String) : List Query.Excluded :=
  s.files.filterMap fun f =>
    if f.repo == repo && f.path == path then
      match f.extractor, f.outcome with
      | some x, .excluded why => some ⟨x, why⟩
      | _, _ => none
    else none

/-- The calls at a position, whatever their scope. -/
def sitesAt (T : Table) (s : Snapshot) (repo path : String) (byte : Nat) : List Nat :=
  ids (s.placed.filter fun p =>
    T.asks .operation p && p.repo == repo && p.path == path && decide (Covers p byte))

/-- The clients that a file uses: each chain from an import of the file, whatever its scope. -/
def clientsAt (v : View) (s : Snapshot) (repo path : String) : List (List Nat) :=
  (s.placed.filter fun p => p.repo == repo && p.path == path).flatMap fun p =>
    (Rules.chainsAt s.placed (v.clients s) p).map ids

def BodyExact (v : View) (s : Snapshot) (req : Request) (gaps : List Gap) (b : Body) : Prop :=
  let T := v.table s
  let every : Placed → Bool := fun _ => true
  let none' : Placed → Bool := fun _ => false
  match req.query, b with
  | .providers, .dependencies d => DependsExact v s req gaps every (leads T s every) every d
  | .consumers kind key, .dependencies d =>
    let named (p : Placed) : Bool := decide (Names kind key p)
    DependsExact v s req gaps named
      (fun p => leads T s named p || ((providersOf T s p).isEmpty && named p)) none' d
  | .explain consumer provider, .dependencies d =>
    DependsExact v s req gaps (·.repo == provider)
      (fun p => p.repo == consumer && leads T s (·.repo == provider) p) (·.repo == consumer) d
  | .graph, .graph d _ => DependsExact v s req gaps every every none' d
  | .trace repo path byte env, .trace t =>
    match t with
    | .noFile _ xs => wasRead s repo path = false ∧ ∀ x, x ∈ xs ↔ x ∈ excludedAt s repo path
    | .noSite _ xs cs => wasRead s repo path = true ∧ sitesAt T s repo path byte = [] ∧
        (∀ x, x ∈ xs ↔ x ∈ excludedAt s repo path) ∧ ∀ c, c ∈ cs ↔ c ∈ clientsAt v s repo path
    | .choose is => sitesAt T s repo path byte = is
    | .site i fs => sitesAt T s repo path byte = [i] ∧
        ∀ f ∈ fs, FindingExact v s gaps (cut req.scopes s.scan) env f
  | _, _ => False

instance BodyExact.decidable (v : View) (s : Snapshot) (gaps : List Gap) :
    (req : Request) → (b : Body) → Decidable (BodyExact v s req gaps b)
  | ⟨_, .providers, _⟩, .dependencies _ | ⟨_, .consumers .., _⟩, .dependencies _
  | ⟨_, .explain .., _⟩, .dependencies _ | ⟨_, .graph, _⟩, .graph ..
  | ⟨_, .trace .., _⟩, .trace (.noFile ..) | ⟨_, .trace .., _⟩, .trace (.noSite ..)
  | ⟨_, .trace .., _⟩, .trace (.choose _) | ⟨_, .trace .., _⟩, .trace (.site ..) => by
    unfold BodyExact; infer_instance
  | ⟨_, .providers, _⟩, .trace _ | ⟨_, .providers, _⟩, .graph ..
  | ⟨_, .consumers .., _⟩, .trace _ | ⟨_, .consumers .., _⟩, .graph ..
  | ⟨_, .explain .., _⟩, .trace _ | ⟨_, .explain .., _⟩, .graph ..
  | ⟨_, .graph, _⟩, .trace _ | ⟨_, .graph, _⟩, .dependencies _
  | ⟨_, .trace .., _⟩, .dependencies _ | ⟨_, .trace .., _⟩, .graph ..
  | ⟨_, .impact .., _⟩, _ | ⟨_, .path .., _⟩, _ | ⟨_, .providers, _⟩, .imports _
  | ⟨_, .consumers .., _⟩, .imports _ | ⟨_, .explain .., _⟩, .imports _ | ⟨_, .graph, _⟩, .imports _
  | ⟨_, .trace .., _⟩, .imports _ => .isFalse id

/-! ## Statements -/

abbrev Responder := View → Snapshot → Request → Response

/-- The environment that the request asks about. -/
def envOf (req : Request) : Option String :=
  match req.query with
  | .trace _ _ _ env => env
  | _ => none

def CoverageExact (s : Snapshot) (r : Result) : Prop :=
  r.coverage.read = (s.files.countP fun f => f.outcome matches .read ..) ∧
    r.coverage.excluded = (s.files.countP fun f => f.outcome matches .excluded _) ∧
    ∀ g, g ∈ r.coverage.gaps ↔ g ∈ gapsOf s

def AnswersExact (v : View) (s : Snapshot) (req : Request) (r : Result) : Prop :=
  BodyExact v s req r.coverage.gaps r.body ∧ ∀ p ∈ r.evidence, p ∈ s.placed

instance (s : Snapshot) (r : Result) : Decidable (CoverageExact s r) := by unfold CoverageExact; infer_instance

instance (v : View) (s : Snapshot) (req : Request) (r : Result) :
    Decidable (AnswersExact v s req r) := by unfold AnswersExact; infer_instance

/-- `P` holds of every result, for a well-formed snapshot and a view that meets what it owes. -/
def Each (R : Responder) (P : View → Snapshot → Request → Result → Prop) : Prop :=
  ∀ v s req, s.Ok → v.Ok s → ∀ r, R v s req = .result r → P v s req r

/-- A well-formed request about the rules of a view. The rules of imports are those of `Mitos.Modules`, so a
query about them is none of these, and `MitosRun.Answer` answers it. -/
def Takes (req : Request) : Prop := req.Ok ∧ req.query.aboutImports = false

instance (req : Request) : Decidable (Takes req) := by unfold Takes; infer_instance

/-- A request that `respond` does not take gets one error, a scan that did not look for everything the rules
read another, and nothing else gets any. The other errors are of the reader of the file. -/
def RespondRefuses (R : Responder) : Prop :=
  ∀ v s req, s.Ok → v.Ok s →
    (¬ Takes req ↔ ∃ m, R v s req = .error ⟨.invalidRequest, m⟩) ∧
      (Takes req ∧ ¬ Covered v s ↔ ∃ m, R v s req = .error ⟨.incompleteScan, m⟩) ∧
      (Takes req ∧ Covered v s ↔ ∃ r, R v s req = .result r)

/-- The result is well formed, repeats the request and holds no diagnostic. One is added to a finished
result (`attach`), so it cannot change an answer. -/
def RespondOk (R : Responder) : Prop :=
  Each R fun _ _ req r => r.Ok ∧ r.request = req ∧ r.diagnostics = []

def RespondCoverage (R : Responder) : Prop := Each R fun _ s _ r => CoverageExact s r

def RespondAnswers (R : Responder) : Prop := Each R AnswersExact

/-- Every number of the response fits when those of the snapshot do. Two are not in the snapshot: the
sum of its unreadable paths and the number of its gaps. -/
def RespondFits (R : Responder) : Prop :=
  Each R fun _ s _ r => s.Fits → unnamed s ≤ Query.maxNumber →
    (gapsOf s).length ≤ Query.maxNumber → (Response.result r).Fits

structure Programs where
  respond : Responder

/-- What an answer owes, one constructor for each obligation. -/
inductive Obligation where
  | respond_refuses
  | respond_ok
  | respond_coverage
  | respond_answers
  | respond_fits

def Obligation.Holds (p : Programs) : Obligation → Prop
  | .respond_refuses  => RespondRefuses p.respond
  | .respond_ok       => RespondOk p.respond
  | .respond_coverage => RespondCoverage p.respond
  | .respond_answers  => RespondAnswers p.respond
  | .respond_fits     => RespondFits p.respond

def Correct (p : Programs) : Prop := ∀ o : Obligation, o.Holds p

/-- Well-formed diagnostics leave a well-formed result well formed. -/
theorem attach {r : Result} (h : r.Ok) {ds : List Query.Diagnostic} (hd : ∀ d ∈ ds, d.Ok) :
    { r with diagnostics := ds }.Ok := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hd⟩

end Mitos.Respond
