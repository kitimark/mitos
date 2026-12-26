module

public import Mitos.Impl.Respond.Sort
public import Mitos.Impl.Respond.Types
public import Mitos.Impl.Rules.Resolve

@[expose] public section

/-!
# The response to a query, from a snapshot

It works for any view. The rules say what answers a question, by the lookups of `Mitos.Impl.Rules`.
Everything here puts that into the one form that `Mitos.Query.Result` has.

A snapshot can hold hundreds of thousands of observations and as many open references. So what depends
on the scan alone is worked out once, and nothing goes through all observations for one finding.
-/

namespace Mitos.Impl.Respond

open Mitos.Query
open Mitos.Respond (View Takes cut declares envOf? excludedAt fileGap meaning question sorted unnamed
  wasRead)
open Mitos.Impl.Rules (Asked Held Index Known Lookup could index lookup unlinkedOf)
open Mitos.Rules (Scan Table ids)
open Mitos.Run (Placed)

/-! ## What the rules say -/

/-- The types that the steps of the questions look for, but where an identity says what to take. -/
def wanted (T : Table) (qs : List Rules.Question) : List (List String) :=
  (qs.flatMap fun q => (T.paths q).flatMap (·.tail) ++ (T.debts q).flatMap (·.ways.flatten)).filterMap
    fun st => if st.join.isNone then some st.types else none

/-- The scan's observations by what the rules look for. `Asking` keeps the gaps. -/
def known (S : Scan) (wanted : List (List String)) : Known :=
  let ix := index S.placed wanted
  { ix, gaps := []
    noAI := if S.placed.any (·.origin.isAI) then index (S.placed.filter (!·.origin.isAI)) wanted
      else ix }

/-- The gaps of the result by position, each as the rules see it, with the observations that it is
about. -/
def held (s : Snapshot) (S : Scan) (gaps : List Gap) : List (Nat × List Held) :=
  let byId := lookup (some ·.id) S.placed
  gaps.zipIdx.map fun g =>
    (g.2, (meaning s g.1).map fun m => (m, match m with | .form i => byId.get i | _ => []))

def asking (T : Table) (hs : List (Nat × List Held)) (q : Rules.Question) : Asking :=
  let paths := T.paths q
  { asked := { question := q, asks := T.asks q, rules := T.rules q, debts := T.debts q, paths, gaps := [] }
    gaps := hs.filter fun h => h.2.any fun g => paths.any fun steps => steps.tail.any (could · g) }

/-- One walk for each rule and each debt. A walk for each gap would be thousands. -/
def Asking.said (a : Asking) (k : Known) (p : Placed) : Said :=
  if a.asked.asks p then
    let rs := a.asked.rules.map fun r => (r, k.ix.walkAt r.steps p)
    let ds := a.asked.debts.map fun d => (d, k.ix.walkAt d.upto p)
    let walks := rs.map (·.2) ++ ds.map (·.2)
    { derivations := rs.flatMap fun x => (x.2.filterMap (·.chain?)).map (⟨x.1, ·⟩)
      stops       := rs.flatMap fun x => (x.2.filterMap (·.stuck?)).map fun y =>
        ⟨x.1.name, x.1.param, ids y.1, y.2⟩
      unlinked    := ds.flatMap fun x => unlinkedOf k x.1 (x.2.filterMap (·.chain?))
      gaps        := (a.gaps.filter fun h => h.2.any fun g => walks.any (·.any (·.stands g))).map (·.1) }
  else {}

/-! ## One finding -/

def environments (ps : List Placed) : List EnvName :=
  (sorted (ps.filterMap envOf?)).map fun e => ⟨e, ids (ps.filter fun p => envOf? p == some e)⟩

/-- The reasons that no other finding gives. -/
def reasons (ks : List EnvName) (t : Topic) (env : Option String) (x : Said) : List Reason :=
  if t.takesEnv && env.isNone then [.noEnvironment ks] else
  (if x.derivations.isEmpty && x.stops.isEmpty then [.noRule] else []) ++
  (if t.takesEnv && ks.all (some ·.name != env) then [.unknownEnvironment ks] else []) ++
  x.stops.map (fun x => .stopped x.rule x.param x.support (sorted x.wants)) ++
  x.unlinked.map fun x => .unlinked x.support (sorted x.wants)

def witness (d : Rules.Derivation) : Witness := ⟨d.key, d.origins.eraseDups, .inferred⟩

/-- All of a finding but what the other questions decide: the reasons `restsOn` and the statuses. -/
def draft (ks : List EnvName) (env : Option String) (i : Nat) (t : Topic) (x : Said) : Finding :=
  let answers := (group (sortBy (Key.order ·.key ·.key) x.derivations)).map fun g =>
    ⟨g.1, g.2.map witness⟩
  { topic := t, subject := i, env := if t.takesEnv then env else none
    outcome := t.outcome answers.length, answers
    reasons := reasons ks t env x, gaps := x.gaps }

/-- The finding beside the drafts `fs`. -/
def finish (fs : List Finding) (f : Finding) : Finding :=
  let bs := f.blockers fs
  let clear := f.outcome == .one && f.gaps.isEmpty && !f.hasOpen && bs.isEmpty
  { f with
    answers := f.answers.map fun a => { a with witnesses := a.witnesses.map fun w =>
      { w with status := if clear && w.assumes.all (!·.isAI) then .confirmed else .inferred } }
    reasons := sortBy Reason.order (f.reasons ++ bs) }

/-! ## Dependencies -/

/-- `lists` and `counts` are given the providers that the rules find for the reference. -/
def depends (T : Table) (S : Scan) (hs : List (Nat × List Held)) (scopes : List Scope)
    (about : Placed → Bool) (lists counts : Placed → List Nat → Bool) : Dependencies :=
  let k := known S (wanted T [.dependency])
  let a := asking T hs .dependency
  let refs := S.placed.filter fun p => T.asks .dependency p && scopes.contains p.scope
  let providers (p : Placed) : List Nat := (a.asked.derivations k p).flatMap (·.value.refs)
  { providers := ids (S.placed.filter fun p => declares T p && about p)
    findings  := (refs.filter fun p => lists p (providers p)).map fun p =>
      finish [] (draft [] none p.id .dependency (a.said k p))
    unlisted  := refs.countP fun p => counts p (providers p) }

/-- One of the providers is a declaration that the query is about. -/
def leads (T : Table) (byId : Lookup Nat) (about : Placed → Bool) (is : List Nat) : Bool :=
  is.any fun i => (byId.get i).head?.any fun q => declares T q && about q

/-- The edge of one support. -/
def edge (byId : Lookup Nat) (x : Finding × Rules.Value × Witness) : Option RepoEdge := do
  let p ← (byId.get x.1.subject).head?
  let q ← (byId.get (← x.2.1.refs.head?)).head?
  let ident ← p.ident
  pure { requiringRepo := p.repo, providingRepo := q.repo, ident, scope := p.scope
         through := x.2.2.key.support.tail.dropLast.filterMap fun i =>
           (byId.get i).head?.map (·.repo)
         key := x.2.2.key }

/-! ## A trace -/

/-- `S` is cut to the scopes that count. The call can be in another one, and then the rules say nothing
of it. -/
def findings (T : Table) (S : Scan) (hs : List (Nat × List Held)) (ks : List EnvName)
    (env : Option String) (p : Placed) : List Finding :=
  let k := known S (wanted T (Topic.ofTrace.filterMap (question · env)))
  let within := S.placed.any (·.id == p.id)
  let fs := Topic.ofTrace.map fun t => draft ks env p.id t <|
    match question t env with
    | some q => if within then (asking T hs q).said k p else {}
    | none => {}
  fs.map (finish fs)

/-- The ways from the imports among `here`, the observations of one file, to a generated client. -/
def clients (steps : List Rules.Step) (S : Scan) (here : List Placed) : List (List Nat) :=
  let ix := index S.placed (steps.tail.map (·.types))
  sortBy compare (here.flatMap fun p => (ix.chainsAt steps p).map ids)

def trace (T : Table) (C : List Rules.Step) (s : Snapshot) (S : Scan) (gaps : List Gap) (scopes : List Scope)
    (repo path : String) (byte : Nat) (env : Option String) : Trace :=
  let here := S.placed.filter fun p => p.repo == repo && p.path == path
  let hides := fileGaps here gaps repo path
  let excluded := sortBy Excluded.order (excludedAt s repo path)
  if wasRead s repo path then
    match here.filter fun p => T.asks .operation p && decide (Covers p byte) with
    | [] => .noSite hides excluded (clients C S here)
    | [p] =>
      let S' := cut scopes S
      .site p.id (findings T S' (held s S' gaps) (environments S.placed) env p)
    | ps => .choose (ids ps)
  else .noFile hides excluded

/-! ## The response -/

/-- `gapsOf`, for observations that are already worked out. -/
def gapsBy (s : Snapshot) (ps : List Placed) : List Gap :=
  s.files.filterMap fileGap ++ (ps.filter (·.gap)).map (.form ·.id) ++
    if unnamed s = 0 then [] else [.unnamed (unnamed s)]

def body (T : Table) (C : List Rules.Step) (s : Snapshot) (S : Scan) (gaps : List Gap) (req : Request) : Body :=
  let byId := lookup (some ·.id) S.placed
  match req.query with
  | .trace repo path byte env => .trace (trace T C s S gaps req.scopes repo path byte env)
  | .providers => .dependencies <| depends T S (held s S gaps) req.scopes (fun _ => true)
      (fun _ => leads T byId fun _ => true) fun _ is => is.isEmpty
  | .consumers kind key =>
    let named (p : Placed) : Bool := decide (Names kind key p)
    .dependencies <| depends T S (held s S gaps) req.scopes named
      (fun p is => leads T byId named is || (is.isEmpty && named p)) fun _ _ => false
  | .explain consumer provider =>
    .dependencies <| depends T S (held s S gaps) req.scopes (·.repo == provider)
      (fun p is => p.repo == consumer && leads T byId (·.repo == provider) is)
      fun p is => p.repo == consumer && is.isEmpty
  | .graph =>
    let d := depends T S (held s S gaps) req.scopes (fun _ => true) (fun _ _ => true) fun _ _ => false
    .graph d (d.supports.filterMap (edge byId))
  -- `respond` takes no query about imports.
  | .impact .. | .path .. => .imports ⟨[], []⟩

/-- The result with the body `b`: the coverage of the snapshot, and each observation that is named. `gaps`
are those of the snapshot, in order, and `S` is its scan. -/
def assemble (s : Snapshot) (S : Scan) (gaps : List Gap) (req : Request) (b : Body) : Result :=
  let r : Result :=
    { request := req, verification := .unverified, body := b
      coverage := {
        read     := s.files.countP fun f => f.outcome matches .read ..
        excluded := s.files.countP fun f => f.outcome matches .excluded _
        gaps }
      evidence := [], diagnostics := [] }
  let named := Std.TreeSet.ofList r.refs
  { r with evidence := S.placed.filter fun p => named.contains p.id }

def answer (T : Table) (C : List Rules.Step) (s : Snapshot) (req : Request) : Result :=
  let S := s.scan
  let gaps := sortBy Gap.order (gapsBy s S.placed)
  assemble s S gaps req (body T C s S gaps req)

/-- The types that the view needs and no extractor looks for. -/
def missing (v : View) (s : Snapshot) : List String :=
  v.needs.filter fun t => !s.extractors.any fun x => x.types.any (·.name == t)

def respond : Mitos.Respond.Responder := fun v s req =>
  if ¬ Takes req then .error ⟨.invalidRequest, "The request is not well formed."⟩
  else match missing v s with
    | [] => .result (answer (v.table s) (v.clients s) s req)
    | ts => .error ⟨.incompleteScan, s!"No extractor of the scan looks for {", ".intercalate ts}."⟩

end Mitos.Impl.Respond
