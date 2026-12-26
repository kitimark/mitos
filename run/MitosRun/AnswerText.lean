module

public import Mathlib.Data.List.Dedup
public import MitosRun.Answer
public import MitosRun.ImpactText
public import MitosRun.TraceText
public import Std.Data.HashMap

@[expose] public section

/-!
The words of a result, for a person. They read the result and nothing else, so they decide no answer and no
status. A short text could hide a support, so `support_shown` and `trace_shown` say that each one of a dependency
answer or a trace has its lines. The text about Lean imports counts them, and `--all` shows them.
-/

namespace MitosRun.Answer

open Mitos Mitos.Query

/-- The evidence of the result by its ids. -/
abbrev ById := Std.HashMap Nat Run.Placed

def repoOf (e : ById) (i : Nat) : String := (e[i]?.map (·.repo)).getD "?"

/-- What an observation is, by the extractor that made it. -/
def origin : Assumption → String
  | .extractor "GoMod" => "Go module declaration"
  | .extractor "GoImport" => "Go source import"
  | .extractor "GhaUses" => "workflow reference"
  | .extractor "GoEnv" => "environment read"
  | .extractor n => n
  | .humanDeclaredOutsideSource i => s!"declared by a person ({i})"
  | .ai i => s!"reported by an AI ({i})"

def describe (e : ById) (i : Nat) : String :=
  match e[i]? with
  | none => s!"observation {i}"
  | some p => s!"{origin p.origin} [{(p.ident.map (·.kind)).getD ""}] {keyOf p} at {siteOf p}"

def scopeText : Scope → String
  | .runtime => "runtime"
  | .dev => "dev"
  | .test => "test"
  | .build => "build"

def statusText : Status → String
  | .confirmed => "confirmed"
  | .inferred => "inferred"

def assumeText : Assumption → String
  | .extractor n => n
  | a => origin a

/-- The repository of a value. -/
def target (e : ById) (v : Rules.Value) : String := (v.refs.head?.map (repoOf e)).getD "?"

/-- One support of one answer: the reference, what lies between, the declaration and the assumptions. -/
def supportLines (e : ById) (f : Finding) (v : Rules.Value) (w : Witness) : List String :=
  let via := w.key.support.tail.dropLast
  s!"{repoOf e f.subject} -> {target e v} | {if via.isEmpty then "direct" else "bound"}, \
      {statusText w.status}, scope {((e[f.subject]?).map (scopeText ·.scope)).getD "?"}, rule {w.key.rule}" ::
    w.key.support.head?.toList.map (fun i => s!"  requires {describe e i}") ++
    via.map (fun i => s!"  via {describe e i}") ++
    w.key.support.tail.getLast?.toList.map (fun i => s!"  provides {describe e i}") ++
    [s!"  assumptions {", ".intercalate (w.assumes.map assumeText)}"]

def reasonText (e : ById) (subject : Nat) : Reason → String
  | .noRule => "no rule takes it"
  | .noEnvironment ks => s!"no environment was given. The snapshot names {names ks}"
  | .unknownEnvironment ks => s!"unknown environment. The snapshot names {names ks}"
  | .stopped r _ s ts => s!"{r} found no {", ".intercalate ts}{after s}"
  | .unlinked s ts => s!"nothing of {", ".intercalate ts} links it{after s}"
  | .restsOn t o => s!"{t.code} is {o.code}"
where
  names (ks : List EnvName) : String := if ks.isEmpty then "none" else ", ".intercalate (ks.map (·.name))
  after (s : List Nat) : String := match s.getLast? with
    | some i => if i == subject then "" else s!" after {describe e i}"
    | none => ""

/-- What a finding says beside its supports. -/
def noteLines (e : ById) (f : Finding) : List String :=
  let why := f.reasons.map (reasonText e f.subject) ++
    if f.gaps.isEmpty then [] else [s!"{f.gaps.length} of the gaps can hide an answer"]
  let more := if why.isEmpty then "" else " | " ++ "; ".intercalate why
  match f.outcome with
  | .unresolved => [s!"Unresolved {describe e f.subject}{more}"]
  | .one => if why.isEmpty then [] else [s!"Open {describe e f.subject}{more}"]
  | .alternatives | .conflict => [s!"Conflict: {f.answers.length} declarations fit {describe e f.subject}{more}"]

/-- The supports of a finding whose value `keep` takes. -/
def answerLines (e : ById) (keep : Rules.Value → Bool) (f : Finding) : List String :=
  f.answers.flatMap fun a => if keep a.value then a.witnesses.flatMap (supportLines e f a.value) else []

def findingLines (e : ById) (f : Finding) : List String := noteLines e f ++ answerLines e (fun _ => true) f

/-- The consumers in the findings that have an answer which `keep` takes, sorted, each once. -/
def consumersOf (e : ById) (keep : Rules.Value → Bool) (fs : List Finding) : List String :=
  ((fs.filter (·.answers.any (keep ·.value))).map (repoOf e ·.subject)).dedup.mergeSort

def listed (cs : List String) : String := s!"({cs.length}): {", ".intercalate cs}"

/-- The repositories that declare or answer something. -/
def providersOf (e : ById) (d : Dependencies) : List String :=
  (d.providers.map (repoOf e) ++ d.findings.flatMap (·.answers.map (target e ·.value))).dedup.mergeSort

def declaredLines (e : ById) (is : List Nat) : List String := is.map fun i => s!"  declares {describe e i}"

/-- One provider: who depends on it, what it declares, and each support. -/
def providerLines (e : ById) (d : Dependencies) (r : String) : List String :=
  let keep := fun v => target e v == r
  s!"Provider {r} | consumers {listed (consumersOf e keep d.findings)}" ::
    declaredLines e (d.providers.filter (repoOf e · == r)) ++ d.findings.flatMap (answerLines e keep)

/-- Everything of a dependency answer but its heading. -/
def bodyLines (e : ById) (q : Query) (d : Dependencies) : List String :=
  match q with
  | .providers => (providersOf e d).flatMap (providerLines e d) ++ d.findings.flatMap (noteLines e)
  | _ =>
    let cs := consumersOf e (fun _ => true) d.findings
    (if d.providers.isEmpty then ["No declaration in this snapshot."]
      else "Declarations:" :: declaredLines e d.providers) ++
    [if cs.isEmpty then "No consumer in this snapshot." else s!"Consumers {listed cs}"] ++
    d.findings.flatMap (findingLines e)

def unlistedLines (q : Query) (n : Nat) : List String :=
  if n == 0 then [] else
  let whose := match q with | .explain c _ => s!" of {c}" | _ => ""
  [s!"References{whose} without a provider, not listed: {n}. mitos graph lists them."]

def title : Query → String
  | .trace r p b env => s!"Trace of {r}/{p} byte {b}{(env.map (s!" in the environment {·}")).getD ""}"
  | .providers => "Providers"
  | .consumers none k => s!"Consumers of {k}"
  | .consumers (some kind) k => s!"Consumers of {k} [{kind}]"
  | .explain c p => s!"Explain {c} -> {p}"
  | .graph => "Graph"
  | .impact .. => "Impact"
  | .path .. => "Path"

/-- What qualifies even an empty answer. -/
def headLines (r : Result) : List String :=
  let c := r.coverage
  let files := c.gaps.countP (· matches .file ..)
  let forms := c.gaps.countP (· matches .form _)
  let unnamed := (c.gaps.map fun | .unnamed n => n | _ => 0).sum
  [title r.request.query,
    s!"Snapshot {r.request.snapshot}, not verified. Scopes {", ".intercalate (r.request.scopes.map scopeText)}",
    s!"Coverage | files read {c.read}, excluded by policy {c.excluded}, not read {files}, each counted once for \
      each extractor; unsupported forms {forms}, non-UTF8 paths {unnamed}",
    match r.body with
    | .trace _ => "Limits | A trace follows source code and deployment files. It does not show that a call was made or \
        that a service runs."
    | _ => "Limits | A declaration or an import does not show what was built or deployed. A replace line in go.mod is \
        not applied, so a match can name the wrong provider."] ++
  if c.gaps.isEmpty then [] else ["Incomplete coverage. --json lists each gap."]

/-- The whole text. `all` shows what the short text of a trace or an answer about imports counts. -/
def lines (r : Result) (all : Bool := false) : List String :=
  let e : ById := .ofList (r.evidence.map fun p => (p.id, p))
  match r.body with
  | .trace t => headLines r ++ Trace.lines e all t
  | .dependencies d | .graph d _ =>
    headLines r ++ bodyLines e r.request.query d ++ unlistedLines r.request.query d.unlisted
  -- Each context says what it could not see, so these answers have no lines above them.
  | .imports x => Impact.lines e all r.request.query x

/-! ## No support is left out -/

/-- The dependency findings of a body. -/
def _root_.Mitos.Query.Body.dependencies? : Body → Option Dependencies
  | .trace _ | .imports _ => none
  | .dependencies d | .graph d _ => some d

open Trace (infix_flatMap)

theorem answerLines_infix {e : ById} {keep : Rules.Value → Bool} {f : Finding} {a : Answer} {w : Witness}
    (ha : a ∈ f.answers) (hk : keep a.value = true) (hw : w ∈ a.witnesses) :
    supportLines e f a.value w <:+: answerLines e keep f := by
  unfold answerLines
  refine .trans ?_ (infix_flatMap ha _)
  simpa [hk] using infix_flatMap hw (supportLines e f a.value)

/-- **Each support of each answer about dependencies has its lines in the text**, together and in order. So the text of a result
never drops a provider that competes with another, or a second reason for the same one. -/
theorem support_shown {r : Result} {all : Bool} {d : Dependencies} (hd : r.body.dependencies? = some d) {f : Finding}
    (hf : f ∈ d.findings) {a : Answer} (ha : a ∈ f.answers) {w : Witness} (hw : w ∈ a.witnesses) :
    supportLines (.ofList (r.evidence.map fun p => (p.id, p))) f a.value w <:+: lines r all := by
  suffices h : ∀ (e : ById) q, supportLines e f a.value w <:+: bodyLines e q d by
    unfold lines
    revert hd
    cases r.body <;> intro hd <;> cases hd <;>
      exact ((h _ _).trans (List.infix_append (headLines r) _ _))
  intro e q
  have any : supportLines e f a.value w <:+: d.findings.flatMap (findingLines e) :=
    ((answerLines_infix ha rfl hw).trans (List.suffix_append _ _).isInfix).trans
      (infix_flatMap hf (findingLines e))
  cases q
  case providers =>
    have hr : target e a.value ∈ providersOf e d := by
      simp only [providersOf, List.mem_mergeSort, List.mem_dedup, List.mem_append, List.mem_flatMap, List.mem_map]
      exact .inr ⟨f, hf, a, ha, rfl⟩
    refine .trans ?_ (List.prefix_append _ _).isInfix
    refine .trans ?_ (infix_flatMap hr (providerLines e d))
    refine .trans ?_ (List.suffix_append _ _).isInfix
    exact (answerLines_infix ha (by simp) hw).trans (infix_flatMap hf _)
  all_goals exact any.trans (List.suffix_append _ _).isInfix

/-- **Each answer of a trace has its lines in the text**, with each of its supports, and each observation of a support
has its own. So the text shows every target that competes with another. -/
theorem trace_shown {r : Result} {all : Bool} {i : Nat} {fs : List Finding} (hb : r.body = .trace (.site i fs))
    {f : Finding} (hf : f ∈ fs) {a : Answer} (ha : a ∈ f.answers) :
    let e : ById := .ofList (r.evidence.map fun p => (p.id, p))
    Trace.answerLines e a <:+: lines r all ∧
      ∀ w ∈ a.witnesses, ∀ n ∈ w.key.support, Trace.evidenceLine e n ∈ lines r all := by
  unfold lines
  rw [hb]
  exact ⟨(Trace.answer_shown hf ha).trans (List.suffix_append _ _).isInfix,
    fun w hw n hn => List.mem_append_right _ (Trace.evidence_shown hf ha hw hn)⟩

end MitosRun.Answer
