module

public import MitosRun.Providers

@[expose] public section

/-!
Report queries preserve the saved order of evidence. They never try to resolve another
edge, infer a provider from an unresolved key or open a path named inside the report.
-/

namespace MitosRun.Query

open Mitos

inductive Request where
  | consumers (key : String)
  | explain (consumer provider : String)

/-- A key is literal. A named pair is directed. For a bound edge the lookup key
is the identity actually provided, which can differ from the requirement. -/
def acceptsEdge (q : Request) (e : Run.Evidence) : Bool :=
  match q with
  | .consumers key => e.chain.provision.fact.ident.key == key
  | .explain consumer provider =>
    e.chain.requirement.repo == consumer && e.chain.provision.repo == provider

def edges (q : Request) (g : GraphJson) : List Run.Evidence :=
  g.viewEdges.filter (acceptsEdge q)

theorem mem_edges {q : Request} {g : GraphJson} {e : Run.Evidence} :
    e ∈ edges q g ↔ e ∈ g.edges ∧ g.selected e.chain.requirement = true ∧
      g.selected e.chain.provision = true ∧
      match q with
      | .consumers key => e.chain.provision.fact.ident.key = key
      | .explain c p => e.chain.requirement.repo = c ∧ e.chain.provision.repo = p := by
  cases q <;> simp [edges, acceptsEdge, GraphJson.mem_viewEdges, and_assoc]

def consumers (es : List Run.Evidence) : List String :=
  (es.map (·.chain.requirement.repo)).dedup.mergeSort

theorem mem_consumers {c : String} {es : List Run.Evidence} :
    c ∈ consumers es ↔ ∃ e ∈ es, e.chain.requirement.repo = c := by
  simp [consumers]

/-- Read the provisions themselves. A provider can have zero incoming edges. -/
def provisions (q : Request) (g : GraphJson) : List Located :=
  g.facts.filter fun f => f.fact.kind == .provides && g.selected f &&
    match q with
    | .consumers key => f.fact.ident.key == key
    | .explain _ p => f.repo == p

theorem mem_provisions {q : Request} {g : GraphJson} {f : Located} :
    f ∈ provisions q g ↔ f ∈ g.facts ∧ f.fact.kind = .provides ∧ g.selected f = true ∧
      match q with
      | .consumers key => f.fact.ident.key = key
      | .explain _ p => f.repo = p := by
  cases q <;> simp [provisions, and_assoc]

/-- Repeated declarations by one repository, or two different identity kinds
sharing the same text, do not make the provider repository ambiguous. -/
def ambiguous (ps : List Located) : Bool :=
  ps.any fun a => ps.any fun b => a.fact.ident == b.fact.ident && a.repo != b.repo

theorem ambiguous_iff {ps : List Located} :
    ambiguous ps = true ↔ ∃ a ∈ ps, ∃ b ∈ ps, a.fact.ident = b.fact.ident ∧ a.repo ≠ b.repo := by
  simp [ambiguous]

/-- A missing reference has no provider. For a pair we can report the consumer's
unresolved references as context only. -/
def unresolved (q : Request) (g : GraphJson) : List Located :=
  g.viewUnresolved.filter fun f =>
    match q with
    | .consumers key => f.fact.ident.key == key
    | .explain c _ => f.repo == c

theorem mem_unresolved {q : Request} {g : GraphJson} {f : Located} :
    f ∈ unresolved q g ↔ f ∈ g.facts ∧ f.id ∈ g.unresolved ∧ g.selected f = true ∧
      match q with
      | .consumers key => f.fact.ident.key = key
      | .explain c _ => f.repo = c := by
  cases q <;> simp [unresolved, GraphJson.mem_viewUnresolved, and_assoc]

/-- Display glue. GoMod and GoImport use the same identity kind. The origin
specifies which observation was made. -/
def observation : Assumption → String
  | .extractor "GoMod" => "Go module declaration"
  | .extractor "GoImport" => "Go source import"
  | .extractor "GhaUses" => "workflow reference"
  | .extractor "GoEnv" => "environment read"
  | a => (Lean.toJson a).compress

def describe (f : Located) : String :=
  s!"{observation f.origin} [{f.fact.ident.kind}] {f.fact.ident.key} at {factLocation f}"

def evidence (e : Run.Evidence) : List String :=
  let r := e.chain.requirement
  let p := e.chain.provision
  let how := if e.chain.via.isEmpty then "direct" else "bound"
  [s!"{r.repo} -> {p.repo} | {how}, status {(Lean.toJson e.edge.status).compress}, scope {(Lean.toJson e.edge.scope).compress}",
   s!"  requires {describe r}"] ++
  e.chain.via.map (fun f => s!"  via {describe f}") ++
  [s!"  provides {describe p}", s!"  assumptions {(Lean.toJson e.edge.assumes).compress}"]

/-- Terminal formatting. An explicit scope and coverage warning qualify even
an empty answer. Limit unrelated context for a pair on large reports. -/
def lines (q : Request) (g : GraphJson) : List String := Id.run do
  let es := edges q g
  let ps := provisions q g
  let cs := consumers es
  let missing := unresolved q g
  let (header, incomplete) := g.viewHeader
    "Saved evidence only. Declarations do not establish source use. Deployment and deployed versions are unknown."
  let title := match q with
    | .consumers key => s!"Consumers of {key}"
    | .explain c p => s!"Explain {c} -> {p}"
  let mut out := title :: header
  if ps.isEmpty then
    out := out ++ ["No provider recorded in this view."]
  if ambiguous ps then
    out := out ++ ["Ambiguous provider. Multiple repositories provide the same identity. Showing all matches."]
  if es.isEmpty then
    out := out ++ ps.map (fun f => s!"Provider {describe f}")
    out := out ++ [if incomplete || !missing.isEmpty then "No matching edge recorded in this view."
                   else "No matches in this view."]
  else
    out := out ++ [s!"Consumers ({cs.length}): {String.intercalate ", " cs}"] ++ es.flatMap evidence
  unless missing.isEmpty do
    let (label, sample) := match q with
      | .consumers _ => ("for this key", missing)
      | .explain c _ => (s!"in {c}, unassigned to any provider", missing.take 5)
    out := out ++ [s!"Unresolved {label} ({sample.length} of {missing.length})"] ++
      sample.map (fun f => s!"  requires {describe f}")
  return out

end MitosRun.Query
