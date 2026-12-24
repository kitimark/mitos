module

public import MitosRun.Output
public import Std.Data.HashSet

public section

namespace MitosRun

open Mitos

def location (repo rev path : String) (sp : Span) : String :=
  s!"{repo}@{rev}:{path} bytes {sp.start}+{sp.len}"

def siteOf (p : Run.Placed) : String := location p.repo p.rev p.path p.site

/-- The text of an observation's key, and nothing for one without a key. -/
def keyOf (p : Run.Placed) : String := (p.ident.map (·.key)).getD ""

private def evidenceLines (e : Rules.Evidence) : List String :=
  [s!"  {e.edge.requiringRepo} -> {e.edge.providingRepo}  {e.edge.ident.key}"] ++
  e.chain.head?.toList.map (fun p => s!"    requires {siteOf p}") ++
  e.chain.tail.dropLast.map (fun p => s!"    via {siteOf p}") ++
  e.chain.tail.getLast?.toList.map (fun p => s!"    provides {siteOf p}") ++
  [s!"    assumptions {(Lean.toJson e.edge.assumes).compress}"]

/-- All report views use the same endpoint scope. -/
def GraphJson.selected (g : GraphJson) (f : Run.Placed) : Bool :=
  g.pinned.isEmpty || g.pinned.any fun p => p.repo == f.repo && p.path == f.path

theorem GraphJson.selected_iff (g : GraphJson) (f : Run.Placed) :
    g.selected f = true ↔ g.pinned = [] ∨ ∃ p ∈ g.pinned, p.repo = f.repo ∧ p.path = f.path := by
  simp [selected]

def GraphJson.viewEdges (g : GraphJson) : List Rules.Evidence :=
  g.evidence.filter (bothEnds g.selected)

theorem GraphJson.mem_viewEdges {g : GraphJson} {e : Rules.Evidence} :
    e ∈ g.viewEdges ↔ e ∈ g.evidence ∧ bothEnds g.selected e = true := by
  simp [viewEdges]

def GraphJson.viewUnresolved (g : GraphJson) : List Run.Placed :=
  let ids := Std.HashSet.ofList g.unresolved
  g.observations.filter fun f => ids.contains f.id && g.selected f

theorem GraphJson.mem_viewUnresolved {g : GraphJson} {f : Run.Placed} :
    f ∈ g.viewUnresolved ↔ f ∈ g.observations ∧ f.id ∈ g.unresolved ∧ g.selected f = true := by
  simp [viewUnresolved]

/-- Counts cover the full scan even in a view restricted to designated files. -/
def GraphJson.viewHeader (g : GraphJson) (caveat : String) : List String × Bool := Id.run do
  let scope := if g.pinned.isEmpty then "all files" else s!"{g.pinned.length} designated files"
  let failed := g.files.countP fun f => !f.ends.isRead
  let different := g.pinned.countP fun p => !p.same
  let incomplete := g.plugins.isEmpty || !g.skipped.isEmpty || g.notUtf8Paths != 0 ||
    failed != 0 || !g.refused.isEmpty || !g.gaps.isEmpty || !g.unused.isEmpty || different != 0
  let mut lines := [
    s!"Full scan | edges {g.edges.length}, unresolved {g.unresolved.length}, skipped {g.skipped.length}, excluded by policy {g.excluded.length}, non-UTF8 paths {g.notUtf8Paths}",
    s!"Plugins {g.plugins.length}, failed/refused files {failed}, refused readings {g.refused.length}, unsupported forms {g.gaps.length}, outside the rules {g.unused.length}, differing pins {different}",
    s!"View | {scope}. {caveat}"]
  if incomplete then lines := lines ++ ["Incomplete coverage. Check graph.json for details."]
  return (lines, incomplete)

private def placedLines (label : String) (ps : List Run.Placed) : List String :=
  ps.map fun p => s!"{label} {p.obs.type} at {siteOf p}"

def providerLines (g : GraphJson) : List String := Id.run do
  let edges := g.viewEdges
  let providers := (edges.map (·.edge.providingRepo)).dedup
  let (header, incomplete) := g.viewHeader "Go module paths match declarations only. Deployed versions are unknown."
  let mut lines := header
  if edges.isEmpty && !incomplete && g.unresolved.isEmpty then
    lines := lines ++ ["No matches in this view."]
  let groups := providers.flatMap fun provider =>
    let es := edges.filter (·.edge.providingRepo == provider)
    let consumers := (es.map (·.edge.requiringRepo)).dedup
    let names := String.intercalate ", " consumers
    s!"Provider {provider} | consumers ({consumers.length}): {names}" :: es.flatMap evidenceLines
  return lines ++ groups ++ (g.viewUnresolved.map fun f =>
    s!"Unresolved {keyOf f} at {siteOf f}") ++
    placedLines "Unsupported" g.gaps ++ placedLines "Outside the rules" g.unused

/-- What a verified report does not cover, if anything. -/
def GraphJson.uncovered (g : GraphJson) : Option String :=
  if g.skipped.isEmpty && g.notUtf8Paths == 0 && g.gaps.isEmpty && g.unused.isEmpty then none
  else some <| s!"Incomplete coverage: {g.skipped.length} skipped, {g.notUtf8Paths} non-UTF8 paths, " ++
    s!"{g.gaps.length} unsupported forms, {g.unused.length} observations outside the rules."

theorem GraphJson.uncovered_eq_none_iff {g : GraphJson} :
    g.uncovered = none ↔ g.skipped = [] ∧ g.notUtf8Paths = 0 ∧ g.gaps = [] ∧ g.unused = [] := by
  simp [uncovered, and_assoc]

/-- The version is read first, so an older report is refused by its version and not by the first
field it lacks. -/
def decodeGraphJson (j : Lean.Json) : Except String GraphJson := do
  if let .ok v := j.getObjValAs? Nat "version" then
    if v != 4 then throw s!"unsupported graph.json version {v}, scan again to write version 4"
  let g : GraphJson ← Lean.fromJson? j
  if g.version != 4 then throw "unsupported graph.json version"
  return g

theorem decodeGraphJson_version {j : Lean.Json} {g : GraphJson} (h : decodeGraphJson j = .ok g) :
    g.version = 4 := by
  simp only [decodeGraphJson, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  grind

/-- The edge names a rule of the report, and each observation of its chain is of a type that the
rule's step takes. -/
def ruled (rows : List RuleRow) (x : Rules.Evidence) : Bool :=
  rows.any fun r => r.name == x.edge.key.rule && r.param == x.edge.key.param &&
    decide (List.Forall₂ (fun ts p => p.obs.type ∈ ts) r.steps x.chain)

theorem ruled_iff {rows : List RuleRow} {x : Rules.Evidence} :
    ruled rows x = true ↔ ∃ r ∈ rows, r.name = x.edge.key.rule ∧ r.param = x.edge.key.param ∧
      List.Forall₂ (fun ts p => p.obs.type ∈ ts) r.steps x.chain := by
  simp [ruled, and_assoc]

/-- A reader shows edges by their chains. So it refuses a report with an edge that its chain does not
show or that its rule could not give, and no edge goes missing from an answer. -/
def readGraphJson (text : String) : Except String GraphJson := do
  let g ← decodeGraphJson (← Lean.Json.parse text)
  if !coherent g.observations g.edges then throw "an edge of graph.json is not what its chain says"
  if !g.evidence.all (ruled g.rules) then throw "an edge of graph.json does not follow its rule"
  return g

theorem readGraphJson_evidence {text : String} {g : GraphJson} (h : readGraphJson text = .ok g) :
    g.evidence.map (·.edge) = g.edges := by
  refine evidence_edges ?_
  simp only [readGraphJson, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  grind

def readProviders (text : String) : Except String (List String) :=
  (readGraphJson text).map providerLines

end MitosRun
