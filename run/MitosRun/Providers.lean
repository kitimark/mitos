module

public import MitosRun.Output
public import Std.Data.HashSet

public section

namespace MitosRun

open Mitos

def location (repo rev path : String) (sp : Span) : String :=
  s!"{repo}@{rev}:{path} bytes {sp.start}+{sp.len}"

def factLocation (f : Located) : String := location f.repo f.rev f.path f.fact.span

private def evidenceLines (e : Run.Evidence) : List String :=
  let r := e.chain.requirement
  let p := e.chain.provision
  [s!"  {r.repo} -> {p.repo}  {r.fact.ident.key}",
   s!"    requires {factLocation r}"] ++
  e.chain.via.map (fun f => s!"    via {factLocation f}") ++
  [s!"    provides {factLocation p}",
   s!"    assumptions {(Lean.toJson e.edge.assumes).compress}"]

/-- All report views use the same endpoint scope. -/
def GraphJson.selected (g : GraphJson) (f : Located) : Bool :=
  g.pinned.isEmpty || g.pinned.any fun p => p.repo == f.repo && p.path == f.path

theorem GraphJson.selected_iff (g : GraphJson) (f : Located) :
    g.selected f = true ↔ g.pinned = [] ∨ ∃ p ∈ g.pinned, p.repo = f.repo ∧ p.path = f.path := by
  simp [selected]

def GraphJson.viewEdges (g : GraphJson) : List Run.Evidence :=
  g.edges.filter fun e => g.selected e.chain.requirement && g.selected e.chain.provision

theorem GraphJson.mem_viewEdges {g : GraphJson} {e : Run.Evidence} :
    e ∈ g.viewEdges ↔ e ∈ g.edges ∧
      g.selected e.chain.requirement = true ∧ g.selected e.chain.provision = true := by
  simp [viewEdges]

def GraphJson.viewUnresolved (g : GraphJson) : List Located :=
  let ids := Std.HashSet.ofList g.unresolved
  g.facts.filter fun f => ids.contains f.id && g.selected f

theorem GraphJson.mem_viewUnresolved {g : GraphJson} {f : Located} :
    f ∈ g.viewUnresolved ↔ f ∈ g.facts ∧ f.id ∈ g.unresolved ∧ g.selected f = true := by
  simp [viewUnresolved]

/-- Counts cover the full scan even in a view restricted to designated files. -/
def GraphJson.viewHeader (g : GraphJson) (caveat : String) : List String × Bool := Id.run do
  let scope := if g.pinned.isEmpty then "all files" else s!"{g.pinned.length} designated files"
  let failed := g.files.countP fun f => !f.ends.isRead
  let different := g.pinned.countP fun p => !p.same
  let incomplete := g.plugins.isEmpty || !g.skipped.isEmpty || g.notUtf8Paths != 0 ||
    failed != 0 || !g.refused.isEmpty || !g.gaps.isEmpty || !g.unviewed.isEmpty || different != 0
  let mut lines := [
    s!"Full scan | edges {g.edges.length}, unresolved {g.unresolved.length}, skipped {g.skipped.length}, excluded by policy {g.excluded.length}, non-UTF8 paths {g.notUtf8Paths}",
    s!"Plugins {g.plugins.length}, failed/refused files {failed}, refused readings {g.refused.length}, unsupported forms {g.gaps.length}, outside the view {g.unviewed.length}, differing pins {different}",
    s!"View | {scope}. {caveat}"]
  if incomplete then lines := lines ++ ["Incomplete coverage. Check graph.json for details."]
  return (lines, incomplete)

private def placedLines (label : String) (ps : List Run.Placed) : List String :=
  ps.map fun p => s!"{label} {p.obs.type} at {location p.repo p.rev p.path p.site}"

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
    s!"Unresolved {f.fact.ident.key} at {factLocation f}") ++
    placedLines "Unsupported" g.gaps ++ placedLines "Outside the view" g.unviewed

/-- What a verified report does not cover, if anything. -/
def GraphJson.uncovered (g : GraphJson) : Option String :=
  if g.skipped.isEmpty && g.notUtf8Paths == 0 && g.gaps.isEmpty && g.unviewed.isEmpty then none
  else some <| s!"Incomplete coverage: {g.skipped.length} skipped, {g.notUtf8Paths} non-UTF8 paths, " ++
    s!"{g.gaps.length} unsupported forms, {g.unviewed.length} observations outside the view."

theorem GraphJson.uncovered_eq_none_iff {g : GraphJson} :
    g.uncovered = none ↔ g.skipped = [] ∧ g.notUtf8Paths = 0 ∧ g.gaps = [] ∧ g.unviewed = [] := by
  simp [uncovered, and_assoc]

/-- The version is read first, so an older report is refused by its version and not by the first
field it lacks. -/
def decodeGraphJson (j : Lean.Json) : Except String GraphJson := do
  if let .ok v := j.getObjValAs? Nat "version" then
    if v != 3 then throw s!"unsupported graph.json version {v}, scan again to write version 3"
  let g : GraphJson ← Lean.fromJson? j
  if g.version != 3 then throw "unsupported graph.json version"
  return g

theorem decodeGraphJson_version {j : Lean.Json} {g : GraphJson} (h : decodeGraphJson j = .ok g) :
    g.version = 3 := by
  simp only [decodeGraphJson, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  grind

def readGraphJson (text : String) : Except String GraphJson :=
  (Lean.Json.parse text).bind decodeGraphJson

def readProviders (text : String) : Except String (List String) :=
  (readGraphJson text).map providerLines

end MitosRun
