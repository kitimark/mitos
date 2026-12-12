module

public import MitosRun.Output
public import Std.Data.HashSet

public section

namespace MitosRun

open Mitos

private def location (f : Located) : String :=
  s!"{f.repo}@{f.rev}:{f.path} bytes {f.fact.span.start}+{f.fact.span.len}"

private def evidenceLines (e : Run.Evidence) : List String :=
  let r := e.chain.requirement
  let p := e.chain.provision
  [s!"  {r.repo} -> {p.repo}  {r.fact.ident.key}",
   s!"    requires {location r}"] ++
  e.chain.via.map (fun f => s!"    via {location f}") ++
  [s!"    provides {location p}",
   s!"    assumptions {(Lean.toJson e.edge.assumes).compress}"]

def providerLines (g : GraphJson) : List String := Id.run do
  let selected (f : Located) := g.pinned.isEmpty ||
    g.pinned.any fun p => p.repo == f.repo && p.path == f.path
  let edges := g.edges.filter fun e => selected e.chain.requirement && selected e.chain.provision
  let providers := (edges.map (·.edge.providingRepo)).dedup
  let scope := if g.pinned.isEmpty then "all files" else s!"{g.pinned.length} designated files"
  let failed := g.files.countP fun f => !f.ends.isRead
  let different := g.pinned.countP fun p => !p.same
  let incomplete := g.plugins.isEmpty || !g.skipped.isEmpty || g.notUtf8Paths != 0 ||
    failed != 0 || !g.refused.isEmpty || different != 0
  let mut lines := [
    s!"Full scan | edges {g.edges.length}, unresolved {g.unresolved.length}, skipped {g.skipped.length}, non-UTF8 paths {g.notUtf8Paths}",
    s!"Plugins {g.plugins.length}, failed/refused files {failed}, refused readings {g.refused.length}, differing pins {different}",
    s!"View | {scope}. Go module paths match declarations only. Deployed versions are unknown."]
  if incomplete then lines := lines ++ ["Incomplete coverage. Check graph.json for details."]
  if edges.isEmpty && !incomplete && g.unresolved.isEmpty then
    lines := lines ++ ["No matches in this view."]
  let groups := providers.flatMap fun provider =>
    let es := edges.filter (·.edge.providingRepo == provider)
    let consumers := (es.map (·.edge.requiringRepo)).dedup
    let names := String.intercalate ", " consumers
    s!"Provider {provider} | consumers ({consumers.length}): {names}" :: es.flatMap evidenceLines
  let ids := Std.HashSet.ofList g.unresolved
  let missing := g.facts.filter fun f => ids.contains f.id && selected f
  return lines ++ groups ++ missing.map fun f =>
    s!"Unresolved {f.fact.ident.key} at {location f}"

def readProviders (text : String) : Except String (List String) := do
  let g : GraphJson ← Lean.fromJson? (← Lean.Json.parse text)
  if g.version != 1 then throw "unsupported graph.json version"
  return providerLines g

end MitosRun
