module

public import Lean.Data.Json
public import MitosRun.View

public section

/-! `run/MitosRun/Providers.lean`: a saved snapshot as each command shows it, and why a file is not one. -/

namespace MitosRun

open Mitos

deriving instance Lean.ToJson, Lean.FromJson for Mitos.Assumption, Mitos.Status, Mitos.Scope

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

def View.unresolvedObservations (v : View) : List Run.Placed :=
  let ids := Std.HashSet.ofList v.unresolved
  v.observations.filter fun p => ids.contains p.id

theorem View.mem_unresolvedObservations {v : View} {p : Run.Placed} :
    p ∈ v.unresolvedObservations ↔ p ∈ v.observations ∧ p.id ∈ v.unresolved := by
  simp [unresolvedObservations]

/-- The counts of the scan, and whether some of it was not read or not understood. -/
def View.header (v : View) (caveat : String) : List String × Bool := Id.run do
  let incomplete := !v.skipped.isEmpty || v.unnamed != 0 || !v.failed.isEmpty || !v.gaps.isEmpty ||
    !v.unused.isEmpty
  let mut lines := [
    s!"Full scan | edges {v.edges.length}, unresolved {v.unresolved.length}, skipped {v.skipped.length}, excluded by policy {v.excluded.length}, non-UTF8 paths {v.unnamed}",
    s!"Plugins {v.snapshot.extractors.length}, failed/refused files {v.failed.length}, unsupported forms {v.gaps.length}, outside the rules {v.unused.length}",
    s!"View | {caveat}"]
  if incomplete then lines := lines ++ ["Incomplete coverage. Check the snapshot for details."]
  return (lines, incomplete)

private def placedLines (label : String) (ps : List Run.Placed) : List String :=
  ps.map fun p => s!"{label} {p.obs.type} at {siteOf p}"

def providerLines (g : View) : List String := Id.run do
  let edges := g.evidence
  let providers := (edges.map (·.edge.providingRepo)).dedup
  let (header, incomplete) := g.header "Go module paths match declarations only. Deployed versions are unknown."
  let mut lines := header
  if edges.isEmpty && !incomplete && g.unresolved.isEmpty then
    lines := lines ++ ["No matches in this view."]
  let groups := providers.flatMap fun provider =>
    let es := edges.filter (·.edge.providingRepo == provider)
    let consumers := (es.map (·.edge.requiringRepo)).dedup
    let names := String.intercalate ", " consumers
    s!"Provider {provider} | consumers ({consumers.length}): {names}" :: es.flatMap evidenceLines
  return lines ++ groups ++ (g.unresolvedObservations.map fun f =>
    s!"Unresolved {keyOf f} at {siteOf f}") ++
    placedLines "Unsupported" g.gaps ++ placedLines "Outside the rules" g.unused

/-- What a verified snapshot does not cover, if anything. -/
def View.uncovered (v : View) : Option String :=
  if v.skipped.isEmpty && v.unnamed == 0 && v.gaps.isEmpty && v.unused.isEmpty then none
  else some <| s!"Incomplete coverage: {v.skipped.length} skipped, {v.unnamed} non-UTF8 paths, " ++
    s!"{v.gaps.length} unsupported forms, {v.unused.length} observations outside the rules."

theorem View.uncovered_eq_none_iff {v : View} :
    v.uncovered = none ↔ v.skipped = [] ∧ v.unnamed = 0 ∧ v.gaps = [] ∧ v.unused = [] := by
  simp [uncovered, and_assoc]

/-! ## The file -/

/-- What a command says of a file that it refuses. -/
def refusalText : Snapshot.Refusal → String
  | .version n => s!"unsupported_snapshot_version: the file has version {n} and this mitos reads version " ++
      s!"{Snapshot.version}, so scan again"
  | .rules n => s!"unsupported_snapshot_version: the scan was made for version {n} of the rules and this " ++
      s!"mitos has version {Rules.version}, so scan again"
  | .malformed => "not a snapshot as mitos scan writes it"

def readSnapshot (b : ByteArray) : Except String Snapshot := (Impl.Snapshot.read b).mapError refusalText

/-- A command shows a snapshot only for the exact bytes that a scan of it writes. -/
theorem readSnapshot_eq_ok {b : ByteArray} {s : Snapshot} :
    readSnapshot b = .ok s ↔ s.Ok ∧ s.Fits ∧ b = s.encoding := by
  rw [← Proofs.Snapshot.read_exact b s, readSnapshot]
  cases Impl.Snapshot.read b <;> simp [Except.mapError]

end MitosRun
