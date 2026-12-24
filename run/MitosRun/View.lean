module

public import Mitos.Core.Spec.Rules.Go
public import Mitos.Proofs.Rules
public import MitosRun.Evidence
public import MitosRun.Gathered
public import Std.Data.HashSet

@[expose] public section

/-!
`run/MitosRun/View.lean`: the answers that a snapshot gives. It holds none of them, so each command
resolves them again, by the one call of `Impl.Rules.resolve` with the rules of `Rules.Go.table`. The
theorems about the resolver need no more than a well-formed snapshot, which is what the reader gives.
-/

namespace MitosRun

open Mitos

/-- The rules of the product. They are trusted and written in the spec: no plugin and no snapshot
supplies one. -/
abbrev table : Rules.Table := Rules.Go.table

/-- What the commands say of a rule: its name, and the types that each of its steps takes. -/
structure RuleRow where
  name  : String
  param : List String
  steps : List (List String)
  deriving DecidableEq, Repr

def ruleRows : List RuleRow :=
  (table.rules .dependency).map fun r => ⟨r.name, r.param, r.steps.map (·.types)⟩

structure View where
  snapshot : Snapshot
  observations : List Run.Placed
  edges : List Rules.Edge
  /-- The observations that a rule could answer for and none does. -/
  unresolved : List Nat

/-- One call of `Impl.Rules.resolve` gives both the edges and the unresolved observations. -/
def view (s : Snapshot) : View :=
  let S := s.scan
  let found := Impl.Rules.resolve table S .dependency
  { snapshot := s, observations := S.placed, edges := Impl.Rules.edgesOf S found
    unresolved := (found.filter (·.answers.isEmpty)).map (·.subject) }

/-- Each edge with its chain, read back from the ids that the edge stores. -/
def View.evidence (v : View) : List Rules.Evidence := MitosRun.evidence v.observations v.edges

/-! ## The answers are those of the proved resolver -/

theorem view_edges (s : Snapshot) : (view s).edges = Impl.Rules.edges table s.scan := rfl

theorem view_evidence (s : Snapshot) : (view s).evidence =
    Rules.evidence s.scan.placed (Impl.Rules.edges table s.scan) := evidence_eq ..

section
variable {s : Snapshot} (h : s.Ok)
include h

/-- The unresolved ids are those of the observations that the table asks about and no chain answers. -/
theorem mem_view_unresolved {i : Nat} : i ∈ (view s).unresolved ↔
    ∃ p ∈ s.scan.placed, p.id = i ∧ table.asks .dependency p = true ∧
      Rules.derivations table s.scan.placed .dependency p = [] := by
  refine Iff.trans ?_ (Proofs.rules_correct.unresolvedExact table s.scan .dependency
    Rules.Go.table_ok (Snapshot.scan_wellFormed h) i)
  simp only [view, List.mem_map, List.mem_filter, List.isEmpty_iff]
  exact ⟨fun ⟨f, ⟨hf, ha⟩, hs⟩ => ⟨f, hf, hs, ha⟩, fun ⟨f, hf, hs, ha⟩ => ⟨f, ⟨hf, ha⟩, hs⟩⟩

/-- No edge is without its chain. -/
theorem view_evidence_edges : (view s).evidence.map (·.edge) = (view s).edges := by
  rw [view_evidence, view_edges]
  exact Proofs.rules_correct.evidence_edges Rules.Go.table_ok (Snapshot.scan_wellFormed h)

/-- Each edge follows from its chain by a rule. -/
theorem view_derived : ∀ x ∈ (view s).evidence, x.Derived table s.scan.placed := by
  rw [view_evidence]
  exact fun _ => Proofs.rules_correct.mem_evidence Rules.Go.table_ok (Snapshot.scan_wellFormed h)

end

/-- For the snapshot of a run, each observation behind an edge is one that admission reads in a file of
the run. -/
theorem run_evidenced {g : Gathered} (h : g.Checked) :
    Rules.EveryEdgeEvidenced table (readingsAll g) g.snapshot.scan.placed
      (view g.snapshot).evidence := by
  rw [view_evidence]
  exact Proofs.rules_correct.evidenced Rules.Go.table_ok (Snapshot.scan_wellFormed (run_ok h))
    (snapshot_placed h ▸ Run.admit_admitted _)

/-! ## What no answer speaks of -/

/-- The forms that a model recognises and does not support. -/
def View.gaps (v : View) : List Run.Placed := v.observations.filter (·.gap)

/-- Whether some step of a rule reads observations like `p`. A step finds them by type and key. -/
def readBy (rows : List RuleRow) (p : Run.Placed) : Bool :=
  p.ident.isSome && rows.any (·.steps.any (·.contains p.obs.type))

/-- The observations that are no gap, that no rule reads and that are not listed as unresolved, so
nothing in the answers speaks of them. -/
def unused (rows : List RuleRow) (unresolved : List Nat) (ps : List Run.Placed) : List Run.Placed :=
  let asked := Std.HashSet.ofList unresolved
  ps.filter fun p => !p.gap && !readBy rows p && !asked.contains p.id

theorem mem_unused {rows : List RuleRow} {unresolved : List Nat} {ps : List Run.Placed}
    {p : Run.Placed} : p ∈ unused rows unresolved ps ↔
      p ∈ ps ∧ p.gap = false ∧ readBy rows p = false ∧ p.id ∉ unresolved := by
  simp [unused, and_assoc]

def View.unused (v : View) : List Run.Placed := MitosRun.unused ruleRows v.unresolved v.observations

/-- No observation leaves the answers in silence: each one is a gap, is read by a rule, is listed as
unresolved, or is listed as unused. -/
theorem View.observation_accounted (v : View) {p : Run.Placed} (h : p ∈ v.observations) :
    p ∈ v.gaps ∨ readBy ruleRows p = true ∨ p.id ∈ v.unresolved ∨ p ∈ v.unused := by
  by_cases hg : p.gap = true
  · exact .inl (by simp [gaps, h, hg])
  by_cases hr : readBy ruleRows p = true
  · exact .inr (.inl hr)
  by_cases hu : p.id ∈ v.unresolved
  · exact .inr (.inr (.inl hu))
  · exact .inr (.inr (.inr (mem_unused.2 ⟨h, by simpa using hg, by simpa using hr, hu⟩)))

/-- Every observation that a step of the table takes is one that a rule reads, so none of a chain is
listed as unused. -/
theorem readBy_of_takes {r : Rules.Rule} (hr : r ∈ table.rules .dependency) {st : Rules.Step}
    (hs : st ∈ r.steps) {c : List Run.Placed} {p : Run.Placed} (h : st.takes c p = true)
    (hi : p.ident.isSome) : readBy ruleRows p = true := by
  simp only [readBy, hi, Bool.true_and, List.any_eq_true]
  refine ⟨_, List.mem_map_of_mem hr, _, List.mem_map_of_mem hs, ?_⟩
  simp only [Rules.Step.takes, Bool.and_eq_true] at h
  exact h.1.1.1.2

/-- The files that a model reads and no worker was given. -/
def View.skipped (v : View) : List Snapshot.File := v.snapshot.files.filter (·.isSkipped)

/-- The files whose worker failed or whose marks were refused. -/
def View.failed (v : View) : List Snapshot.File := v.snapshot.files.filter (·.isFailed)

/-- The files that a model's policy leaves out. -/
def View.excluded (v : View) : List Snapshot.File :=
  v.snapshot.files.filter fun f => f.outcome matches .excluded _

/-- How many paths are not UTF-8, in all repositories. -/
def View.unnamed (v : View) : Nat := (v.snapshot.repos.map (·.unnamed)).sum

end MitosRun
