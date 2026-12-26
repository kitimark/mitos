module

public import Mitos.Core.Respond.Trace
public import Mitos.Core.Spec.Rules.Go
public import Mitos.Core.Spec.Rules.LeanImport.Theorems
public import Mitos.Proofs.Rules
public import Mitos.Proofs.Rules.LeanImport
public import MitosRun.Evidence
public import MitosRun.Gathered
public import Std.Data.HashSet

@[expose] public section

/-!
`run/MitosRun/View.lean`: the edges that a snapshot gives, for the counts of a scan and a verification,
the evaluation's report and the Lean commands. The queries answer through `MitosRun.Answer`. A snapshot holds
no edge, so each command resolves them again, by the one call of `Impl.Rules.resolve` with the rules of `Rules.Go.table`, and
one call for each Lean build context with those of `Rules.LeanImport.table`. The
theorems about the resolver need no more than a well-formed snapshot, which is what the reader gives.
-/

namespace MitosRun

open Mitos

/-- The rules of dependencies, behind each command that ships. They are trusted and written
in the spec: no plugin and no snapshot supplies one. -/
abbrev table : Rules.Table := Rules.Go.table

/-- What the commands say of a rule: its name, and the types that each of its steps takes. -/
structure RuleRow where
  name  : String
  param : List String
  steps : List (List String)
  deriving DecidableEq, Repr

def ruleRows : List RuleRow :=
  (table.rules .dependency).map fun r => ⟨r.name, r.param, r.steps.map (·.types)⟩

/-! ## Lean imports (#1390)

Each build context of the snapshot asks of each `lean.import` in a file that it builds which files can
provide it. The rules are those of `Rules.LeanImport.table` over the snapshot's contexts, which
`Impl.Rules.LeanImport.table` looks up, and the answers are again one call of `Impl.Rules.resolve` for
each context. -/

/-- The build contexts of the snapshot. -/
def contexts (s : Snapshot) : List LeanProvider.Context := s.builds.map (·.context)

/-- What the provider questions of a snapshot found. -/
structure LeanView where
  /-- Each context, with one finding for each import that it asks about. -/
  found : List (LeanProvider.Context × List Rules.Finding)
  /-- The imports in files that no context builds, so that no question is about them. -/
  noContext : List Run.Placed

/-- The provider answers of a snapshot, or why the contexts allow none: the table is well formed only
for contexts that `Rules.LeanImport.Valid` accepts. -/
def leanView (s : Snapshot) : Except String LeanView :=
  let cs := contexts s
  if Rules.LeanImport.Valid cs then
    let table := Impl.Rules.LeanImport.table cs
    let S := s.scan
    .ok { found := cs.map fun c => (c, Impl.Rules.resolve table S (.provider c.name))
          noContext := Impl.Rules.LeanImport.noContext cs S.placed }
  else .error "the build contexts repeat a name or a library, or name a path with a slash in a part"

theorem leanView_eq_ok {s : Snapshot} {v : LeanView} (h : leanView s = .ok v) :
    Rules.LeanImport.Valid (contexts s) ∧
      v.found = (contexts s).map (fun c =>
        (c, Impl.Rules.resolve (Rules.LeanImport.table (contexts s)) s.scan (.provider c.name))) ∧
      v.noContext = Rules.LeanImport.noContext (contexts s) s.scan.placed := by
  simp only [leanView, Impl.Rules.LeanImport.table_eq, Impl.Rules.LeanImport.noContext_eq] at h
  split at h
  · cases h; exact ⟨by assumption, rfl, rfl⟩
  · cases h

/-- **An answer is confirmed exactly when the provider rule calls it unique** in its context, and no AI
reported the import. -/
theorem leanView_confirmed {s : Snapshot} (hs : s.Ok) {v : LeanView} (h : leanView s = .ok v)
    {c : LeanProvider.Context} {fs : List Rules.Finding} (hc : (c, fs) ∈ v.found) {f : Rules.Finding}
    (hf : f ∈ fs) {p : Run.Placed} (hp : f.About s.scan p) {a : Rules.Answer} (ha : a ∈ f.answers) :
    a.status = .confirmed ↔
      p.origin.isAI = false ∧ ∃ m, Rules.LeanImport.moduleOf p = some m ∧ (c.answer m).unique = true := by
  obtain ⟨hv, hfound, -⟩ := leanView_eq_ok h
  rw [hfound] at hc
  obtain ⟨c', hc', he⟩ := List.mem_map.1 hc
  cases he
  exact Rules.LeanImport.confirmed_iff Proofs.rules_correct hv (Snapshot.scan_wellFormed hs)
    (Rules.LeanImport.reported_incomplete hv rfl) hc' hf hp ha

/-- No import is dropped: an import of the snapshot is asked about in some context, or is listed as in
no context, and not both. -/
theorem leanView_accounted {s : Snapshot} {v : LeanView} (h : leanView s = .ok v) {p : Run.Placed}
    (hp : p ∈ s.scan.placed) (hi : Rules.LeanImport.isImport p = true) :
    (∃ c ∈ contexts s, (Rules.LeanImport.table (contexts s)).asks (.provider c.name) p = true) ↔
      p ∉ v.noContext := by
  obtain ⟨hv, -, hn⟩ := leanView_eq_ok h
  rw [hn]
  exact Rules.LeanImport.no_context hv hp hi

structure View where
  snapshot : Snapshot
  observations : List Run.Placed
  edges : List Rules.Edge
  /-- The observations that a rule could answer for and none does. -/
  unresolved : List Nat

/-- The provider answers of the Lean imports, or why there are none. They are worked out when a command
asks for them, since they can take longer than all the rest. -/
def View.lean (v : View) : Except String LeanView := leanView v.snapshot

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

/-- Whether the contexts allow provider answers. It works out none of them. -/
def View.leanOk (v : View) : Bool := Rules.LeanImport.Valid (contexts v.snapshot)

theorem View.leanOk_iff (v : View) : v.leanOk = true ↔ ∃ l, v.lean = .ok l := by
  simp only [leanOk, lean, leanView, decide_eq_true_eq]
  split <;> simp [*]

/-- A Lean import that the provider questions account for: some context asks about it, or it is listed
as in no context (`leanView_accounted`). -/
def View.leanAsked (v : View) (p : Run.Placed) : Bool := v.leanOk && Rules.LeanImport.isImport p

/-- The types that `mitos trace` reads and no rule of dependencies does. A `go.replace` stays out: a dependency answer
ignores it and can be wrong for that, so a scan has to say how many there are. -/
def traceTypes : List String := Respond.Trace.view.needs.filter (· != "go.replace")

/-- Whether the scan looked for everything that a trace needs. Else a trace is refused, and reads nothing. -/
def View.traceOk (v : View) : Bool := decide (Respond.Covered Respond.Trace.view v.snapshot)

/-- An observation that a trace can read. -/
def View.traceRead (v : View) (p : Run.Placed) : Bool := v.traceOk && traceTypes.contains p.obs.type

def View.unused (v : View) : List Run.Placed :=
  let ok := v.leanOk
  let traced := v.traceOk
  (MitosRun.unused ruleRows v.unresolved v.observations).filter
    fun p => !(ok && Rules.LeanImport.isImport p) && !(traced && traceTypes.contains p.obs.type)

/-- No observation leaves the answers in silence: each one is a gap, is read by a rule, is listed as
unresolved, is a Lean import that the provider questions account for, is one that a trace can read, or is
listed as unused. -/
theorem View.observation_accounted (v : View) {p : Run.Placed} (h : p ∈ v.observations) :
    p ∈ v.gaps ∨ readBy ruleRows p = true ∨ p.id ∈ v.unresolved ∨ v.leanAsked p = true ∨
      v.traceRead p = true ∨ p ∈ v.unused := by
  by_cases hg : p.gap = true
  · exact .inl (by simp [gaps, h, hg])
  by_cases hr : readBy ruleRows p = true
  · exact .inr (.inl hr)
  by_cases hu : p.id ∈ v.unresolved
  · exact .inr (.inr (.inl hu))
  by_cases hl : v.leanAsked p = true
  · exact .inr (.inr (.inr (.inl hl)))
  by_cases ht : v.traceRead p = true
  · exact .inr (.inr (.inr (.inr (.inl ht))))
  · refine .inr (.inr (.inr (.inr (.inr ?_))))
    simp only [leanAsked] at hl
    simp only [traceRead] at ht
    simp only [unused, List.mem_filter, hl, ht, Bool.not_false, Bool.and_self, and_true]
    exact mem_unused.2 ⟨h, by simpa using hg, by simpa using hr, hu⟩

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
