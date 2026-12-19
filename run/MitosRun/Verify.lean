module

public import MitosRun.Pipeline
public import MitosRun.Providers

@[expose] public section

/-!
Verify an untrusted graph. The scan and the two verification modes share Git reads,
workspace discovery, gate selection, mark admission, resolution and evidence construction.
Only a rescan obtains the marks independently. Never use a path, URL, binary, cache or
revision from the report as an IO argument.
-/

namespace MitosRun

open Mitos

deriving instance DecidableEq for GraphJson

namespace Verify

/-- The identity, role and scope combinations in the current v1 reports. Fail closed
on new profiles until reviewed. Replace this compatibility table when the models
declare these kinds (#1118). This does not change the model or worker contract. -/
def kinds : List (Assumption × String × FactKind × Scope) :=
  [(.extractor "GoMod", "go-module", .provides, .runtime),
   (.extractor "GoMod", "go-module", .requires, .runtime),
   (.extractor "GoImport", "go-module", .requires, .runtime),
   (.extractor "GhaUses", "gha-uses", .requires, .build),
   (.extractor "GoEnv", "env", .requires, .runtime),
   (.extractor "ToyRequire", "toy", .requires, .runtime)]

def supported (f : Located) : Bool :=
  kinds.contains (f.origin, f.fact.ident.kind, f.fact.kind, f.fact.scope)

theorem supported_iff {f : Located} :
    supported f ↔ (f.origin, f.fact.ident.kind, f.fact.kind, f.fact.scope) ∈ kinds := by
  simp [supported]

/-- Lean's parser rejects duplicate keys. Round-trip the parsed JSON so that the
derived decoder cannot silently default missing fields or discard extra ones. -/
def decode (j : Lean.Json) : Except String GraphJson := do
  let g ← decodeGraphJson j
  if !(Lean.toJson g == j) then throw "missing, extra or invalid graph.json fields"
  return g

theorem decode_exact {j : Lean.Json} {g : GraphJson} (h : decode j = .ok g) :
    g.version = 1 ∧ (Lean.toJson g == j) = true := by
  simp only [decode, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i _ hd
    split at h
    · cases h
    · cases h
      exact ⟨decodeGraphJson_version hd, by simp_all⟩

/-- Replay the supplied marks in scan order. The counts only split the proposed
facts into groups. Every selected (plugin, source) gets one row even for a short
report. Any wrong count, missing row or leftover fact fails whole-report equality.
No claimed id, origin, key, path or revision enters the new readings. -/
def rows : List (String × Source) → List FileRow → List Located → List ResultCache.Row →
    List ResultCache.Row
  | [], _, _, acc => acc.reverse
  | (plugin, src) :: rest, files, fs, acc =>
    let n := match files.head?.map (·.ends) with
      | some (.read n) => min maxMarks n
      | _ => 0
    let marks := (fs.take n).map fun f => markOf f.fact
    let row := judgeOne plugin src ⟨src.work, "ok", marks⟩
    rows rest files.tail (fs.drop n) (row :: acc)

theorem judged_plugin (plugin : String) (src : Source) (r : Ran) :
    (judgeOne plugin src r).1.plugin = plugin := by
  unfold judgeOne
  split <;> try split
  all_goals rfl

theorem mem_rows {trusted : List (String × Source)} {files : List FileRow}
    {fs : List Located} {acc : List ResultCache.Row} {file : FileRow} {src : Source}
    {marks : List Run.Mark} (h : (file, some (src, marks)) ∈ rows trusted files fs acc) :
    (file, some (src, marks)) ∈ acc ∨
      (file.plugin, src) ∈ trusted ∧ marksProblem marks = none := by
  induction trusted generalizing files fs acc with
  | nil => exact Or.inl (by simpa [rows] using h)
  | cons head tail ih =>
    obtain ⟨plugin, original⟩ := head
    rw [rows] at h
    rcases ih h with newly | ⟨hm, ok⟩
    · rcases List.mem_cons.mp newly with eq | existing
      · have hs := judgeOne_snd_eq_some_iff.mp (congrArg Prod.snd eq.symm)
        obtain ⟨rfl, rfl, _, ok⟩ := hs
        have hp := congrArg (fun x : ResultCache.Row => x.1.plugin) eq
        simp only [judged_plugin] at hp
        exact .inr ⟨List.mem_cons.mpr (.inl (by rw [hp])), ok⟩
      · exact .inl existing
    · exact .inr ⟨List.mem_cons_of_mem _ hm, ok⟩

theorem rows_sources (trusted : List (String × Source)) (files : List FileRow)
    (fs : List Located) (acc : List ResultCache.Row) :
    let names := fun (r : ResultCache.Row) => (r.1.plugin, r.1.repo, r.1.path)
    (rows trusted files fs acc).map names = acc.reverse.map names ++
      trusted.map fun x => (x.1, x.2.repo.name, x.2.path) := by
  induction trusted generalizing files fs acc with
  | nil => simp [rows]
  | cons head tail ih =>
    obtain ⟨plugin, src⟩ := head
    simp only [rows, ih, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      judged_plugin, judgeOne_fst_file, List.append_assoc, List.cons_append, List.nil_append]

/-- The flat list preserves plugin and Git source order. -/
def inputs (p : Prepared) : List (String × Source) :=
  (p.base.plugins.zip p.files).flatMap fun ((plugin, _), srcs, _) =>
    srcs.map (plugin, ·)

theorem inputs_mem {p : Prepared} {plugin : String} {s : Source} :
    (plugin, s) ∈ inputs p ↔ ∃ digest srcs skipped,
      ((plugin, digest), srcs, skipped) ∈ p.base.plugins.zip p.files ∧ s ∈ srcs := by
  simp [inputs, List.mem_flatMap]

/-- Only trusted command-line inputs enter the scan. A rescan uses a fresh output
directory, the built-in gate and no result cache. Explicit gate selection also
forces a fresh per-file call for duplicate bytes (see `gather`). -/
def replayArgs (a : Args) : Args :=
  { a with
    gate := some (a.mitosRoot / ".lake" / "build" / "bin" / "mitos-gate")
    resultCache := none }

theorem replayArgs_fresh (a : Args) :
    (replayArgs a).resultCache = none ∧
    (replayArgs a).gate = some (a.mitosRoot / ".lake" / "build" / "bin" / "mitos-gate") :=
  ⟨rfl, rfl⟩

/-- The full replay branch receives no input from the saved report. -/
def expected (a : Args) (rescan : Bool) (g : GraphJson) : RunM Report := do
  if rescan then return ← graphPhases (replayArgs a)
  let p ← prepare (replayArgs a)
  let data ← p.finish a (rows (inputs p) g.files g.facts [])
  return assemble data

theorem rescan_independent (a : Args) (g : GraphJson) :
    expected a true g = graphPhases (replayArgs a) := by
  simp [expected]

/-- Check the complete typed value, including order, file outcomes, pin rows,
coverage gaps, chain copies, assumptions and unresolved ids. -/
def accepts (g : GraphJson) (r : Report) : Bool :=
  !g.repos.isEmpty && g.facts.all supported && r.clean && decide (g = GraphJson.ofReport r)

theorem accepts_iff {g : GraphJson} {r : Report} :
    accepts g r ↔ g.repos ≠ [] ∧ (∀ f ∈ g.facts,
      (f.origin, f.fact.ident.kind, f.fact.kind, f.fact.scope) ∈ kinds) ∧
      r.clean ∧ g = GraphJson.ofReport r := by
  simp [accepts, List.all_eq_true, supported_iff, and_assoc]

/-- In either mode every accepted edge and every unresolved id are exactly what
the proved resolver returns on the admitted readings. The theorem does not assume
the set of supplied marks was complete. -/
theorem accepts_evidence {g : GraphJson} {data : Gathered} (h : accepts g (assemble data)) :
    g.facts = Run.admit (readingsAll data) ∧
    g.edges = Run.graph Impl.resolve g.facts ∧
    g.unresolved = (Impl.resolve g.facts).unresolved ∧
    Run.EveryEdgeEvidenced (readingsAll data) g.facts g.edges := by
  obtain ⟨_, _, _, rfl⟩ := accepts_iff.mp h
  let rs := readingsAll data
  change (build rs).facts = _ ∧ (build rs).evidence = Run.graph _ (build rs).facts ∧
    (build rs).unresolved = (Impl.resolve (build rs).facts).unresolved ∧
    Run.EveryEdgeEvidenced rs (build rs).facts (build rs).evidence
  exact ⟨build_facts rs, by rw [build_evidence, build_facts],
    by rw [build_unresolved, build_facts], build_evidenced rs⟩

/-- Even an unresolved claim has a concrete source in the trusted selection.
The report never supplies the text used to check the key. -/
theorem supplied_anchored {trusted : List (String × Source)} {g : GraphJson} {data : Gathered}
    (h : accepts g (assemble data)) (hr : data.judged = rows trusted g.files g.facts []) :
    ∀ f ∈ g.facts, ∃ plugin src, (plugin, src) ∈ trusted ∧
      f.repo = src.repo.name ∧ f.rev = src.repo.commit ∧ f.path = src.path ∧
      f.origin = .extractor plugin ∧ f.fact.span.text src.text.toList = some f.fact.ident.key.toList := by
  intro f hf
  rw [(accepts_evidence h).1] at hf
  obtain ⟨r, hi, repo, rev, path, origin, _, _, _, _, key⟩ :=
    Run.admit_admitted (readingsAll data) f hf
  obtain ⟨file, src, marks, hm, _, _, rfl⟩ :=
    mem_readingsAll.mp (List.mem_of_getElem? hi)
  rw [hr] at hm
  have valid := (mem_rows hm).resolve_left (List.not_mem_nil)
  exact ⟨file.plugin, src, valid.1, repo, rev, path, origin, key⟩

/-- Diagnostic glue after a rejection. Never chooses the verdict. -/
def diagnosis (g : GraphJson) (r : Report) : String :=
  if g.repos.isEmpty || g.repos != r.repos then "repository pins differ or are empty"
  else if g.plugins != r.plugins then "accepted plugin records differ"
  else if !g.facts.all supported then "unsupported extractor, identity kind, role or scope"
  else if !r.clean then "incomplete checks, failed files, refused marks or unmatched pins"
  else if g.facts != r.graph.facts then "facts differ (check commits, ids, keys and byte spans)"
  else if g.edges != r.graph.evidence then "edges, endpoints or evidence chains differ"
  else if g.unresolved != r.graph.unresolved then "unresolved ids differ"
  else if g.pinned != r.pins || g.pinnedPairs != r.pairs then "designated pins or pairs differ (check --pinned)"
  else "file outcomes, reading counts or coverage gaps differ"

end Verify
end MitosRun
