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

/-- Whether the model of the plugin that `p` names as its origin declares its type and shape, with the
scope that the file's role leaves of the declared one. The plugins are the trusted workspace's, never
the report's. -/
def supported (ps : List Plugin) (p : Run.Placed) : Bool :=
  ps.any fun pl => p.origin == .extractor pl.name &&
    (declared? pl.types p.obs.type p.obs.names).any fun d =>
      p.scope == d.1.scope.within p.role && p.gap == d.1.gap

theorem supported_iff {ps : List Plugin} {p : Run.Placed} :
    supported ps p ↔ ∃ pl ∈ ps, p.origin = .extractor pl.name ∧
      ∃ d, declared? pl.types p.obs.type p.obs.names = some d ∧
        p.scope = d.1.scope.within p.role ∧ p.gap = d.1.gap := by
  simp [supported, Option.any_eq_true]

/-- Admission keeps the mark whole, so an honest report replays the marks that its scan read, in every
role. -/
theorem replayed_mark {rs : List Run.Reading} {p : Run.Placed} (h : p ∈ Run.admit rs) :
    ∃ r, rs[p.id]? = some r ∧ p.obs.mark = r.mark := by
  obtain ⟨r, hr, hf⟩ := Run.admit_admitted rs p h
  exact ⟨r, hr, hf.2.2.2.2.2.1⟩

/-- Lean's parser rejects duplicate keys. Round-trip the parsed JSON so that the
derived decoder cannot silently default missing fields or discard extra ones. -/
def decode (j : Lean.Json) : Except String GraphJson := do
  let g ← decodeGraphJson j
  if !(Lean.toJson g == j) then throw "missing, extra or invalid graph.json fields"
  return g

theorem decode_exact {j : Lean.Json} {g : GraphJson} (h : decode j = .ok g) :
    g.version = 4 ∧ (Lean.toJson g == j) = true := by
  simp only [decode, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i _ hd
    split at h
    · cases h
    · cases h
      exact ⟨decodeGraphJson_version hd, by simp_all⟩

/-- Replay the supplied marks in scan order. The counts only split the proposed
observations into groups. Every selected (plugin, source) gets one row even for a short
report. Any wrong count, missing row or leftover observation fails whole-report equality.
No claimed id, origin, text, key, scope, path, revision or role enters the new readings. -/
def rows : List (Plugin × Source) → List FileRow → List Run.Placed → List ResultCache.Row →
    List ResultCache.Row
  | [], _, _, acc => acc.reverse
  | (plugin, src) :: rest, files, ps, acc =>
    let n := match files.head?.map (·.ends) with
      | some (.read n) => min maxMarks n
      | _ => 0
    let marks := (ps.take n).map (·.obs.mark)
    let row := judgeOne plugin src ⟨src.work, "ok", marks⟩
    rows rest files.tail (ps.drop n) (row :: acc)

theorem judged_plugin (plugin : Plugin) (src : Source) (r : Ran) :
    (judgeOne plugin src r).1.plugin = plugin.name := by
  unfold judgeOne
  split <;> try split
  all_goals rfl

theorem mem_rows {trusted : List (Plugin × Source)} {files : List FileRow}
    {fs : List Run.Placed} {acc : List ResultCache.Row} {file : FileRow} {src : Source}
    {marks : List Run.Mark} (h : (file, some (src, marks)) ∈ rows trusted files fs acc) :
    (file, some (src, marks)) ∈ acc ∨
      ∃ plugin, plugin.name = file.plugin ∧ (plugin, src) ∈ trusted ∧
        marksProblem plugin.types marks = none := by
  induction trusted generalizing files fs acc with
  | nil => exact Or.inl (by simpa [rows] using h)
  | cons head tail ih =>
    obtain ⟨plugin, original⟩ := head
    rw [rows] at h
    rcases ih h with newly | ⟨p, hp, hm, ok⟩
    · rcases List.mem_cons.mp newly with eq | existing
      · have hs := judgeOne_snd_eq_some_iff.mp (congrArg Prod.snd eq.symm)
        obtain ⟨rfl, rfl, _, ok⟩ := hs
        have hp := congrArg (fun x : ResultCache.Row => x.1.plugin) eq
        simp only [judged_plugin] at hp
        exact .inr ⟨plugin, hp.symm, List.mem_cons_self, ok⟩
      · exact .inl existing
    · exact .inr ⟨p, hp, List.mem_cons_of_mem _ hm, ok⟩

theorem rows_sources (trusted : List (Plugin × Source)) (files : List FileRow)
    (fs : List Run.Placed) (acc : List ResultCache.Row) :
    let names := fun (r : ResultCache.Row) => (r.1.plugin, r.1.repo, r.1.path)
    (rows trusted files fs acc).map names = acc.reverse.map names ++
      trusted.map fun x => (x.1.name, x.2.repo.name, x.2.path) := by
  induction trusted generalizing files fs acc with
  | nil => simp [rows]
  | cons head tail ih =>
    obtain ⟨plugin, src⟩ := head
    simp only [rows, ih, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      judged_plugin, judgeOne_fst_file, List.append_assoc, List.cons_append, List.nil_append]

/-- The flat list preserves plugin and Git source order. -/
def inputs (p : Prepared) : List (Plugin × Source) :=
  (p.base.plugins.zip p.files).flatMap fun (plugin, f) =>
    f.sources.toList.map (plugin, ·)

theorem inputs_mem {p : Prepared} {plugin : Plugin} {s : Source} :
    (plugin, s) ∈ inputs p ↔ ∃ f,
      (plugin, f) ∈ p.base.plugins.zip p.files ∧ s ∈ f.sources := by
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
  let data ← p.finish a (rows (inputs p) g.files g.observations [])
  return assemble data

theorem rescan_independent (a : Args) (g : GraphJson) :
    expected a true g = graphPhases (replayArgs a) := by
  simp [expected]

/-- Check the complete typed value, including order, file outcomes, pin rows,
coverage gaps, chain ids, assumptions and unresolved ids. An origin names a plugin, so two called
plugins of one name are refused. -/
def accepts (g : GraphJson) (r : Report) : Bool :=
  !g.repos.isEmpty && decide (r.plugins.map (·.name)).Nodup && g.observations.all (supported r.plugins) && r.clean && decide (g = GraphJson.ofReport r)

theorem accepts_iff {g : GraphJson} {r : Report} :
    accepts g r ↔ g.repos ≠ [] ∧ (r.plugins.map (·.name)).Nodup ∧ (∀ p ∈ g.observations,
      ∃ pl ∈ r.plugins, p.origin = .extractor pl.name ∧
        ∃ d, declared? pl.types p.obs.type p.obs.names = some d ∧
          p.scope = d.1.scope.within p.role ∧ p.gap = d.1.gap) ∧
      r.clean ∧ g = GraphJson.ofReport r := by
  simp [accepts, List.all_eq_true, supported_iff, and_assoc]

/-- What a report gives the resolver: its observations and what it says that the scan did not read. -/
def scan (g : GraphJson) : Rules.Scan :=
  { placed := g.observations
    skipped := unread g.repos g.plugins g.files g.skipped g.notUtf8Paths g.refused }

/-- In either mode every accepted edge and every unresolved id are exactly what
the proved resolver returns on the admitted observations and on what the report lists as not read, and
the report holds each edge's whole chain. The theorem does not assume the set of supplied marks was
complete. -/
theorem accepts_evidence {g : GraphJson} {data : Gathered} (h : accepts g (assemble data)) :
    g.observations = Run.admit (readingsAll data) ∧
    g.edges = Impl.Rules.edges table (scan g) ∧
    g.unresolved = ((Impl.Rules.resolve table (scan g) .dependency).filter (·.answers.isEmpty)).map
      (·.subject) ∧
    g.evidence.map (·.edge) = g.edges ∧
    Rules.EveryEdgeEvidenced table (readingsAll data) g.observations g.evidence := by
  obtain ⟨_, _, _, _, rfl⟩ := accepts_iff.mp h
  have hs : scan (GraphJson.ofReport (assemble data)) = scanOf data.unread (readingsAll data) := by
    rw [scanOf_eq]
    rfl
  rw [hs]
  exact ⟨build_observations data.unread _, build_edges .., build_unresolved .., build_evidence_edges ..,
    build_evidenced data.unread _⟩

/-- Each observation, a gap or one without an edge included, has a concrete source in the trusted
selection. Its mark passed the types that the model of the selecting plugin declares, and its texts,
its key, its scope and its site are what those types and that source give. The report never supplies
the text used to check a field. -/
theorem supplied_anchored {trusted : List (Plugin × Source)} {g : GraphJson} {data : Gathered}
    (h : accepts g (assemble data)) (hr : data.judged = rows trusted g.files g.observations [])
    (hp : ∀ x ∈ trusted, x.1 ∈ data.plugins) :
    ∀ p ∈ g.observations, ∃ plugin src, (plugin, src) ∈ trusted ∧
      p.repo = src.repo.name ∧ p.rev = src.repo.commit ∧ p.path = src.path ∧
      p.origin = .extractor plugin.name ∧ p.role = src.role ∧ FieldsRead src.text p.obs ∧
      p.ident = ident? plugin.types p.obs ∧ some p.site = site? plugin.types p.obs ∧
      ∃ t sh, declared? plugin.types p.obs.type p.obs.names = some (t, sh) ∧
        p.scope = t.scope.within src.role ∧ p.gap = t.gap := by
  intro p hm
  rw [(accepts_evidence h).1] at hm
  obtain ⟨r, hi, repo, rev, path, origin, role, -, texts, rest⟩ :=
    Run.admit_admitted (readingsAll data) p hm
  obtain ⟨file, src, marks, hj, m, -, rfl⟩ := mem_readingsAll.mp (List.mem_of_getElem? hi)
  rw [hr] at hj
  obtain ⟨plugin, name, selected, -⟩ := (mem_rows hj).resolve_left (List.not_mem_nil)
  have called : pluginNamed data.plugins plugin.name = plugin :=
    pluginNamed_eq (accepts_iff.mp h).2.1 (hp _ selected)
  rw [name] at called
  rw [called] at origin texts rest
  exact ⟨plugin, src, selected, repo, rev, path, origin, role, texts, rest⟩

/-- The premises hold for what the replay branch of `expected` checks: the trusted selection pairs
each source with one of the called plugins. -/
theorem replay_anchored {p : Prepared} {g : GraphJson} {pins : List PinRow}
    (h : accepts g (assemble { p.base with
      judged := rows (inputs p) g.files g.observations [], pins })) :
    ∀ o ∈ g.observations, ∃ plugin src, (plugin, src) ∈ inputs p ∧ plugin ∈ p.base.plugins ∧
      o.repo = src.repo.name ∧ o.rev = src.repo.commit ∧ o.path = src.path ∧
      o.origin = .extractor plugin.name ∧ o.role = src.role ∧ FieldsRead src.text o.obs ∧
      o.ident = ident? plugin.types o.obs ∧ some o.site = site? plugin.types o.obs ∧
      ∃ t sh, declared? plugin.types o.obs.type o.obs.names = some (t, sh) ∧
        o.scope = t.scope.within src.role ∧ o.gap = t.gap := by
  have called : ∀ x ∈ inputs p, x.1 ∈ p.base.plugins := by
    rintro ⟨plugin, src⟩ hx
    obtain ⟨f, hf, -⟩ := inputs_mem.1 hx
    exact (List.of_mem_zip hf).1
  intro o ho
  obtain ⟨plugin, src, hs, rest⟩ := supplied_anchored h rfl called o ho
  exact ⟨plugin, src, hs, called _ hs, rest⟩

/-- Diagnostic glue after a rejection. Never chooses the verdict. -/
def diagnosis (g : GraphJson) (r : Report) : String :=
  if g.repos.isEmpty || g.repos != r.repos then "repository pins differ or are empty"
  else if g.plugins.map (fun p => (p.name, p.digest)) != r.plugins.map (fun p => (p.name, p.digest)) then
    "plugin digests differ"
  else if !decide (r.plugins.map (·.name)).Nodup then "two plugins have one name"
  else if g.plugins != r.plugins then "declared types differ"
  else if g.rules != ruleRows then "the rules differ"
  else if !g.observations.all (supported r.plugins) then
    "an extractor, type, shape or scope that no plugin's model declares"
  else if !r.clean then "incomplete checks, failed files, refused marks or unmatched pins"
  else if g.observations != r.graph.observations then
    "observations differ (check commits, ids, fields, keys, roles, scopes and byte spans)"
  else if g.edges != r.graph.edges then "edges, endpoints or evidence chains differ"
  else if g.unresolved != r.graph.unresolved then "unresolved ids differ"
  else if g.pinned != r.pins || g.pinnedPairs != r.pairs then "designated pins or pairs differ (check --pinned)"
  else if g.excluded != r.excluded then "policy exclusions differ"
  else "file outcomes, reading counts or coverage gaps differ"

end Verify
end MitosRun
