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

/-- Whether `f`, a fact of a file of role `role`, is one that the declared emission `e` gives there:
admission puts a mark's scope through `Scope.within`, so a test's fact has scope `test` although no
model declares it. -/
def stands (role : Role) (f : Fact) (e : Emission) : Bool :=
  e.kind == f.kind && e.identKind == f.ident.kind && e.scope.within role == f.scope

theorem stands_iff {role : Role} {f : Fact} {e : Emission} :
    stands role f e ↔ e.kind = f.kind ∧ e.identKind = f.ident.kind ∧
      e.scope.within role = f.scope := by
  simp [stands, and_assoc]

/-- The mark that a supplied fact stands for in a file of role `role`: its own, in the scope that
the model declares. A fact of no declared emission keeps its scope, and `marksProblem` or the
comparison of the facts refuses it. -/
def markIn (emits : List Emission) (role : Role) (f : Fact) : Run.Mark :=
  match emits.find? (stands role f) with
  | some e => { markOf f with scope := e.scope }
  | none => markOf f

/-- The mark of a fact that a declared emission gives is declared, and admission in the same role
gives the fact's scope back. -/
theorem markIn_declared {emits : List Emission} {role : Role} {f : Fact} {e : Emission}
    (he : e ∈ emits) (h : stands role f e) :
    (markIn emits role f).emission ∈ emits ∧ (markIn emits role f).scope.within role = f.scope := by
  unfold markIn
  cases hf : emits.find? (stands role f) with
  | none => exact absurd h (by simpa using List.find?_eq_none.1 hf e he)
  | some d =>
    obtain ⟨hk, hi, hs⟩ := stands_iff.1 (List.find?_some hf)
    have hd := List.mem_of_find?_eq_some hf
    refine ⟨?_, hs⟩
    have : Run.Mark.emission { markOf f with scope := d.scope } = d := by
      cases d
      simp_all [Run.Mark.emission, markOf]
    exact this ▸ hd

/-- When a model declares one scope for each fact kind and identity kind, `markIn` gives back the
very mark that was admitted, so an honest report replays in every role. A model that declares two
such scopes may lose that in a test or example file, where both become the role's: a report with
both marks at one span is then refused as repeated, although it is honest. A rescan still checks it. -/
theorem markIn_admitted {emits : List Emission} {role : Role} {f : Fact} {m : Run.Mark}
    (he : m.emission ∈ emits)
    (one : ∀ d ∈ emits, d.kind = m.kind → d.identKind = m.identKind → d.scope = m.scope)
    (hk : f.kind = m.kind) (hi : f.ident.kind = m.identKind) (hsp : f.span = m.span)
    (hs : f.scope = m.scope.within role) : markIn emits role f = m := by
  unfold markIn
  cases hf : emits.find? (stands role f) with
  | none =>
    exact absurd (stands_iff.2 ⟨hk.symm, hi.symm, hs.symm⟩) (List.find?_eq_none.1 hf _ he)
  | some d =>
    obtain ⟨dk, di, _⟩ := stands_iff.1 (List.find?_some hf)
    have hd := one d (List.mem_of_find?_eq_some hf) (dk.trans hk) (di.trans hi)
    cases m
    simp_all [markOf]

/-- Whether the model of the plugin that `f` names as its origin declares its emission, in the scope
that the file's role leaves of the declared one. The plugins are the trusted workspace's, never the
report's. -/
def supported (ps : List Plugin) (f : Located) : Bool :=
  ps.any fun p => f.origin == .extractor p.name && p.emits.any (stands f.role f.fact)

theorem supported_iff {ps : List Plugin} {f : Located} :
    supported ps f ↔ ∃ p ∈ ps, f.origin = .extractor p.name ∧
      ∃ e ∈ p.emits, stands f.role f.fact e = true := by
  simp [supported]

/-- Lean's parser rejects duplicate keys. Round-trip the parsed JSON so that the
derived decoder cannot silently default missing fields or discard extra ones. -/
def decode (j : Lean.Json) : Except String GraphJson := do
  let g ← decodeGraphJson j
  if !(Lean.toJson g == j) then throw "missing, extra or invalid graph.json fields"
  return g

theorem decode_exact {j : Lean.Json} {g : GraphJson} (h : decode j = .ok g) :
    g.version = 2 ∧ (Lean.toJson g == j) = true := by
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
No claimed id, origin, key, path, revision or role enters the new readings. -/
def rows : List (Plugin × Source) → List FileRow → List Located → List ResultCache.Row →
    List ResultCache.Row
  | [], _, _, acc => acc.reverse
  | (plugin, src) :: rest, files, fs, acc =>
    let n := match files.head?.map (·.ends) with
      | some (.read n) => min maxMarks n
      | _ => 0
    let marks := (fs.take n).map fun f => markIn plugin.emits src.role f.fact
    let row := judgeOne plugin src ⟨src.work, "ok", marks⟩
    rows rest files.tail (fs.drop n) (row :: acc)

theorem judged_plugin (plugin : Plugin) (src : Source) (r : Ran) :
    (judgeOne plugin src r).1.plugin = plugin.name := by
  unfold judgeOne
  split <;> try split
  all_goals rfl

theorem mem_rows {trusted : List (Plugin × Source)} {files : List FileRow}
    {fs : List Located} {acc : List ResultCache.Row} {file : FileRow} {src : Source}
    {marks : List Run.Mark} (h : (file, some (src, marks)) ∈ rows trusted files fs acc) :
    (file, some (src, marks)) ∈ acc ∨
      ∃ plugin, plugin.name = file.plugin ∧ (plugin, src) ∈ trusted ∧
        marksProblem plugin.emits marks = none := by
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
    (fs : List Located) (acc : List ResultCache.Row) :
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
  let data ← p.finish a (rows (inputs p) g.files g.facts [])
  return assemble data

theorem rescan_independent (a : Args) (g : GraphJson) :
    expected a true g = graphPhases (replayArgs a) := by
  simp [expected]

/-- Check the complete typed value, including order, file outcomes, pin rows,
coverage gaps, chain copies, assumptions and unresolved ids. -/
def accepts (g : GraphJson) (r : Report) : Bool :=
  !g.repos.isEmpty && g.facts.all (supported r.plugins) && r.clean && decide (g = GraphJson.ofReport r)

theorem accepts_iff {g : GraphJson} {r : Report} :
    accepts g r ↔ g.repos ≠ [] ∧ (∀ f ∈ g.facts,
      ∃ p ∈ r.plugins, f.origin = .extractor p.name ∧
        ∃ e ∈ p.emits, stands f.role f.fact e = true) ∧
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

/-- Even an unresolved claim has a concrete source in the trusted selection, and the model of the
plugin that selected it declares its emission, in the scope that the source's role leaves. The report never supplies the text used to
check the key. -/
theorem supplied_anchored {trusted : List (Plugin × Source)} {g : GraphJson} {data : Gathered}
    (h : accepts g (assemble data)) (hr : data.judged = rows trusted g.files g.facts []) :
    ∀ f ∈ g.facts, ∃ plugin src, (plugin, src) ∈ trusted ∧
      f.repo = src.repo.name ∧ f.rev = src.repo.commit ∧ f.path = src.path ∧
      f.origin = .extractor plugin.name ∧ f.role = src.role ∧
      (∃ e ∈ plugin.emits, stands f.role f.fact e = true) ∧
      f.fact.span.text src.text.toList = some f.fact.ident.key.toList := by
  intro f hf
  rw [(accepts_evidence h).1] at hf
  obtain ⟨r, hi, repo, rev, path, origin, role, kind, identKind, _, scope, key⟩ :=
    Run.admit_admitted (readingsAll data) f hf
  obtain ⟨file, src, marks, hm, m, mem, rfl⟩ :=
    mem_readingsAll.mp (List.mem_of_getElem? hi)
  rw [hr] at hm
  obtain ⟨plugin, name, selected, ok⟩ := (mem_rows hm).resolve_left (List.not_mem_nil)
  have declared := (marksProblem_eq_none_iff.mp ok).2.2.1 m mem
  refine ⟨plugin, src, selected, repo, rev, path, name ▸ origin, role, ⟨m.emission, declared, ?_⟩,
    key⟩
  rw [stands_iff]
  exact ⟨kind.symm, identKind.symm, by rw [role]; exact scope.symm⟩

/-- Diagnostic glue after a rejection. Never chooses the verdict. -/
def diagnosis (g : GraphJson) (r : Report) : String :=
  if g.repos.isEmpty || g.repos != r.repos then "repository pins differ or are empty"
  else if g.plugins != r.plugins.map (fun p => (p.name, p.digest)) then "plugin digests differ"
  else if !g.facts.all (supported r.plugins) then
    "an extractor, identity kind, fact kind or scope that no plugin's model declares"
  else if !r.clean then "incomplete checks, failed files, refused marks or unmatched pins"
  else if g.facts != r.graph.facts then "facts differ (check commits, ids, keys, roles, scopes and byte spans)"
  else if g.edges != r.graph.evidence then "edges, endpoints or evidence chains differ"
  else if g.unresolved != r.graph.unresolved then "unresolved ids differ"
  else if g.pinned != r.pins || g.pinnedPairs != r.pairs then "designated pins or pairs differ (check --pinned)"
  else if g.excluded != r.excluded then "policy exclusions differ"
  else "file outcomes, reading counts or coverage gaps differ"

end Verify
end MitosRun
