module

public import Mitos.Core.Spec.Rules.Go
public import Mitos.Proofs.Rules
public import MitosRun.Admit
public import MitosRun.Evidence
public import Mathlib.Data.List.Dedup
public import MitosRun.Extract

@[expose] public section

/-!
`run/MitosRun/Graph.lean`: the readings, the one call of `Run.admit` (by byte position,
`MitosRun.admitSplit`), what the scan did not read (`unread`), the one call of `Impl.Rules.resolve` with
the rules of `Rules.Go.table`, the edges and their chains (`MitosRun.evidence`), the pinned pairs and the
run's outcome.
-/

namespace MitosRun

open Mitos

/-! ## Readings -/

/-- A selected input, with its repository row, tree path, text, numbered work path and role.
The work file is written only when needed by `extract run`, which echoes that path. -/
structure Source where
  repo : Repo
  path : String
  text : String
  work : String
  /-- The role that the plugin's model gives the path, so two plugins may differ on one file. -/
  role : Role

/-- The reading of one mark: the repository, commit, path, text and role are the runner's, the origin
and the types are those of the plugin the runner called, and only the mark is the worker's. A source
holds no types, so no input can be read by the declaration of another plugin. -/
def reading (plugin : Plugin) (f : Source) (m : Run.Mark) : Run.Reading :=
  { repo := f.repo.name, rev := f.repo.commit, path := f.path, text := f.text,
    origin := .extractor plugin.name, role := f.role, types := plugin.types, mark := m }

/-- The readings of one plugin's files, in file order and then in the worker's order. -/
def readingsOf (plugin : Plugin) (fs : List (Source × List Run.Mark)) : List Run.Reading :=
  fs.flatMap fun (f, ms) => ms.map (reading plugin f)

theorem mem_readingsOf {plugin : Plugin} {fs : List (Source × List Run.Mark)} {r : Run.Reading} :
    r ∈ readingsOf plugin fs ↔ ∃ f ms, (f, ms) ∈ fs ∧ ∃ m ∈ ms, r = reading plugin f m := by
  simp only [readingsOf, List.mem_flatMap, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨f, ms, hf, m, hm, rfl⟩; exact ⟨f, ms, hf, m, hm, rfl⟩
  · rintro ⟨f, ms, hf, m, hm, rfl⟩; exact ⟨f, ms, hf, m, hm, rfl⟩

/-- The runner refuses no duplicated reading because it builds none: one plugin's files are each
one (repository, path), and each file's marks passed `marksProblem` (`Nodup`). -/
theorem nodup_readingsOf {plugin : Plugin} {fs : List (Source × List Run.Mark)}
    (hf : (fs.map fun x => (x.1.repo.name, x.1.path)).Nodup) (hm : ∀ x ∈ fs, x.2.Nodup) :
    (readingsOf plugin fs).Nodup := by
  unfold readingsOf
  rw [List.nodup_flatMap]
  refine ⟨fun x hx => (hm x hx).map fun a b h => congrArg Run.Reading.mark h, ?_⟩
  refine (List.pairwise_map.1 hf).imp fun {a b} hab => ?_
  intro r hra hrb
  simp only [List.mem_map] at hra hrb
  obtain ⟨m, -, rfl⟩ := hra
  obtain ⟨m', -, h⟩ := hrb
  apply hab
  have h1 := congrArg Run.Reading.repo h
  have h2 := congrArg Run.Reading.path h
  simp only [reading] at h1 h2
  rw [h1, h2]

/-! ## Rules and refused readings -/

/-- The rules of the product. They are trusted and written in the spec: no plugin and no report
supplies one. -/
abbrev table : Rules.Table := Rules.Go.table

/-- What a report says of a rule: its name, and the types that each of its steps takes. -/
structure RuleRow where
  name  : String
  param : List String
  steps : List (List String)
  deriving DecidableEq, Repr

def ruleRows : List RuleRow :=
  (table.rules .dependency).map fun r => ⟨r.name, r.param, r.steps.map (·.types)⟩

/-- The positions of the readings that admission refuses. -/
def refusedIds (rs : List Run.Reading) : List Nat :=
  (rs.zipIdx.filter fun x => !decide x.1.Admissible).map (·.2)

theorem mem_refusedIds {rs : List Run.Reading} {i : Nat} :
    i ∈ refusedIds rs ↔ i < rs.length ∧ i ∉ (Run.admit rs).map (·.id) := by
  have key : ∀ (p : Run.Reading × Nat → Bool),
      i ∈ (rs.zipIdx.filter p).map (·.2) ↔ ∃ r, rs[i]? = some r ∧ p (r, i) = true := by
    intro p
    simp only [List.mem_map, List.mem_filter, Prod.exists]
    constructor
    · rintro ⟨r, j, ⟨hm, hp⟩, rfl⟩
      exact ⟨r, List.mk_mem_zipIdx_iff_getElem?.1 hm, hp⟩
    · rintro ⟨r, hr, hp⟩
      exact ⟨r, i, ⟨List.mk_mem_zipIdx_iff_getElem?.2 hr, hp⟩, rfl⟩
  rw [refusedIds, Run.admit_accounts, key, key]
  constructor
  · rintro ⟨r, hr, hn⟩
    refine ⟨(List.getElem?_eq_some_iff.1 hr).1, ?_⟩
    rintro ⟨r', hr', hs⟩
    rw [hr] at hr'
    cases hr'
    simp_all
  · rintro ⟨hi, hn⟩
    refine ⟨rs[i], List.getElem?_eq_getElem hi, ?_⟩
    by_contra hc
    exact hn ⟨rs[i], List.getElem?_eq_getElem hi, by simpa using hc⟩

/-- A reading that `Run.admit` refused, as graph.json lists it: its position and all of it but
its text. -/
structure RefusedRow where
  id : Nat
  repo : String
  rev : String
  path : String
  origin : Assumption
  mark : Run.Mark
  deriving DecidableEq, Repr

/-- The refused row of the reading `r` at position `i`. -/
def rowOf (r : Run.Reading) (i : Nat) : RefusedRow :=
  { id := i, repo := r.repo, rev := r.rev, path := r.path, origin := r.origin, mark := r.mark }

def refusedRow (rs : List Run.Reading) (i : Nat) : Option RefusedRow :=
  rs[i]?.map fun r => rowOf r i

/-! ## What the scan did not read -/

/-- How one selected file ended for one plugin. -/
inductive FileEnd where
  /-- The worker ended ok and its marks passed: this many readings. -/
  | read (readings : Nat)
  /-- `extract run` gave this status, not ok, and no marks. -/
  | ended (status : String)
  /-- The worker ended ok and its marks were refused. -/
  | refused (p : MarksProblem)
  deriving DecidableEq, Repr

/-- Why a path was not given to a plugin's worker. -/
inductive Skip where
  /-- The path holds a tab or a newline, so `extract select` was not asked about it. -/
  | unaskable
  /-- The model reads the path, and it is a symbolic link. -/
  | link
  /-- The model reads the path, and it is a submodule. -/
  | submodule
  /-- The model reads the path, and its bytes are not UTF-8, so no `String` holds them. -/
  | notUtf8
  /-- The model reads the path, and its blob is over `maxBlobBytes`: admitting costs
  O(marks × file size). -/
  | tooLarge
  deriving DecidableEq, Repr

structure FileRow where
  plugin : String
  repo : String
  path : String
  ends : FileEnd
  deriving DecidableEq, Repr

structure SkipRow where
  /-- `none` for `unaskable`, which no plugin was asked about. -/
  plugin : Option String
  repo : String
  path : String
  why : Skip
  deriving DecidableEq, Repr

/-- A path whose name `plugin`'s model reads and whose file its policy leaves out. The policy says
so, so it is no gap in the coverage, and it is listed apart from `SkipRow`. -/
structure ExcludedRow where
  plugin : String
  repo : String
  path : String
  why : Exclusion
  deriving DecidableEq, Repr

def FileEnd.isRead : FileEnd → Bool
  | .read _ => true
  | _ => false

/-- The types that a plugin of that name could have found. A plugin that was not called is not known, so
it could have found any. -/
def typesOf (ps : List Plugin) (name : String) : Option (List String) :=
  (ps.find? (·.name == name)).map (·.types.map (·.name))

/-- Every file that the scan did not read, for the rules: a skipped path, a file whose worker failed or
whose marks were refused, one with a mark that admission refused, and, while some path is not UTF-8, all
of each repository, since the count does not say where it is. A file that the policy leaves out is no
gap. -/
def unread (repos : List Repo) (plugins : List Plugin) (files : List FileRow) (skipped : List SkipRow)
    (notUtf8Paths : Nat) (refused : List RefusedRow) : List Rules.Skip :=
  skipped.map (fun k => ⟨k.repo, some k.path, k.plugin.bind (typesOf plugins)⟩) ++
  (files.filter (!·.ends.isRead)).map (fun f => ⟨f.repo, some f.path, typesOf plugins f.plugin⟩) ++
  refused.map (fun r => ⟨r.repo, some r.path,
    match r.origin with | .extractor n => typesOf plugins n | _ => none⟩) ++
  if notUtf8Paths = 0 then [] else repos.map fun r => ⟨r.name, none, none⟩

theorem mem_unread {repos : List Repo} {plugins : List Plugin} {files : List FileRow}
    {skipped : List SkipRow} {n : Nat} {refused : List RefusedRow} {k : Rules.Skip} :
    k ∈ unread repos plugins files skipped n refused ↔
      (∃ r ∈ skipped, k = ⟨r.repo, some r.path, r.plugin.bind (typesOf plugins)⟩) ∨
      (∃ f ∈ files, f.ends.isRead = false ∧ k = ⟨f.repo, some f.path, typesOf plugins f.plugin⟩) ∨
      (∃ r ∈ refused, k = ⟨r.repo, some r.path,
        match r.origin with | .extractor n => typesOf plugins n | _ => none⟩) ∨
      (n ≠ 0 ∧ ∃ r ∈ repos, k = ⟨r.name, none, none⟩) := by
  by_cases h : n = 0 <;>
    simp [unread, h, List.mem_append, and_assoc, eq_comm (a := k)]

/-! ## The graph -/

structure Graph where
  observations : List Run.Placed
  refused : List RefusedRow
  edges : List Rules.Edge
  /-- The observations that a rule could answer for and none does. -/
  unresolved : List Nat

def Graph.evidence (g : Graph) : List Rules.Evidence := MitosRun.evidence g.observations g.edges

/-- One pass of `admitSplit`, which reads each span by byte position, gives the observations and the
refused readings. One call of `Impl.Rules.resolve` gives both the edges and the unresolved
observations. `skips` says what the scan did not read, once the refused readings are known. -/
def build (skips : List RefusedRow → List Rules.Skip) (rs : List Run.Reading) : Graph :=
  let (ps, bad) := admitSplit rs
  let refused := bad.map fun (r, i) => rowOf r i
  let S : Rules.Scan := { placed := ps, skipped := skips refused }
  let found := Impl.Rules.resolve table S .dependency
  { observations := ps, refused, edges := Impl.Rules.edgesOf S found
    unresolved := (found.filter (·.answers.isEmpty)).map (·.subject) }

section
variable (skips : List RefusedRow → List Rules.Skip) (rs : List Run.Reading)

theorem build_observations : (build skips rs).observations = Run.admit rs :=
  admitSplit_placed rs

/-- graph.json's refused rows are those of the positions `refusedIds` lists, as `refusedRow`
reads them by position. -/
theorem build_refused_eq :
    (build skips rs).refused = (refusedIds rs).filterMap (refusedRow rs) := by
  show (admitSplit rs).2.map (fun (r, i) => rowOf r i) = _
  rw [admitSplit_refused, refusedIds, List.filterMap_map, ← List.filterMap_eq_map]
  refine List.filterMap_congr rfl fun x hx => ?_
  obtain ⟨r, i⟩ := x
  have := List.mk_mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 hx).1
  simp [refusedRow, this]

/-- graph.json's refused readings are the positions `admit` left out, each once. -/
theorem build_refused : (build skips rs).refused.map (·.id) = refusedIds rs := by
  rw [build_refused_eq]
  have h : ∀ i ∈ refusedIds rs, (refusedRow rs i).map (·.id) = some i := by
    intro i hi
    have := (mem_refusedIds.1 hi).1
    simp [refusedRow, rowOf, List.getElem?_eq_getElem this]
  rw [List.map_filterMap]
  conv_rhs => rw [← List.filterMap_some (l := refusedIds rs)]
  exact List.filterMap_congr rfl h

/-- What the resolver was given: the admitted observations and what the scan did not read. -/
def scanOf : Rules.Scan :=
  { placed := Run.admit rs, skipped := skips ((refusedIds rs).filterMap (refusedRow rs)) }

theorem scanOf_wellFormed : (scanOf skips rs).WellFormed := Run.admit_ids_nodup rs

theorem scanOf_eq : scanOf skips rs =
    { placed := (build skips rs).observations, skipped := skips (build skips rs).refused } := by
  rw [build_observations, build_refused_eq, scanOf]

/-- The edges are those of the proved resolver, so the spec's statements apply to them. -/
theorem build_edges : (build skips rs).edges = Impl.Rules.edges table (scanOf skips rs) := by
  rw [scanOf_eq]
  rfl

theorem build_unresolved : (build skips rs).unresolved =
    ((Impl.Rules.resolve table (scanOf skips rs) .dependency).filter (·.answers.isEmpty)).map
      (·.subject) := by
  rw [scanOf_eq]
  rfl

/-- The unresolved ids are those of the observations that the table asks about and no chain answers. -/
theorem mem_build_unresolved {i : Nat} : i ∈ (build skips rs).unresolved ↔
    ∃ s ∈ Run.admit rs, s.id = i ∧ table.asks .dependency s = true ∧
      Rules.derivations table (Run.admit rs) .dependency s = [] := by
  have h := Proofs.rules_correct.unresolvedExact table (scanOf skips rs) .dependency
    Rules.Go.table_ok (scanOf_wellFormed skips rs) i
  rw [build_unresolved]
  refine Iff.trans ?_ h
  simp only [List.mem_map, List.mem_filter, List.isEmpty_iff]
  exact ⟨fun ⟨f, ⟨hf, ha⟩, hs⟩ => ⟨f, hf, hs, ha⟩, fun ⟨f, hf, hs, ha⟩ => ⟨f, ⟨hf, ha⟩, hs⟩⟩

theorem build_evidence : (build skips rs).evidence =
    Rules.evidence (Run.admit rs) (Impl.Rules.edges table (scanOf skips rs)) := by
  rw [Graph.evidence, evidence_eq, build_edges, build_observations]

theorem build_evidenced :
    Rules.EveryEdgeEvidenced table rs (build skips rs).observations (build skips rs).evidence := by
  rw [build_observations, build_evidence]
  exact Proofs.rules_correct.evidenced Rules.Go.table_ok (scanOf_wellFormed skips rs)
    (Run.admit_admitted rs)

/-- No edge is without its chain. -/
theorem build_evidence_edges :
    (build skips rs).evidence.map (·.edge) = (build skips rs).edges := by
  rw [build_evidence, build_edges]
  exact Proofs.rules_correct.evidence_edges Rules.Go.table_ok (scanOf_wellFormed skips rs)

/-- A report's reader finds each edge's chain whole and the edge what its chain says. -/
theorem build_coherent : coherent (build skips rs).observations (build skips rs).edges = true := by
  refine coherent_iff.2 fun e he => ?_
  rw [build_edges] at he
  rw [build_observations]
  obtain ⟨c, hc, -, hs⟩ := Proofs.rules_correct.edge_derived Rules.Go.table_ok
    (scanOf_wellFormed skips rs) he
  exact ⟨c, hc, hs⟩

end

/-! ## Pinned pairs -/

/-- An observation in a pinned file. -/
def isPinned (pins : List Pinned) (o : Run.Placed) : Bool :=
  pins.any fun p => p.repo.name == o.repo && p.path == o.path

/-- Both ends of an edge's chain pass `k`. -/
def bothEnds (k : Run.Placed → Bool) (x : Rules.Evidence) : Bool :=
  x.chain.head?.any k && x.chain.getLast?.any k

theorem bothEnds_iff {k : Run.Placed → Bool} {x : Rules.Evidence} : bothEnds k x = true ↔
    (∃ r ∈ x.chain.head?, k r = true) ∧ ∃ p ∈ x.chain.getLast?, k p = true := by
  simp [bothEnds, Option.any_eq_true]

/-- The repository pairs of the edges whose requirement and provision both sit in pinned files:
exit criterion 3's count. Each pair once. -/
def pinnedPairs (pins : List Pinned) (ev : List Rules.Evidence) : List (String × String) :=
  ((ev.filter (bothEnds (isPinned pins))).map
    fun x => (x.edge.requiringRepo, x.edge.providingRepo)).dedup

theorem mem_pinnedPairs {pins : List Pinned} {ev : List Rules.Evidence} {p : String × String} :
    p ∈ pinnedPairs pins ev ↔ ∃ x ∈ ev, bothEnds (isPinned pins) x = true ∧
      (x.edge.requiringRepo, x.edge.providingRepo) = p := by
  simp only [pinnedPairs, List.mem_dedup, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩; exact ⟨x, hx, h, rfl⟩
  · rintro ⟨x, hx, h, rfl⟩; exact ⟨x, ⟨hx, h⟩, rfl⟩

theorem nodup_pinnedPairs (pins : List Pinned) (ev : List Rules.Evidence) :
    (pinnedPairs pins ev).Nodup := List.nodup_dedup _

/-- The pairs `want` lists that `got` lacks, and the pairs `got` has that `want` does not list. -/
def pairsDiff (want got : List (String × String)) :
    List (String × String) × List (String × String) :=
  (want.filter (· ∉ got), got.filter (· ∉ want))

theorem pairsDiff_eq_nil_iff {want got : List (String × String)} :
    pairsDiff want got = ([], []) ↔ ∀ p, p ∈ want ↔ p ∈ got := by
  simp only [pairsDiff, Prod.mk.injEq, List.filter_eq_nil_iff, decide_eq_true_eq, not_not]
  exact ⟨fun ⟨h1, h2⟩ p => ⟨h1 p, h2 p⟩, fun h => ⟨fun p => (h p).1, fun p => (h p).2⟩⟩

/-! ## The run's outcome -/

/-- A pinned file and whether the blob at its path, at its repository's commit, is byte for byte
its corpus case. -/
structure PinRow where
  case : String
  repo : String
  path : String
  same : Bool
  deriving DecidableEq, Repr

/-- The most bytes of a blob the runner reads. -/
def maxBlobBytes : Nat := 1024 * 1024

structure Report where
  repos : List Repo
  /-- Each plugin the run called. -/
  plugins : List Plugin
  files : List FileRow
  skipped : List SkipRow
  excluded : List ExcludedRow
  notUtf8Paths : Nat
  readings : Nat
  graph : Graph
  pins : List PinRow
  pairs : List (String × String)
  /-- `--expect`'s pairs, when it was given. -/
  expected : Option (List (String × String))

/-- A clean run: at least one plugin was called, every selected file was read, every reading
admitted, every pinned file equal to its case, and the pinned pairs the expected ones. Skipped
paths do not make a run unclean. -/
def Report.clean (r : Report) : Bool :=
  !r.plugins.isEmpty && r.files.all (·.ends.isRead) && r.graph.refused.isEmpty &&
    r.pins.all (·.same) &&
    match r.expected with
    | none => true
    | some want => pairsDiff want r.pairs == ([], [])

theorem Report.clean_iff {r : Report} :
    r.clean = true ↔ r.plugins ≠ [] ∧ (∀ f ∈ r.files, ∃ n, f.ends = .read n) ∧
      r.graph.refused = [] ∧
      (∀ p ∈ r.pins, p.same = true) ∧
      ∀ want, r.expected = some want → ∀ p, p ∈ want ↔ p ∈ r.pairs := by
  have hf : r.files.all (·.ends.isRead) = true ↔ ∀ f ∈ r.files, ∃ n, f.ends = .read n := by
    simp only [List.all_eq_true]
    refine forall₂_congr fun f _ => ?_
    cases f.ends <;> simp [FileEnd.isRead]
  have he : (match r.expected with
      | none => true
      | some want => pairsDiff want r.pairs == ([], [])) = true ↔
      ∀ want, r.expected = some want → ∀ p, p ∈ want ↔ p ∈ r.pairs := by
    cases r.expected with
    | none => simp
    | some want =>
      simp only [beq_iff_eq, Option.some.injEq, forall_eq', pairsDiff_eq_nil_iff]
  simp only [Report.clean, Bool.and_eq_true, Bool.not_eq_true', hf, he, List.isEmpty_iff,
    List.all_eq_true, and_assoc, ne_eq]
  simp

/-- Everything the IO phases of a run produce, and nothing derived from it: `graphPhases` is
`gather` (IO) and then `assemble` (pure). -/
structure Gathered where
  repos : List Repo
  plugins : List Plugin
  /-- One row per selected input, in run order (plugins, repositories, paths), with the
  file and its marks when the worker ended ok and the marks passed. -/
  judged : List (FileRow × Option (Source × List Run.Mark))
  skipped : List SkipRow
  excluded : List ExcludedRow
  notUtf8Paths : Nat
  pins : List PinRow
  expected : Option (List (String × String))
  pinned : List Pinned

/-- The called plugin of that name. A name that no called plugin has declares nothing, so admission
refuses each of its marks and the run is not clean. -/
def pluginNamed (ps : List Plugin) (name : String) : Plugin :=
  (ps.find? (·.name == name)).getD ⟨name, "", []⟩

theorem pluginNamed_eq {ps : List Plugin} {p : Plugin} (hn : (ps.map (·.name)).Nodup) (hp : p ∈ ps) :
    pluginNamed ps p.name = p := by
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hp with rfl | h
    · simp [pluginNamed]
    · have ne : q.name ≠ p.name := fun e => hn.1 (e ▸ List.mem_map_of_mem h)
      have := ih hn.2 h
      simpa [pluginNamed, List.find?_cons, ne] using this

/-- The readings of the files whose marks passed, in the order of `judged`, each file's marks in
the worker's order, read by the types of the plugin that its row names. -/
def readingsAll (g : Gathered) : List Run.Reading :=
  g.judged.flatMap fun (fr, k) =>
    match k with
    | some (src, ms) => ms.map (reading (pluginNamed g.plugins fr.plugin) src)
    | none => []

theorem mem_readingsAll {g : Gathered} {r : Run.Reading} :
    r ∈ readingsAll g ↔ ∃ fr src ms, (fr, some (src, ms)) ∈ g.judged ∧
      ∃ m ∈ ms, r = reading (pluginNamed g.plugins fr.plugin) src m := by
  simp only [readingsAll, List.mem_flatMap, Prod.exists]
  constructor
  · rintro ⟨fr, k, hk, hr⟩
    cases k with
    | none => simp at hr
    | some x =>
      obtain ⟨src, ms⟩ := x
      simp only [List.mem_map] at hr
      obtain ⟨m, hm, rfl⟩ := hr
      exact ⟨fr, src, ms, hk, m, hm, rfl⟩
  · rintro ⟨fr, src, ms, hk, m, hm, rfl⟩
    exact ⟨fr, some (src, ms), hk, List.mem_map.2 ⟨m, hm, rfl⟩⟩

/-- What the phases did not read, once the refused readings are known. -/
def Gathered.unread (g : Gathered) : List RefusedRow → List Rules.Skip :=
  MitosRun.unread g.repos g.plugins (g.judged.map (·.1)) g.skipped g.notUtf8Paths

/-- The report of a run, from what the phases gathered. -/
def assemble (g : Gathered) : Report :=
  let gr := build g.unread (readingsAll g)
  { repos := g.repos, plugins := g.plugins, files := g.judged.map (·.1), skipped := g.skipped,
    excluded := g.excluded, notUtf8Paths := g.notUtf8Paths, readings := (readingsAll g).length, graph := gr,
    pins := g.pins, pairs := pinnedPairs g.pinned gr.evidence, expected := g.expected }

theorem assemble_graph (g : Gathered) : (assemble g).graph = build g.unread (readingsAll g) := rfl

theorem assemble_files (g : Gathered) : (assemble g).files = g.judged.map (·.1) := rfl

theorem assemble_excluded (g : Gathered) : (assemble g).excluded = g.excluded := rfl

theorem assemble_readings (g : Gathered) : (assemble g).readings = (readingsAll g).length := rfl

theorem assemble_pairs (g : Gathered) :
    (assemble g).pairs = pinnedPairs g.pinned (assemble g).graph.evidence := rfl

theorem assemble_clean_iff {g : Gathered} :
    (assemble g).clean = true ↔ g.plugins ≠ [] ∧
      (∀ fr ∈ g.judged.map (·.1), ∃ n, fr.ends = .read n) ∧
      (build g.unread (readingsAll g)).refused = [] ∧ (∀ p ∈ g.pins, p.same = true) ∧
      ∀ want, g.expected = some want → ∀ p, p ∈ want ↔ p ∈ (assemble g).pairs := by
  rw [Report.clean_iff]
  rfl

inductive Outcome where
  /-- Nothing was written: a bad argument or table, a fetch or a listing that failed, or a call
  of `extract` that exited 2, such as for a plugin whose inputs changed during the run. -/
  | aborted (why : String)
  | finished (r : Report)

def Outcome.exitCode : Outcome → UInt32
  | .aborted _ => 2
  | .finished r => if r.clean then 0 else 1

theorem Outcome.exitCode_eq_zero_iff {o : Outcome} :
    o.exitCode = 0 ↔ ∃ r, o = .finished r ∧ r.clean = true := by
  cases o with
  | aborted w => simp [Outcome.exitCode]
  | finished r => by_cases h : r.clean <;> simp [Outcome.exitCode, h]

theorem Outcome.exitCode_eq_two_iff {o : Outcome} :
    o.exitCode = 2 ↔ ∃ why, o = .aborted why := by
  cases o with
  | aborted w => simp [Outcome.exitCode]
  | finished r => by_cases h : r.clean <;> simp [Outcome.exitCode, h]

end MitosRun
