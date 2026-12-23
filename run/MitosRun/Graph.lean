module

public import Mitos.Proofs.Run
public import MitosRun.ResolveIndexed
public import MitosRun.Admit
public import MitosRun.GraphFast
public import Mathlib.Data.List.Dedup
public import MitosRun.Extract
meta import Lean.Util.CollectAxioms

@[expose] public section

/-!
`run/MitosRun/Graph.lean`: the readings, the one call of `Run.admit` (by byte position,
`MitosRun.admitSplit`), the facts that `Run.view` makes of the admitted observations for the one call
of `Impl.resolve`, the graph with its chains (by lookup, `MitosRun.graphFast`), the pinned pairs and
the run's outcome. Importing `MitosRun.ResolveIndexed` makes the compiled call
`Impl.resolveIndexed` (its `@[csimp]` theorem).
-/

namespace MitosRun

open Mitos

/- The `@[csimp]` swap that this module imports changes what the compiled `Impl.resolve` runs. `lake
check` replays only the comparator's solution, and the module is outside `core/` (a mutant of
`resolve` must break the spec's theorems, not this one, #1184), so its axioms are checked here: a
`sorry` in `resolve_eq_resolveIndexed` fails this build. -/
open Lean Elab Command in
run_cmd do
  let axs ← liftCoreM (collectAxioms ``Mitos.Impl.resolve_eq_resolveIndexed)
  let other := axs.filter fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a
  unless other.isEmpty do
    throwError "Mitos.Impl.resolve_eq_resolveIndexed depends on {other.toList}"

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

/-! ## The graph -/

/-- How the present resolver reads each type (`Run.view`), until #1311 lets it read observations. The
rows are trusted and written here: no plugin and no report supplies one. An import is matched as a
Go module, as a package path that equals a module path was before the types. -/
def viewRows : List Run.ViewRow :=
  [⟨"go.module", .provides, "go-module"⟩, ⟨"go.requirement", .requires, "go-module"⟩,
   ⟨"go.import", .requires, "go-module"⟩, ⟨"go.env-read", .requires, "env"⟩,
   ⟨"gha.uses", .requires, "gha-uses"⟩, ⟨"toy.requirement", .requires, "toy"⟩]

/-- No type has two rows, so the order of the rows does not matter. -/
theorem viewRows_nodup : (viewRows.map (·.type)).Nodup := by decide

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

structure Graph where
  observations : List Run.Placed
  facts : List Located
  refused : List RefusedRow
  evidence : List Run.Evidence
  unresolved : List Nat

/-- One pass of `admitSplit`, which reads each span by byte position, gives the observations and the
refused readings. The view stands between it and one call of `Impl.resolve`, whose result gives both
the edges, through `Run.graph`, and the unresolved requirements. -/
def build (rs : List Run.Reading) : Graph :=
  let (ps, bad) := admitSplit rs
  let fs := ps.filterMap (Run.view viewRows)
  let res := Impl.resolve fs
  { observations := ps, facts := fs, refused := bad.map fun (r, i) => rowOf r i,
    evidence := graphFast (fun _ => res) fs,
    unresolved := res.unresolved }

theorem build_observations (rs : List Run.Reading) : (build rs).observations = Run.admit rs :=
  admitSplit_placed rs

theorem build_facts (rs : List Run.Reading) : (build rs).facts = Run.facts viewRows rs := by
  show (admitSplit rs).1.filterMap _ = _
  rw [admitSplit_placed]
  rfl

/-- graph.json's refused rows are those of the positions `refusedIds` lists, as `refusedRow`
reads them by position. -/
theorem build_refused_eq (rs : List Run.Reading) :
    (build rs).refused = (refusedIds rs).filterMap (refusedRow rs) := by
  show (admitSplit rs).2.map (fun (r, i) => rowOf r i) = _
  rw [admitSplit_refused, refusedIds, List.filterMap_map, ← List.filterMap_eq_map]
  refine List.filterMap_congr rfl fun x hx => ?_
  obtain ⟨r, i⟩ := x
  have := List.mk_mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 hx).1
  simp [refusedRow, this]

/-- graph.json's refused readings are the positions `admit` left out, each once. -/
theorem build_refused (rs : List Run.Reading) :
    (build rs).refused.map (·.id) = refusedIds rs := by
  rw [build_refused_eq]
  have h : ∀ i ∈ refusedIds rs, (refusedRow rs i).map (·.id) = some i := by
    intro i hi
    have := (mem_refusedIds.1 hi).1
    simp [refusedRow, rowOf, List.getElem?_eq_getElem this]
  rw [List.map_filterMap]
  conv_rhs => rw [← List.filterMap_some (l := refusedIds rs)]
  exact List.filterMap_congr rfl h

/-- The graph is `Run.graph Impl.resolve (Run.facts viewRows rs)`, so the spec's statements apply to
it. -/
theorem build_evidence (rs : List Run.Reading) :
    (build rs).evidence = Run.graph Impl.resolve (Run.facts viewRows rs) := by
  rw [← build_facts]
  exact graphFast_eq _ _

theorem build_evidenced (rs : List Run.Reading) :
    Run.EveryEdgeEvidenced viewRows rs (build rs).facts (build rs).evidence := by
  rw [build_facts, build_evidence]
  exact Proofs.graph_evidenced_impl viewRows rs

theorem build_edges (rs : List Run.Reading) :
    (build rs).evidence.map (·.edge) = (Impl.resolve (Run.facts viewRows rs)).edges := by
  rw [build_evidence]
  exact Proofs.graph_keeps_edges_impl viewRows rs

theorem build_unresolved (rs : List Run.Reading) :
    (build rs).unresolved = (Impl.resolve (Run.facts viewRows rs)).unresolved := by
  rw [← build_facts]
  rfl

/-! ## Pinned pairs -/

/-- A fact that sits in a pinned file. -/
def pinnedFact (pins : List Pinned) (l : Located) : Bool :=
  pins.any fun p => p.repo.name == l.repo && p.path == l.path

/-- The repository pairs of the edges whose requirement and provision both sit in pinned files:
exit criterion 3's count. Each pair once. -/
def pinnedPairs (pins : List Pinned) (ev : List Run.Evidence) : List (String × String) :=
  ((ev.filter fun x => pinnedFact pins x.chain.requirement && pinnedFact pins x.chain.provision).map
    fun x => (x.edge.requiringRepo, x.edge.providingRepo)).dedup

theorem mem_pinnedPairs {pins : List Pinned} {ev : List Run.Evidence} {p : String × String} :
    p ∈ pinnedPairs pins ev ↔ ∃ x ∈ ev, pinnedFact pins x.chain.requirement = true ∧
      pinnedFact pins x.chain.provision = true ∧ (x.edge.requiringRepo, x.edge.providingRepo) = p := by
  simp only [pinnedPairs, List.mem_dedup, List.mem_map, List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩; exact ⟨x, hx, h1, h2, rfl⟩
  · rintro ⟨x, hx, h1, h2, rfl⟩; exact ⟨x, ⟨hx, h1, h2⟩, rfl⟩

theorem nodup_pinnedPairs (pins : List Pinned) (ev : List Run.Evidence) :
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

def FileEnd.isRead : FileEnd → Bool
  | .read _ => true
  | _ => false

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

/-- The report of a run, from what the phases gathered. -/
def assemble (g : Gathered) : Report :=
  let gr := build (readingsAll g)
  { repos := g.repos, plugins := g.plugins, files := g.judged.map (·.1), skipped := g.skipped,
    excluded := g.excluded, notUtf8Paths := g.notUtf8Paths, readings := (readingsAll g).length, graph := gr,
    pins := g.pins, pairs := pinnedPairs g.pinned gr.evidence, expected := g.expected }

theorem assemble_graph (g : Gathered) : (assemble g).graph = build (readingsAll g) := rfl

theorem assemble_files (g : Gathered) : (assemble g).files = g.judged.map (·.1) := rfl

theorem assemble_excluded (g : Gathered) : (assemble g).excluded = g.excluded := rfl

theorem assemble_readings (g : Gathered) : (assemble g).readings = (readingsAll g).length := rfl

theorem assemble_pairs (g : Gathered) :
    (assemble g).pairs = pinnedPairs g.pinned (assemble g).graph.evidence := rfl

theorem assemble_clean_iff {g : Gathered} :
    (assemble g).clean = true ↔ g.plugins ≠ [] ∧
      (∀ fr ∈ g.judged.map (·.1), ∃ n, fr.ends = .read n) ∧
      (build (readingsAll g)).refused = [] ∧ (∀ p ∈ g.pins, p.same = true) ∧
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
