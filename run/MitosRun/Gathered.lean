module

public import Mitos.Core.Snapshot.Scan
public import Mitos.Proofs.Snapshot
public import MitosRun.Admit
public import MitosRun.Extract

@[expose] public section

/-!
`run/MitosRun/Gathered.lean`: what the phases of a scan gathered, and the snapshot of it. A row says
how one file ended for one plugin, and `Gathered.snapshot` numbers the marks that were read. The rules
get their scan from the snapshot alone (`Mitos.Snapshot.scan`), so two theorems tie the two ends:
`snapshot_placed` says that it holds exactly what `Run.admit` admits of the readings, and `run_ok` that
the snapshot of a run is well formed.
-/

namespace MitosRun

open Mitos

/-! ## Readings -/

/-- A selected input, with its repository row, tree path, text, numbered work path, role and Git blob.
The work file is written only when needed by `extract run`, which echoes that path. -/
structure Source where
  repo : Repo
  path : String
  text : String
  work : String
  /-- The role that the plugin's model gives the path, so two plugins may differ on one file, or `test`
  for a file that a person listed as test code (`TestFile`). -/
  role : Role
  blob : String

/-- The reading of one mark: the repository, commit, path, text and role are the runner's, the origin
and the types are those of the plugin the runner called, and only the mark is the worker's. A source
holds no types, so no input can be read by the declaration of another plugin. -/
def reading (plugin : Plugin) (f : Source) (m : Run.Mark) : Run.Reading :=
  { repo := f.repo.name, rev := f.repo.commit, path := f.path, text := f.text,
    origin := .extractor plugin.name, role := f.role, types := plugin.types, mark := m }

/-- Whether each span of the mark is a text of the file. -/
def reads (text : String) (m : Run.Mark) : Bool := (readFast m text).isSome

/-- Why the marks of a file are refused, all of them: what `marksProblem` says, and otherwise the first
mark with a span that is no text of the file. -/
def problem (ts : List ObsType) (text : String) (ms : List Run.Mark) : Option Snapshot.Problem :=
  (marksProblem ts ms).or ((ms.findIdx? (!reads text ·)).map .unread)

theorem problem_eq_none_iff {ts : List ObsType} {text : String} {ms : List Run.Mark} :
    problem ts text ms = none ↔ marksProblem ts ms = none ∧ ∀ m ∈ ms, reads text m = true := by
  simp [problem, List.findIdx?_eq_none_iff]

/-! ## How the files ended -/

/-- How the worker of one plugin ended on one file. -/
inductive End where
  /-- The worker ended ok and its marks passed. -/
  | read (marks : List Run.Mark)
  /-- `extract run` gave this status, not ok, and no marks. -/
  | failed (status : String)
  /-- The worker ended ok and its marks were refused. -/
  | refused (why : Snapshot.Problem)
  deriving DecidableEq, Repr

/-- One file given to a worker, for the plugin of that name. -/
structure Row where
  plugin : String
  src : Source
  ends : End

/-- One path that a scan accounts for: a file that a worker was given, or the record of a path that none
was given. -/
inductive Item where
  | ran (row : Row)
  | left (file : Snapshot.File)

/-- Everything the IO phases of a run produce, and nothing derived from it. The items are in the order
of the snapshot: the paths that nobody could be asked about, then plugins, repositories and paths. -/
structure Gathered where
  repos : List Snapshot.Repo
  plugins : List Plugin
  items : List Item
  /-- The Lean build contexts of the pinned trees (`MitosRun.Builds`). -/
  builds : List Snapshot.Build := []

/-! ## The snapshot -/

/-- The entries of a file whose first mark has the id `n`. -/
def entries (n : Nat) (text : String) (ms : List Run.Mark) : List Snapshot.Entry :=
  (ms.zipIdx n).filterMap fun (m, i) => (readFast m text).map (⟨i, ·⟩)

def Row.file (r : Row) (n : Nat) : Snapshot.File where
  extractor := some r.plugin
  repo := r.src.repo.name
  path := r.src.path
  outcome := match r.ends with
    | .read ms => .read r.src.role r.src.blob (entries n r.src.text ms)
    | .failed status => .failed r.src.role r.src.blob status
    | .refused why => .refused r.src.role r.src.blob why

def Item.file (n : Nat) : Item → Snapshot.File
  | .ran r => r.file n
  | .left f => f

/-- What tells the records of a snapshot apart. -/
def Item.key : Item → Option String × String × String
  | .ran r => (some r.plugin, r.src.repo.name, r.src.path)
  | .left f => (f.extractor, f.repo, f.path)

def Item.marks : Item → List Run.Mark
  | .ran ⟨_, _, .read ms⟩ => ms
  | _ => []

/-- The records from the id `n` on. -/
def files (n : Nat) (acc : List Snapshot.File) : List Item → List Snapshot.File
  | [] => acc.reverse
  | i :: is => files (n + i.marks.length) (i.file n :: acc) is

theorem files_eq {n : Nat} {acc : List Snapshot.File} {is : List Item} :
    files n acc is = acc.reverse ++ files n [] is := by
  induction is generalizing n acc with
  | nil => simp [files]
  | cons i is ih => rw [files, ih, files, ih (acc := [_])]; simp

@[simp] theorem files_nil {n : Nat} : files n [] [] = [] := rfl

theorem files_cons {n : Nat} {i : Item} {is : List Item} :
    files n [] (i :: is) = i.file n :: files (n + i.marks.length) [] is := by
  rw [files, files_eq]; rfl

/-- The evidence of the run. -/
def Gathered.snapshot (g : Gathered) : Snapshot where
  rules := Rules.version
  repos := g.repos
  extractors := g.plugins.map fun p => ⟨p.name, p.digest, p.types⟩
  builds := g.builds
  files := files 0 [] g.items

/-! ## What the snapshot holds -/

/-- The called plugin of that name. A name that no called plugin has declares nothing, so admission
refuses each of its marks. -/
def pluginNamed (ps : List Plugin) (name : String) : Plugin :=
  (ps.find? (·.name == name)).getD ⟨name, "", []⟩

theorem find?_named {α : Type} {name : α → String} {xs : List α} {x : α}
    (hn : (xs.map name).Nodup) (hx : x ∈ xs) : xs.find? (name · == name x) = some x := by
  cases h : xs.find? (name · == name x) with
  | none => simpa using List.find?_eq_none.1 h x hx
  | some y =>
    exact congrArg some (List.inj_on_of_nodup_map hn (List.mem_of_find?_eq_some h) hx
      (by simpa using List.find?_some h))

theorem pluginNamed_eq {ps : List Plugin} {p : Plugin} (hn : (ps.map (·.name)).Nodup) (hp : p ∈ ps) :
    pluginNamed ps p.name = p := by rw [pluginNamed, find?_named hn hp, Option.getD_some]

/-- The readings of one item: of a file whose marks passed, in the worker's order and by the types of
the plugin that its row names. -/
def Item.readings (ps : List Plugin) : Item → List Run.Reading
  | .ran ⟨plugin, src, .read ms⟩ => ms.map (reading (pluginNamed ps plugin) src)
  | _ => []

/-- The readings of a run, in the order of its items. -/
def readingsAll (g : Gathered) : List Run.Reading := g.items.flatMap (·.readings g.plugins)

theorem mem_readingsAll {g : Gathered} {r : Run.Reading} :
    r ∈ readingsAll g ↔ ∃ plugin src ms, .ran ⟨plugin, src, .read ms⟩ ∈ g.items ∧
      ∃ m ∈ ms, r = reading (pluginNamed g.plugins plugin) src m := by
  simp only [readingsAll, List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, hr⟩
    match i with
    | .ran ⟨plugin, src, .read ms⟩ =>
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hr
      exact ⟨plugin, src, ms, hi, m, hm, rfl⟩
    | .ran ⟨_, _, .failed _⟩ | .ran ⟨_, _, .refused _⟩ | .left _ => cases hr
  · rintro ⟨plugin, src, ms, hi, m, hm, rfl⟩
    exact ⟨_, hi, List.mem_map.2 ⟨m, hm, rfl⟩⟩

/-- What the runner checks of a row before it keeps it: its plugin and its repository are those of the
run, and the marks that it holds passed. -/
structure Row.Checked (g : Gathered) (r : Row) : Prop where
  plugin : ∃ p ∈ g.plugins, p.name = r.plugin ∧
    ∀ ms, r.ends = .read ms → problem p.types r.src.text ms = none
  repo : ∃ q ∈ g.repos, q.name = r.src.repo.name ∧ q.commit = r.src.repo.commit

/-- A path that no worker was given has nothing found, and names no plugin exactly when nobody could be
asked about it. -/
structure Left (g : Gathered) (f : Snapshot.File) : Prop where
  repo : ∃ q ∈ g.repos, q.name = f.repo
  plugin : ∀ x ∈ f.extractor, ∃ p ∈ g.plugins, p.name = x
  asked : f.extractor = none ↔ f.outcome = .skipped .unaskable none
  roled : f.outcome.Roled
  found : f.found = []

def Item.Checked (g : Gathered) : Item → Prop
  | .ran r => r.Checked g
  | .left f => Left g f

/-- What the tables, the listing of the plugins and the listing of each tree give a run. -/
structure Gathered.Checked (g : Gathered) : Prop where
  scanned : g.repos ≠ [] ∧ g.plugins ≠ []
  repos : (g.repos.map (·.name)).Nodup
  plugins : (g.plugins.map (·.name)).Nodup
  types : ∀ p ∈ g.plugins, TypesOk p.types
  /-- A plugin is asked about a path once. -/
  once : (g.items.map (·.key)).Nodup
  items : ∀ i ∈ g.items, i.Checked g
  /-- No two build contexts have one name. -/
  contexts : (g.builds.map (·.context.name)).Nodup

section
variable {g : Gathered}

theorem Gathered.Checked.types? (h : g.Checked) {p : Plugin} (hp : p ∈ g.plugins) :
    g.snapshot.types? p.name = some p.types := by
  simp only [Snapshot.types?, snapshot, List.find?_map, Function.comp_def]
  rw [find?_named h.plugins hp]; rfl

theorem Gathered.Checked.repo? (h : g.Checked) {q : Snapshot.Repo} (hq : q ∈ g.repos) :
    g.snapshot.repo? q.name = some q := find?_named h.repos hq

/-- A saved mark comes back as admission reads it. -/
theorem entry_place (p : Plugin) (src : Source) (m : Run.Mark) (i : Nat) :
    (((readFast m src.text).map (⟨i, ·⟩ : Observation → Snapshot.Entry)).bind
      (·.place p.types p.name src.repo.name src.repo.commit src.path src.role)) =
        (reading p src m).place i := by
  simp only [readFast_eq, Run.Reading.place, reading]
  cases ho : m.read src.text with
  | none => simp
  | some o =>
    have hm : o.mark = m := (Run.read_eq_some ho).1
    subst hm
    simp only [Option.map_some, Option.bind_some, Snapshot.Entry.place, Run.mark_names]
    rfl

theorem Item.placed (h : g.Checked) {i : Item} (hi : i.Checked g) (n : Nat) :
    (i.file n).placed g.snapshot =
      ((i.readings g.plugins).zipIdx n).filterMap fun (r, k) => r.place k := by
  match i, hi with
  | .left f, hf =>
    obtain ⟨x, repo, path, o⟩ := f
    have := hf.found
    cases o <;> cases x <;> simp_all [Item.file, Snapshot.File.placed, Item.readings,
      Snapshot.File.found]
    split <;> rfl
  | .ran ⟨plugin, src, .failed _⟩, _ | .ran ⟨plugin, src, .refused _⟩, _ => rfl
  | .ran ⟨plugin, src, .read ms⟩, hr =>
    obtain ⟨⟨p, hp, rfl, -⟩, q, hq, hn, hc⟩ := hr
    have hq := h.repo? hq
    rw [hn] at hq
    simp only [Item.file, Row.file, Snapshot.File.placed, h.types? hp, hq, Item.readings,
      pluginNamed_eq h.plugins hp, entries, List.zipIdx_map, List.filterMap_map,
      List.filterMap_filterMap]
    refine List.filterMap_congr rfl fun x _ => ?_
    rw [hn, hc]
    exact entry_place p src x.1 x.2

theorem Item.length_readings (ps : List Plugin) (i : Item) :
    (i.readings ps).length = i.marks.length := by
  match i with
  | .ran ⟨_, _, .read _⟩ => simp [Item.readings, Item.marks]
  | .ran ⟨_, _, .failed _⟩ | .ran ⟨_, _, .refused _⟩ | .left _ => rfl

/-- **The snapshot of a run holds what admission admits**, in the same order and with the same ids, and
the rules see nothing else of the files. -/
theorem snapshot_placed (h : g.Checked) : g.snapshot.scan.placed = Run.admit (readingsAll g) := by
  have key : ∀ {is : List Item} {n : Nat}, (∀ i ∈ is, i.Checked g) →
      (files n [] is).flatMap (·.placed g.snapshot) =
        ((is.flatMap (·.readings g.plugins)).zipIdx n).filterMap fun (r, k) => r.place k := by
    intro is
    induction is with
    | nil => intros; rfl
    | cons i is ih =>
      intro n hc
      rw [List.forall_mem_cons] at hc
      rw [files_cons, List.flatMap_cons, i.placed h hc.1, ih hc.2, List.flatMap_cons,
        List.zipIdx_append, List.filterMap_append, Item.length_readings]
  exact key h.items

/-! ## The records and their items -/

theorem Item.file_key (i : Item) (n : Nat) :
    ((i.file n).extractor, (i.file n).repo, (i.file n).path) = i.key := by cases i <;> rfl

theorem files_keys : ∀ {is : List Item} {n : Nat},
    (files n [] is).map (fun f => (f.extractor, f.repo, f.path)) = is.map (·.key)
  | [], _ => rfl
  | i :: is, n => by rw [files_cons, List.map_cons, i.file_key, files_keys, List.map_cons]

theorem mem_files : ∀ {is : List Item} {n : Nat} {f : Snapshot.File},
    f ∈ files n [] is → ∃ i ∈ is, ∃ k, f = i.file k
  | [], _, _, h => by cases h
  | i :: is, n, f, h => by
    rw [files_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨i, List.mem_cons_self, n, rfl⟩
    · obtain ⟨j, hj, k, rfl⟩ := mem_files h
      exact ⟨j, List.mem_cons_of_mem _ hj, k, rfl⟩

theorem file_mem : ∀ {is : List Item} {n : Nat} {i : Item}, i ∈ is → ∃ k, i.file k ∈ files n [] is
  | j :: is, n, i, h => by
    rw [files_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨n, List.mem_cons_self⟩
    · obtain ⟨k, hk⟩ := file_mem (n := n + j.marks.length) h
      exact ⟨k, List.mem_cons_of_mem _ hk⟩

/-! ## What the rules see as not read -/

/-- No worker read the file well: it was skipped, its worker failed, or its marks were refused. A file
that the policy leaves out is no gap. -/
def Item.unread : Item → Bool
  | .ran ⟨_, _, .read _⟩ => false
  | .ran _ => true
  | .left f => f.isSkipped || f.isFailed

theorem Item.file_unread (i : Item) (n : Nat) :
    ((i.file n).isSkipped || (i.file n).isFailed) = i.unread := by
  match i with
  | .ran ⟨_, _, .read _⟩ | .ran ⟨_, _, .failed _⟩ | .ran ⟨_, _, .refused _⟩ | .left _ => rfl

/-- The role in which a worker reads the file, whether or not it was read. -/
def Item.role? : Item → Option Role
  | .ran r => some r.src.role
  | .left f => f.role?

theorem Item.file_role (i : Item) (n : Nat) : (i.file n).role? = i.role? := by
  match i with
  | .ran ⟨_, _, .read _⟩ | .ran ⟨_, _, .failed _⟩ | .ran ⟨_, _, .refused _⟩ | .left _ => rfl

/-- The rules count exactly these as not read: each unread item, for the types of its plugin and with
its role, and while some path is not UTF-8, all of each repository. -/
theorem mem_snapshot_unread {k : Rules.Skip} : k ∈ g.snapshot.scan.skipped ↔
    (∃ i ∈ g.items, i.unread = true ∧ k = ⟨i.key.2.1, some i.key.2.2,
      (i.key.1.bind g.snapshot.types?).map (·.map (·.name)), i.role?⟩) ∨
    (g.repos.map (·.unnamed)).sum ≠ 0 ∧ ∃ r ∈ g.repos, k = ⟨r.name, none, none, none⟩ := by
  have gap (i : Item) (n : Nat) : (i.file n).gap g.snapshot = ⟨i.key.2.1, some i.key.2.2,
      (i.key.1.bind g.snapshot.types?).map (·.map (·.name)), i.role?⟩ := by
    rw [← i.file_key n, ← i.file_role n]; rfl
  have left : (∃ f ∈ g.snapshot.files, (f.isSkipped || f.isFailed) = true ∧ f.gap g.snapshot = k) ↔
      ∃ i ∈ g.items, i.unread = true ∧ k = ⟨i.key.2.1, some i.key.2.2,
        (i.key.1.bind g.snapshot.types?).map (·.map (·.name)), i.role?⟩ := by
    constructor
    · rintro ⟨f, hf, hu, rfl⟩
      obtain ⟨i, hi, n, rfl⟩ := mem_files hf
      exact ⟨i, hi, i.file_unread n ▸ hu, gap i n⟩
    · rintro ⟨i, hi, hu, rfl⟩
      obtain ⟨n, hn⟩ := file_mem (n := 0) hi
      exact ⟨_, hn, (i.file_unread n).trans hu, gap i n⟩
  rw [← left]
  simp only [Snapshot.scan, Snapshot.unread, List.mem_append, List.mem_map, List.mem_filter,
    Bool.or_eq_true]
  by_cases h : (g.repos.map (·.unnamed)).sum = 0
  · have h' : (g.snapshot.repos.map (·.unnamed)).sum = 0 := h
    simp only [h, h', ↓reduceIte, List.not_mem_nil, or_false, ne_eq, not_true_eq_false, false_and]
    grind
  · have h' : (g.snapshot.repos.map (·.unnamed)).sum ≠ 0 := h
    simp only [h, h', ↓reduceIte, List.mem_map, ne_eq, not_false_eq_true, true_and]
    rw [show g.snapshot.repos = g.repos from rfl]
    grind

/-! ## The snapshot of a run is well formed -/

theorem entries_cons {n : Nat} {text : String} {m : Run.Mark} {ms : List Run.Mark}
    {o : Observation} (h : readFast m text = some o) :
    entries n text (m :: ms) = ⟨n, o⟩ :: entries (n + 1) text ms := by
  simp [entries, h]

/-- Where every mark reads, each one has its entry, with the ids from `n` on. -/
theorem entries_exact {text : String} : ∀ {ms : List Run.Mark} {n : Nat},
    (∀ m ∈ ms, reads text m = true) →
      (entries n text ms).map (·.obs.mark) = ms ∧
      (entries n text ms).map (·.id) = List.range' n ms.length ∧
      ∀ e ∈ entries n text ms, FieldsRead text e.obs
  | [], n, _ => by simp [entries]
  | m :: ms, n, h => by
    rw [List.forall_mem_cons] at h
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 h.1
    obtain ⟨h1, h2, h3⟩ := entries_exact (n := n + 1) h.2
    obtain ⟨hm, hr⟩ := Run.read_eq_some (readFast_eq m text ▸ ho)
    rw [entries_cons ho]
    exact ⟨by simp [h1, hm], by simp [h2, List.range'_succ], List.forall_mem_cons.2 ⟨hr, h3⟩⟩

theorem entries_ok {ts : List ObsType} {text : String} {ms : List Run.Mark} {n : Nat}
    (h : problem ts text ms = none) : Snapshot.FoundOk ts (entries n text ms) := by
  obtain ⟨hp, hs⟩ := problem_eq_none_iff.1 h
  obtain ⟨hm, -, hr⟩ := entries_exact (n := n) hs
  obtain ⟨-, hd, hu, ho⟩ := marksProblem_eq_none_iff.1 hp
  rw [← hm] at hd hu ho
  refine ⟨fun e he => ⟨?_, fun f hf => ?_⟩, ?_⟩
  · have := hd _ (List.mem_map_of_mem he)
    rwa [names, Run.mark_names] at this
  · obtain ⟨_, _, -, -, hl⟩ := Span.text_eq_some.1 (hr e he f hf)
    rw [← hl, ← String.utf8ByteSize_ofList, String.ofList_toList]
  · have key : ∀ o : Observation, siteKey ts o.mark = ((site? ts o).map (·.start), o.type) :=
      fun o => Prod.ext (siteStart_mark ts o) rfl
    rw [List.pairwise_map]
    simp only [List.Nodup, List.pairwise_map, key] at hu ho
    refine (hu.and ho).imp fun {a b} ⟨hne, hle⟩ x hx y hy => ?_
    rw [Option.mem_def] at hx hy
    simp only [InOrder, hx, hy, Option.map_some, Option.mem_def, Option.some.injEq, forall_eq'] at hne hle
    exact ⟨hle, fun ht => Nat.lt_of_le_of_ne hle fun he => hne (by rw [he, ht])⟩

theorem Item.found_ids {i : Item} (h : i.Checked g) (n : Nat) :
    (i.file n).found.map (·.id) = List.range' n i.marks.length := by
  match i, h with
  | .left f, hf => simp [Item.file, hf.found, Item.marks]
  | .ran ⟨_, _, .failed _⟩, _ | .ran ⟨_, _, .refused _⟩, _ => rfl
  | .ran ⟨_, src, .read ms⟩, hr =>
    obtain ⟨⟨p, -, -, hp⟩, -⟩ := hr
    exact (entries_exact (problem_eq_none_iff.1 (hp ms rfl)).2).2.1

theorem files_ids : ∀ {is : List Item} {n : Nat}, (∀ i ∈ is, i.Checked g) →
    ((files n [] is).flatMap (·.found)).map (·.id) =
      List.range' n ((files n [] is).flatMap (·.found)).length
  | [], _, _ => rfl
  | i :: is, n, h => by
    rw [List.forall_mem_cons] at h
    have hi := i.found_ids h.1 n
    have hl : (i.file n).found.length = i.marks.length := by simpa using congrArg List.length hi
    rw [files_cons, List.flatMap_cons, List.map_append, List.length_append, hi, files_ids h.2, hl,
      List.range'_append_1]

/-- **A run whose tables and listings passed gives a well-formed snapshot**, so `scan` does not refuse
its own evidence for its form. -/
theorem run_ok (h : g.Checked) : g.snapshot.Ok where
  rules := rfl
  scanned := ⟨h.scanned.1, by simpa [Gathered.snapshot] using h.scanned.2⟩
  repos := h.repos
  extractors := by simpa [Gathered.snapshot, Function.comp_def] using h.plugins
  types := by simpa [Gathered.snapshot] using h.types
  contexts := h.contexts
  records := by rw [Gathered.snapshot, files_keys]; exact h.once
  files := by
    intro f hf
    obtain ⟨i, hi, n, rfl⟩ := mem_files hf
    have hc := h.items i hi
    match i, hc with
    | .left f, hf =>
      obtain ⟨⟨q, hq, hn⟩, hx, ha, ho, he⟩ := hf
      refine ⟨by rw [Item.file, ← hn, h.repo? hq]; rfl, ha, ho, fun x hm => ?_⟩
      obtain ⟨p, hp, rfl⟩ := hx x hm
      rw [h.types? hp]
      refine ⟨rfl, fun ts ht => ?_⟩
      simp [Item.file, he, Snapshot.FoundOk]
    | .ran ⟨plugin, src, ends⟩, hr =>
      obtain ⟨⟨p, hp, rfl, hm⟩, q, hq, hn, -⟩ := hr
      refine ⟨by rw [Item.file, Row.file, ← hn, h.repo? hq]; rfl, ?_, ?_, fun x hx => ?_⟩
      · cases ends <;> simp [Item.file, Row.file]
      · cases ends <;> trivial
      · cases hx
        rw [h.types? hp]
        refine ⟨rfl, fun ts ht => ?_⟩
        cases ht
        cases ends with
        | read ms => exact entries_ok (hm ms rfl)
        | failed | refused => simp [Item.file, Row.file, Snapshot.File.found, Snapshot.FoundOk]
  ids := by
    rw [List.range_eq_range']
    exact files_ids h.items

end

/-- A run whose snapshot is well formed passed its checks, when its rows did and nothing is listed as
found in a file that no worker was given. -/
theorem Gathered.checked {g : Gathered} (h : g.snapshot.Ok)
    (ran : ∀ r, .ran r ∈ g.items → r.Checked g) (left : ∀ f, .left f ∈ g.items → f.found = []) :
    g.Checked where
  scanned := ⟨h.scanned.1, by simpa [snapshot] using h.scanned.2⟩
  repos := h.repos
  plugins := by simpa [snapshot, Function.comp_def] using h.extractors
  types := by simpa [snapshot] using h.types
  once := by simpa only [snapshot, files_keys] using h.records
  contexts := by simpa [snapshot] using h.contexts
  items := by
    intro i hi
    match i, hi with
    | .ran r, hi => exact ran r hi
    | .left f, hi =>
      obtain ⟨n, hn⟩ := file_mem (n := 0) hi
      obtain ⟨hr, ha, ho, hx⟩ := h.files f hn
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hr
      refine ⟨⟨q, List.mem_of_find?_eq_some hq, by simpa using List.find?_some hq⟩, fun x hm => ?_, ha,
        ho, left f hi⟩
      obtain ⟨ts, ht⟩ := Option.isSome_iff_exists.1 (hx x hm).1
      obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 ht
      have hy' := List.mem_of_find?_eq_some hy
      simp only [snapshot, List.mem_map] at hy'
      obtain ⟨p, hp, rfl⟩ := hy'
      exact ⟨p, hp, by simpa using List.find?_some hy⟩

/-- What `Gathered.saved` checks of one item. `mitos scan` and both modes of `mitos verify` get their
snapshot from it, so no theorem about one has to trust the IO code that gathered it. -/
def Gathered.itemSound (g : Gathered) : Item → Bool
  | .ran r => (g.repos.any fun q => q.name == r.src.repo.name && q.commit == r.src.repo.commit) &&
      g.plugins.any fun p => p.name == r.plugin && match r.ends with
        | .read ms => (problem p.types r.src.text ms).isNone
        | _ => true
  | .left f => f.found.isEmpty

/-- The snapshot of what the phases gathered, if each row holds what the runner checked of it: its
repository at its commit, a called plugin, and marks that pass the plugin's types in the file's text. -/
def Gathered.saved (g : Gathered) : Option Snapshot :=
  if g.items.all g.itemSound then some g.snapshot else none

/-- **A saved snapshot that is well formed is that of a checked run.** The reader decides the form
(`Snapshot.Ok`), and a scan writes no other (`encode`). -/
theorem Gathered.saved_checked {g : Gathered} {s : Snapshot} (h : g.saved = some s) (hs : s.Ok) :
    s = g.snapshot ∧ g.Checked := by
  unfold saved at h
  split at h
  · rename_i hi
    cases h
    rw [List.all_eq_true] at hi
    refine ⟨rfl, Gathered.checked hs (fun r hr => ?_) (fun f hf => ?_)⟩
    · have := hi _ hr
      simp only [itemSound, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at this
      obtain ⟨hq, p, hp, hn, hm⟩ := this
      refine ⟨⟨p, hp, hn, fun ms he => ?_⟩, hq⟩
      simpa [he] using hm
    · simpa [itemSound] using hi _ hf
  · cases h

/-! ## The outcome of a run -/

inductive Outcome where
  /-- Nothing was written: a bad argument or table, a fetch or a listing that failed, or a call
  of `extract` that exited 2, such as for a plugin whose inputs changed during the run. -/
  | aborted (why : String)
  | finished (s : Snapshot)

/-- Whether every file that a worker was given was read. Skipped paths do not make a run unclean. -/
def clean (s : Snapshot) : Bool := s.files.all (!·.isFailed)

theorem clean_iff {s : Snapshot} : clean s = true ↔ ∀ f ∈ s.files, f.isFailed = false := by
  simp [clean]

def Outcome.exitCode : Outcome → UInt32
  | .aborted _ => 2
  | .finished s => if clean s then 0 else 1

theorem Outcome.exitCode_eq_zero_iff {o : Outcome} :
    o.exitCode = 0 ↔ ∃ s, o = .finished s ∧ clean s = true := by
  cases o with
  | aborted w => simp [Outcome.exitCode]
  | finished s => by_cases h : clean s <;> simp [Outcome.exitCode, h]

theorem Outcome.exitCode_eq_one_iff {o : Outcome} :
    o.exitCode = 1 ↔ ∃ s, o = .finished s ∧ ∃ f ∈ s.files, f.isFailed = true := by
  cases o with
  | aborted w => simp [Outcome.exitCode]
  | finished s =>
    have h : (∃ f ∈ s.files, f.isFailed = true) ↔ clean s = false := by simp [clean]
    simp only [Outcome.finished.injEq, exists_eq_left', h]
    by_cases hc : clean s <;> simp [Outcome.exitCode, hc]

theorem Outcome.exitCode_eq_two_iff {o : Outcome} :
    o.exitCode = 2 ↔ ∃ why, o = .aborted why := by
  cases o with
  | aborted w => simp [Outcome.exitCode]
  | finished s => by_cases h : clean s <;> simp [Outcome.exitCode, h]

end MitosRun
