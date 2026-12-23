module

public import Lean.Environment
public import Lean.Util.Path
public import MitosGate.DecideList
public import MitosGate.SuitesVerify
public import MitosGateTest.Suite

@[expose] public section

/-!
How `lake test` finds its suites, so that adding a suite touches only its own file. A suite is a
file in a suite directory of the driver's `Layout` whose module declares
`@[mitos_suite]` on exactly one `MitosGateTest.Suite` with `module := this_module%`. No module
of the driver imports a suite: the driver builds them all when it starts (`buildSuites`), and `find`
loads them. There are two layouts: `gate` is `lake test`'s, and `mutants` is that of
`lake --dir eval/mutants test`, whose package requires this one and so can import the driver.

`find` lists the folders, as `mitos-gate suites verify --prefix lean-tests` lists the gate's, imports the
driver's program (such as `MitosGateTest.Main`) with every suite module in the driver's own process
(`Lean.importModules` at the private level, which runs no initializer), reads each module’s persisted tag entries, and evaluates the tagged declaration
with Lean's interpreter. The interpreter runs the suite's own code and calls the compiled code of
what `mitos-test` links: the gate (`MitosGateTest.Main` imports `MitosGate`) and the test's helpers.
`Suite.Reachability` fails when a suite reaches any other module. `Suite.Audits` reads that
environment (`Context.program`) rather than import the closure a second time: Lean keeps every
import in memory until the process ends. `find` refuses before any suite runs when a file's module
does not tag exactly one suite of that type, or tags one that names another module (`problems`).
The decision is `select`, a pure function: it gives one suite per suite file, each naming its own
module (`select_ok`), in the order of their paths, each path once (`select_ok_sorted`,
`select_ok_nodup`).
-/

namespace MitosGateTest.Discover

open Lean
open System (FilePath)

/-- The folder of the suite files, as `suites verify --prefix lean-tests` reads it. -/
def suiteDir : String := MitosGate.SuitesVerify.leanSuites.dir

/-- The module of the file `<suiteDir>/<Name>.lean` is `suitePrefix.<Name>`. -/
def suitePrefix : Name := `MitosGateTest.Suite

/-- A file of the folder that is a suite file: not hidden, and a Lean source, as
`suites verify --prefix lean-tests` takes it. -/
def isSuiteFile (name : String) : Bool :=
  !name.startsWith "." && name.endsWith MitosGate.SuitesVerify.leanSuites.suffix

def benchDir := MitosGate.SuitesVerify.benchSuites.dir
def prDir := MitosGate.SuitesVerify.prSuites.dir
def mutantsDir : String := "eval/mutants/MutantsTest/Suite"

/-- One driver: its program, which `find` imports with the suites, the folders of its suite files,
each of which must hold one, and the `lake` arguments that build the suites' libraries. A warning
fails that build, which is the only one in CI that covers the mutant suites. -/
structure Layout where
  program : Name
  dirs : List String
  build : Array String

/-- `lake test`, whose libraries the root `lakefile.toml` declares. -/
def gate : Layout :=
  { program := `MitosGateTest.Main, dirs := [suiteDir, benchDir, prDir],
    build := #["build", "--wfail", "MitosGateSuites", "BenchSuites", "PRSuites"] }

/-- `lake --dir eval/mutants test`, run from the repository root. -/
def mutants : Layout :=
  { program := `MutantsTest, dirs := [mutantsDir],
    build := #["--dir", "eval/mutants", "build", "--wfail", "MutantsSuites"] }

example : [gate, mutants].all (·.build.contains "--wfail") = true := by decide +kernel

/-- The module of a suite file, named with its folder, so that identical basenames in two folders
never collapse in the path ordering. -/
def moduleOf (name : String) : Option Name :=
  let pre := if name.startsWith (benchDir ++ "/") then `BenchTest.Suite
    else if name.startsWith (prDir ++ "/") then `PRTest.Suite
    else if name.startsWith (mutantsDir ++ "/") then `MutantsTest.Suite else suitePrefix
  (FilePath.mk name).fileStem.map (.str pre ·)

/-- `m` put into `ms`, whose paths increase strictly, unless a module with its path is there. -/
def insertByPath (m : Name) : List Name → List Name
  | [] => [m]
  | n :: ns =>
    if SuiteId.path n < SuiteId.path m then n :: insertByPath m ns
    else if SuiteId.path m < SuiteId.path n then m :: n :: ns
    else n :: ns

def sortByPath : List Name → List Name
  | [] => []
  | m :: ms => insertByPath m (sortByPath ms)

/-- The modules of the suite files among `names`, a folder's files, in the order of their paths,
each path once. -/
def modulesOf (names : List String) : List Name :=
  sortByPath ((names.filter isSuiteFile).filterMap moduleOf)

/-- What `find` read about one suite file's module. -/
structure Found where
  module : Name
  /-- `module` declares one tagged declaration of type `MitosGateTest.Suite`. -/
  declared : Bool
  /-- The module that the evaluated suite names; `none` when it is not declared. -/
  names : Option Name
  deriving DecidableEq, Repr

/-- One line for each file that yields no suite of its own. The driver runs only when there is
none. -/
def problems (found : List Found) : List String :=
  found.filterMap fun f =>
    if !f.declared then
      some s!"{f.module}: no @[mitos_suite] suite could be read"
    else if f.names != some f.module then
      some s!"the @[mitos_suite] in {f.module} names the module {f.names.getD .anonymous}, not its own; write module := this_module%"
    else none

theorem problems_eq_nil_iff {found : List Found} :
    problems found = [] ↔ ∀ f ∈ found, f.declared = true ∧ f.names = some f.module := by
  simp only [problems, List.filterMap_eq_nil_iff]
  refine forall_congr' fun f => imp_congr_right fun _ => ?_
  by_cases hd : f.declared <;> by_cases hn : f.names = some f.module <;> simp [hd, hn]

/-- The problem of a listing that holds no suite file. -/
def noSuiteFile : String := "no folder holds a suite file"

/-- What `find` read about module `m`, given the suite that `m` declares, if any. -/
def foundOf (read : Name → Option Suite) (m : Name) : Found :=
  { module := m, declared := (read m).isSome, names := (read m).map (·.module) }

/-- The decision of `find` on a folder that holds the files `names`: the suites of `modulesOf
names`, in that order, or the problems that stop the driver. `read m` is the suite that module `m`
declares with the type `MitosGateTest.Suite`, if any. -/
def select (names : List String) (read : Name → Option Suite) : Except (List String) (List Suite) :=
  let mods := modulesOf names
  if mods.isEmpty then .error [noSuiteFile]
  else if (problems (mods.map (foundOf read))).isEmpty then .ok (mods.filterMap read)
  else .error (problems (mods.map (foundOf read)))

theorem mem_insertByPath {m x : Name} {ns : List Name} (h : x ∈ insertByPath m ns) :
    x = m ∨ x ∈ ns := by
  induction ns with
  | nil => simpa [insertByPath] using h
  | cons n ns ih =>
    unfold insertByPath at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr List.mem_cons_self
      · exact (ih h).imp id (List.mem_cons_of_mem _)
    · split at h
      · simpa using h
      · exact .inr h

theorem insertByPath_pairwise {m : Name} {ns : List Name}
    (h : ns.Pairwise fun a b => SuiteId.path a < SuiteId.path b) :
    (insertByPath m ns).Pairwise fun a b => SuiteId.path a < SuiteId.path b := by
  induction ns with
  | nil => simp [insertByPath]
  | cons n ns ih =>
    rw [List.pairwise_cons] at h
    unfold insertByPath
    split
    · next hnm =>
      refine List.pairwise_cons.2 ⟨fun x hx => ?_, ih h.2⟩
      rcases mem_insertByPath hx with rfl | hx
      · exact hnm
      · exact h.1 x hx
    · split
      · next hmn =>
        refine List.pairwise_cons.2 ⟨fun x hx => ?_, List.pairwise_cons.2 h⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hmn
        · exact Std.lt_trans hmn (h.1 x hx)
      · exact List.pairwise_cons.2 h

theorem sortByPath_pairwise (ms : List Name) :
    (sortByPath ms).Pairwise fun a b => SuiteId.path a < SuiteId.path b := by
  induction ms with
  | nil => simp [sortByPath]
  | cons m ms ih => exact insertByPath_pairwise ih

theorem mem_insertByPath_of_mem {m x : Name} {ns : List Name} (h : x ∈ ns) :
    x ∈ insertByPath m ns := by
  induction ns with
  | nil => simp at h
  | cons n ns ih =>
    unfold insertByPath
    split
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    · split
      · exact List.mem_cons_of_mem _ h
      · exact h

theorem exists_path_insertByPath (m : Name) (ns : List Name) :
    ∃ y ∈ insertByPath m ns, SuiteId.path y = SuiteId.path m := by
  induction ns with
  | nil => exact ⟨m, by simp [insertByPath], rfl⟩
  | cons n ns ih =>
    unfold insertByPath
    split
    · obtain ⟨y, hy, hp⟩ := ih
      exact ⟨y, List.mem_cons_of_mem _ hy, hp⟩
    · split
      · exact ⟨m, List.mem_cons_self, rfl⟩
      · next h1 h2 =>
        exact ⟨n, List.mem_cons_self, Std.le_antisymm (Std.not_lt.1 h2) (Std.not_lt.1 h1)⟩

theorem exists_path_sortByPath {m : Name} {ms : List Name} (h : m ∈ ms) :
    ∃ y ∈ sortByPath ms, SuiteId.path y = SuiteId.path m := by
  induction ms with
  | nil => simp at h
  | cons n ms ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact exists_path_insertByPath _ _
    · obtain ⟨y, hy, hp⟩ := ih h
      exact ⟨y, mem_insertByPath_of_mem hy, hp⟩

/-- Discovery is sorted: the paths of `modulesOf names` increase strictly. -/
theorem modulesOf_sorted (names : List String) :
    (modulesOf names).Pairwise fun a b => SuiteId.path a < SuiteId.path b :=
  sortByPath_pairwise _

theorem modulesOf_nodup (names : List String) : (modulesOf names).Nodup := by
  unfold List.Nodup
  exact (modulesOf_sorted names).imp fun {a b} h heq => by subst heq; exact Std.lt_irrefl h

/-- Discovery is complete: every suite file's path is the path of a module of `modulesOf`. -/
theorem modulesOf_complete {names : List String} {n : String} {m : Name} (hn : n ∈ names)
    (hs : isSuiteFile n = true) (hm : moduleOf n = some m) :
    ∃ y ∈ modulesOf names, SuiteId.path y = SuiteId.path m :=
  exists_path_sortByPath (List.mem_filterMap.2 ⟨n, List.mem_filter.2 ⟨hn, hs⟩, hm⟩)

theorem filterMap_module {read : Name → Option Suite} {mods : List Name}
    (h : ∀ m ∈ mods, (read m).map (·.module) = some m) :
    (mods.filterMap read).map (·.module) = mods := by
  induction mods with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨s, hs, hm⟩ := Option.map_eq_some_iff.1 (h m List.mem_cons_self)
    rw [List.filterMap_cons, hs]
    simp only [List.map_cons, hm, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- The driver runs one suite for each module of `modulesOf names`, in that order, and each names
its own module. -/
theorem select_ok {names : List String} {read : Name → Option Suite} {ss : List Suite}
    (h : select names read = .ok ss) : ss.map (·.module) = modulesOf names := by
  simp only [select] at h
  split at h
  · cases h
  · split at h
    · next hp =>
      cases h
      refine filterMap_module fun m hm => ?_
      have := (problems_eq_nil_iff.1 (List.isEmpty_iff.1 hp)) (foundOf read m)
        (List.mem_map_of_mem hm)
      exact this.2
    · cases h

/-- What replaced `Registry.all_modules_nodup`: no two suites the driver runs name one module, so
`record.tsv` has one row per suite file. -/
theorem select_ok_nodup {names : List String} {read : Name → Option Suite} {ss : List Suite}
    (h : select names read = .ok ss) : (ss.map (·.module)).Nodup :=
  select_ok h ▸ modulesOf_nodup names

theorem select_ok_sorted {names : List String} {read : Name → Option Suite} {ss : List Suite}
    (h : select names read = .ok ss) : ss.Pairwise fun a b => a.path < b.path := by
  have := modulesOf_sorted names
  rw [← select_ok h, List.pairwise_map] at this
  exact this

/-- Read the attribute's persisted entries from the owning module's olean, without loading
extensions or evaluating any initializer in the suites. -/
def suiteDecl (env : Environment) (m : Name) : Except String Name := do
  let some idx := env.getModuleIdx? m | throw s!"{m}: module not loaded"
  match (suiteTag.ext.getModuleEntries env idx (level := .private)).toList with
  | [] => throw s!"{m}: missing @[mitos_suite]"
  | [d] =>
    let some info := env.find? d | throw s!"{m}: tagged declaration {d} not found"
    unless env.getModuleIdxFor? d == some idx do
      throw s!"{m}: tagged declaration {d} is not owned by this module"
    unless info.type == .const ``MitosGateTest.Suite [] do
      throw s!"{m}: @[mitos_suite] {d} must have type MitosGateTest.Suite"
    return d
  | _ => throw s!"{m}: expected exactly one @[mitos_suite] declaration"

/-- Build the layout's suites when `root` is a Lake workspace, and say why not when the build fails. Lake
builds each suite module by its own trace; the driver's `needs` cannot hold a suite library, since Lake
would fold the suites into the driver's trace in the order of the folder's listing. A scratch root
of `Suite.Discover` is no workspace, and its suites are built already. -/
def buildSuites (layout : Layout) (root : FilePath) : IO (Option String) := do
  unless ← (root / "lakefile.toml").pathExists do return none
  let lake := (← IO.getEnv "LAKE").getD "lake"
  let out ← IO.Process.output { cmd := lake, args := layout.build, cwd := root }
  IO.eprint out.stdout
  IO.eprint out.stderr
  return if out.exitCode == 0 then none
    else some s!"lake {" ".intercalate layout.build.toList} failed with exit {out.exitCode}"

/-- What `find` loaded: the environment of the layout's program with every suite module, imported at the
private level without extensions, and the suites in the order of their files. -/
structure Loaded where
  env : Environment
  suites : List Suite

unsafe def findUnsafe (layout : Layout) (root : FilePath) : IO (Except (List String) Loaded) := do
  let mut names := []
  for dir in layout.dirs do
    let files := (← (root / dir).readDir).toList.map (·.fileName) |>.filter isSuiteFile
    if files.isEmpty then return .error [s!"{dir} holds no suite file"]
    names := names ++ files.map (dir ++ "/" ++ ·)
  let mods := modulesOf names
  initSearchPath (← findSysroot)
  let env ← importModules ((layout.program :: mods).toArray.map ({ module := · })) {} (trustLevel := 0) (loadExts := false)
    (level := .private)
  let tagged := mods.map fun m => (m, suiteDecl env m)
  let errors := tagged.filterMap fun (_, r) => match r with
    | .ok _ => none
    | .error why => some why
  unless errors.isEmpty do return .error errors
  let mut loaded := []
  for (m, d) in tagged do
    let decl ← IO.ofExcept d
    let s ← IO.ofExcept <| (env.evalConstCheck Suite {} ``MitosGateTest.Suite decl).run
    loaded := (m, s) :: loaded
  return (select names fun m => loaded.lookup m).map ({ env, suites := · })

/-- The layout's suites of the checkout at `root`, with the environment they were loaded from, or the
problems that stop the driver. -/
@[implemented_by findUnsafe]
opaque find (layout : Layout) (root : FilePath) : IO (Except (List String) Loaded)

end MitosGateTest.Discover
