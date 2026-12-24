module

public import Lean.Environment
public import Lean.Util.Path
public import MitosGate.DecideList
public import MitosGate.SuitesVerify
public import MitosGateTest.Suite
public import Std.Data.TreeMap.Lemmas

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

/-- `ms` by path. Of the modules that share a path, the last is kept. -/
def byPath (ms : List Name) : Std.TreeMap String Name :=
  .ofList (ms.map fun m => (SuiteId.path m, m))

/-- `ms` in the order of their paths, each path once (`mem_sortByPath`, `sortByPath_pairwise`). -/
def sortByPath (ms : List Name) : List Name :=
  (byPath ms).toList.map (·.2)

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

theorem getElem?_byPath (ms : List Name) (k : String) :
    (byPath ms)[k]? = ms.findRev? (SuiteId.path · == k) := by
  rw [byPath, Std.TreeMap.ofList_eq_insertMany_empty, Std.TreeMap.getElem?_insertMany_list]
  simp only [List.findSomeRev?_eq_findSome?_reverse, List.findRev?_eq_find?_reverse,
    ← List.map_reverse, List.findSome?_map]
  induction ms.reverse with
  | nil => simp
  | cons a l ih => by_cases h : SuiteId.path a = k <;> simp_all

theorem fst_eq_of_mem_byPath {ms : List Name} {p : String × Name} (h : p ∈ (byPath ms).toList) :
    p.1 = SuiteId.path p.2 := by
  rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, getElem?_byPath,
    List.findRev?_eq_find?_reverse] at h
  have := List.find?_some h
  exact (beq_iff_eq.1 this).symm

/-- Of the modules of `ms` that share a path, `sortByPath` keeps the last. -/
theorem mem_sortByPath {x : Name} {ms : List Name} :
    x ∈ sortByPath ms ↔ ms.findRev? (SuiteId.path · == SuiteId.path x) = some x := by
  rw [← getElem?_byPath, ← Std.TreeMap.mem_toList_iff_getElem?_eq_some, sortByPath, List.mem_map]
  refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
  rintro ⟨p, hp, rfl⟩
  rwa [← fst_eq_of_mem_byPath hp]

theorem sortByPath_pairwise (ms : List Name) :
    (sortByPath ms).Pairwise fun a b => SuiteId.path a < SuiteId.path b :=
  List.pairwise_map.2 <| Std.TreeMap.ordered_keys_toList.imp_of_mem fun ha hb h => by
    rw [← fst_eq_of_mem_byPath ha, ← fst_eq_of_mem_byPath hb]
    exact Std.compare_eq_lt.1 h

theorem exists_path_sortByPath {m : Name} {ms : List Name} (h : m ∈ ms) :
    ∃ y ∈ sortByPath ms, SuiteId.path y = SuiteId.path m := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome (p := (SuiteId.path · == SuiteId.path m)) |>.2
      ⟨m, List.mem_reverse.2 h, beq_self_eq_true _⟩)
  have hp : SuiteId.path y = SuiteId.path m := by simpa using List.find?_some hy
  exact ⟨y, mem_sortByPath.2 (by rw [List.findRev?_eq_find?_reverse, hp]; exact hy), hp⟩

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

unsafe def findUnsafe (layout : Layout) (root : FilePath) (view : Bool) :
    IO (Except (List String) Loaded) := do
  initSearchPath (← findSysroot)
  let here (m : Name) : IO Bool := do
    if !view then return true
    return (← (← searchPathRef.get).findModuleWithExt "olean" m).isSome
  let mut names := []
  for dir in layout.dirs do
    if view && !(← (root / dir).isDir) then continue
    let files := (← (root / dir).readDir).toList.map (·.fileName) |>.filter isSuiteFile
    if files.isEmpty then return .error [s!"{dir} holds no suite file"]
    names := names ++ (← (files.map (dir ++ "/" ++ ·)).filterM fun f => do
      match moduleOf f with
      | some m => here m
      | none => return true)
  let mods := modulesOf names
  let env ← importModules (((← [layout.program].filterM here) ++ mods).toArray.map ({ module := · })) {} (trustLevel := 0) (loadExts := false)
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
problems that stop the driver. In a unit's view (`MitosGate.UnitView`) only the modules that the unit
builds on have their `.olean`, and it loads those: the unit's suite, and more when the suite declares
them. -/
@[implemented_by findUnsafe]
opaque find (layout : Layout) (root : FilePath) (view : Bool) :
    IO (Except (List String) Loaded)

end MitosGateTest.Discover
