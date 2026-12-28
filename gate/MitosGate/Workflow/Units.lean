module

public import MitosGate.Workflow.CiSelect
import all MitosGate.Workflow.CiSelect
meta import MitosGate.Workflow.CiSelect
public import MitosGate.UnitView
public import MitosGate.Workflow.UnitCache
import Mathlib.Data.List.Basic

@[expose] public section

/-!
The CI units: what each one is and what its verdict depends on (`plan/ci-cache.md`, Units). A unit is
named by its module or its case folder, or by `check/..` for a check of a whole folder.

Each cheat case, plugin and scorecard fixture is a unit because its file or folder is
there, so none can be missing (`listed`). A suite needs a row in `suites`, which says what it reads,
and `problems` reports a suite without one. The mutant cases are one unit, the suite `Prepare`: they
share a build of about 28 s, so each alone would cost more than it could save. `Suite.Units` fails CI on any problem.

The rows are declarations. Nothing here shows that one is complete: `MitosGate.UnitView` runs a unit
with only what it declares, which `plan` lists.
-/

namespace MitosGate.Workflow.Units

open UnitCache CiSelect

/-- A dependency of a unit or of a gate command. A path ending in `/` stands for every tracked file
below that folder. -/
inductive Need where
  /-- The files with all they import, to any depth. -/
  | follow (path : String)
  /-- The files alone. -/
  | text (path : String)
  /-- A command of the gate binary. -/
  | command (name : String)
  deriving DecidableEq, Repr

structure Entry where
  name : String
  /-- What it takes in CI, in milliseconds: for an unsplit suite the median of 10 green runs of 24 December
  2026, otherwise one run, shared equally between the cases of a kind. Only the report reads it. -/
  ms : Nat
  needs : List Need
  deriving Repr

/-- The source folders of every Lean package here, for `UnitCache.read`. -/
def sources : List System.FilePath :=
  (UnitView.packages.flatMap (·.2)).eraseDups.map (System.FilePath.mk ·)

/-- What every unit depends on: the toolchain, the pins, and how CI sets up and starts a unit. -/
def shared : List String :=
  ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "core/lakefile.toml",
    "core/lake-manifest.json", ".github/workflows/ci.yml",
    ".github/scripts/ci-lane.sh", ".github/actions/setup/action.yml",
    ".github/scripts/background.sh", ".github/scripts/install-bubblewrap.sh",
    ".github/scripts/install-elan.sh", ".github/scripts/install-toolchains.sh"]

/-- The commands of `gate/Main.lean`. Each also depends on that file's text, which picks the command. -/
def commands : List (String × List Need) :=
  [ ("accept", [.follow "gate/MitosGate/Accept.lean", .follow "gate/MitosGate/AcceptAll.lean",
      .follow "gate/MitosGate/Corpus.lean", .command "built-scan"]),
    ("accept-ci", [.follow "gate/MitosGate/AcceptanceCi.lean", .command "accept"]),
    ("built-scan", [.follow "gate/MitosGate/BuiltScan.lean"]),
    ("cheats", [.follow "gate/MitosGate/CheatsRun.lean", .command "accept", .command "sandbox"]),
    ("core", [.follow "gate/MitosGate/CoreContract.lean"]),
    ("extract", [.follow "gate/MitosGate/Worker.lean", .command "accept"]),
    ("imports", [.follow "gate/MitosGate/ImportsCli.lean"]),
    ("lint", [.follow "gate/MitosGate/Accept.lean"]),
    ("manifests", [.follow "gate/MitosGate/Manifests.lean"]),
    ("run-boundary", [.follow "gate/MitosGate/RunBoundary.lean"]),
    ("sandbox", [.follow "gate/MitosGate/SandboxCli.lean", .command "accept"]),
    ("suites", [.follow "gate/MitosGate/SuitesCli.lean"]),
    ("units", [.follow "gate/MitosGate/UnitsCli.lean"]),
    ("vendor", [.follow "gate/MitosGate/VendorCli.lean"]),
    ("workflow", [.follow "gate/MitosGate/WorkflowCli.lean"]) ]

/-- The `lake test` driver. It loads every suite, but a suite runs only its own code. -/
def driver : List Need :=
  [.follow "gate-test/MitosGateTest/Entry.lean", .text "gate-test/MitosGateTest/Main.lean"]

/-- The manifests of the other Lake workspaces. -/
def manifests : List Need :=
  ["cli/proofs", "eval/diff", "eval/mutants", "eval/score", "examples/acme", "run"].map
    fun d => .text (d ++ "/lake-manifest.json")

def gateSuite (name : String) (ms : Nat) (needs : List Need) : Entry :=
  ⟨s!"gate-test/MitosGateTest/Suite/{name}.lean", ms, driver ++ needs⟩

def benchSuite (name : String) (ms : Nat) (needs : List Need) : Entry :=
  ⟨s!"tools/BenchTest/Suite/{name}.lean", ms, driver ++ needs⟩

def prSuite (name : String) (ms : Nat) (needs : List Need) : Entry :=
  ⟨s!"tools/PRTest/Suite/{name}.lean", ms, driver ++ needs⟩

/-- `core/` and the mutant runner are read whole: each case is judged on a copy of core. -/
def mutants : List Need :=
  [.follow "eval/mutants/Main.lean", .follow "eval/mutants/RefuteMain.lean",
    .follow "eval/mutants/MutantsTest.lean", .follow "eval/mutants/MutantSearch/", .follow "core/",
    .text "eval/mutants/lakefile.toml", .text "eval/mutants/lean-toolchain",
    .text "eval/mutants/lake-manifest.json"]

def mutantSuite (name : String) (ms : Nat) (needs : List Need) : Entry :=
  ⟨s!"eval/mutants/MutantsTest/Suite/{name}.lean", ms, mutants ++ needs⟩

/-- Each part retains the original suite's input view. The split times are estimates
from the check intervals of 14 green PR runs on 25 December 2026. -/
def extractNeeds : List Need :=
  [.command "extract", .text "examples/acme/", .text "core/Mitos/",
   .follow "core/Mitos/Core/Spec.lean", .follow "gate-test/fixtures/sandbox/",
   .text "tests/contracts/"]

def probeNeeds : List Need :=
  [.follow "gate-test/fixtures/sandbox/", .follow "core/Mitos/Core.lean"]

/-- The suites, with what each needs besides its own module. A file that a suite only reads is `text`,
and one that it runs or builds is `follow`. -/
def suites : List Entry :=
  [ gateSuite "AcceptAll" 6700 [.command "accept", .text ".github/workflows/",
      .text "examples/acme/Plugins/"],
    gateSuite "AcceptanceEvidence" 21900 [.command "accept-ci"],
    gateSuite "Audits" 49700 [.follow "gate/", .follow "gate-test/", .follow "tools/"],
    gateSuite "BuiltCheck" 7400 [.command "built-scan", .follow "core/Mitos/Core.lean"],
    gateSuite "CheatsRunner" 3100 [.text "examples/acme/"],
    gateSuite "CheatsShard" 3700 [.command "cheats", .text "eval/cheats/"],
    gateSuite "ChildTimeout" 1100 [],
    gateSuite "CiLogSanitize" 3100 [.command "accept", .command "cheats",
      .command "extract", .command "imports", .command "lint", .command "manifests",
      .text "examples/acme/", .text "core/Mitos/", .follow "core/Mitos/Core/Spec.lean"],
    gateSuite "CoreBuild" 4300 [],
    gateSuite "CoreContract" 63500 [.follow "core/Mitos/Core.lean", .text "core/Mitos/Core/"],
    gateSuite "Corpus" 100 [.text "examples/acme/Models/"],
    gateSuite "Discover" 5300 [.follow "gate-test/MitosGateTest/Main.lean",
      .text "gate-test/MitosGateTest/", .text "tools/BenchTest/Suite/",
      .text "tools/PRTest/Suite/"],
    gateSuite "Driver" 7100 [.command "suites"],
    gateSuite "Extract" 46700 extractNeeds,
    gateSuite "ExtractCache" 26800 extractNeeds,
    gateSuite "ExtractDigest" 39500 extractNeeds,
    gateSuite "ExtractInputs" 23100 extractNeeds,
    gateSuite "ExtractPlugins" 137400 extractNeeds,
    gateSuite "ExtractSelect" 96000 extractNeeds,
    gateSuite "ExtractTypesEven" 44300 extractNeeds,
    gateSuite "ExtractTypesOdd" 35300 extractNeeds,
    gateSuite "Imports" 18400 [.command "imports", .text "core/", .text "gate/",
      .text "gate-test/", .text "tools/"],
    gateSuite "Judgment" 7100 [],
    gateSuite "LintAllowlist" 15800 [.command "lint", .text "examples/acme/", .text "core/Mitos/"],
    gateSuite "LintRatchet" 0 [.text "eval/cheats/"],
    gateSuite "Manifests" 21200 [.command "manifests", .follow "core/Mitos/Core/Spec.lean"],
    gateSuite "ManifestsCache" 3500 [.command "manifests", .follow "core/Mitos/Core/Spec.lean"],
    gateSuite "ManifestsOrigin" 21400 [.command "manifests", .follow "core/Mitos/Core/Spec.lean"],
    gateSuite "ManifestsPaths" 2900 [.command "manifests", .follow "core/Mitos/Core/Spec.lean"],
    gateSuite "ManifestsReach" 5800
      ([.command "manifests", .follow "core/Mitos/Core/Spec.lean"] ++ manifests),
    gateSuite "ModelFiles" 1800 [.command "accept", .command "extract", .text "examples/acme/",
      .text "core/Mitos/"],
    gateSuite "NativeDriver" 78900 [.command "suites"],
    gateSuite "OutcomeKernels" 0 [],
    gateSuite "Parallel" 900 [],
    gateSuite "Reachability" 400 [.follow "gate/", .follow "gate-test/", .follow "tools/"],
    gateSuite "RunBoundary" 58000 [.command "run-boundary",
      .text ".github/scripts/run-boundary.sh", .text "run/", .text "core/",
      .text "examples/acme/"],
    gateSuite "SandboxArgv" 700 [],
    gateSuite "SandboxAuthor" 58800 [.command "sandbox", .text "examples/acme/",
      .text "core/Mitos/", .follow "core/Mitos/Core.lean", .text ".gitignore"],
    gateSuite "SandboxBuild" 3200 [.command "sandbox"],
    gateSuite "SandboxPolicies" 38800 probeNeeds,
    gateSuite "SandboxProbes" 26400 probeNeeds,
    gateSuite "SandboxTimed" 48300 probeNeeds,
    gateSuite "SuitesVerify" 29700 [.command "suites"],
    gateSuite "SuitesVerifyGateTests" 32600 [.command "suites"],
    gateSuite "UnitView" 9000 [.command "units", .command "lint",
      .follow "gate-test/MitosGateTest/Main.lean",
      .follow "gate-test/MitosGateTest/Suite/LintRatchet.lean", .text "eval/cheats/",
      .follow "tools/BenchTest/Suite/Hosted.lean", .follow "tools/PRTest/Suite/Land.lean"],
    gateSuite "Upgrade" 100 [],
    gateSuite "Vendor" 25800 [.command "vendor", .text "gate/vendor/",
      .follow "gate/vendor/l4yaml/",
      .text ".github/scripts/vendor-provenance.sh",
      .text ".github/scripts/vendor-provenance.test.sh"],
    gateSuite "WorkflowCacheKey" 11300 [.command "workflow", .text ".github/actions/",
      .text ".github/workflows/"],
    gateSuite "WorkflowCiShape" 14300 [.command "workflow"],
    gateSuite "WorkflowCli" 50200 [.command "workflow", .text ".github/workflows/",
      .text "gate/workflow-fixtures/"],
    gateSuite "WorkflowEvidence" 3700 [.command "workflow"],
    gateSuite "WorkflowNoCache" 14400 [.command "workflow", .text ".github/workflows/"],
    gateSuite "WorkflowPins" 27800 [.command "workflow", .text ".github/actions/",
      .text ".github/workflows/", .text ".github/scripts/cache-logs.test.sh"],
    gateSuite "WorkflowSelect" 6800 [.command "workflow"],
    gateSuite "YamlViewProperty" 2300 [],
    benchSuite "Compare" 700 [.follow "tools/Bench/Main.lean", .text "tools/Bench/",
      .text "tools/BenchTest/observer.py", .text "examples/acme/Plugins/", .text "run/repos.tsv",
      .text "run/pinned-pairs.tsv"],
    benchSuite "Dispatch" 16600 [.text ".github/scripts/bench/", .text "tools/Bench/",
      .text "tools/PR/Commands.lean", .text "tools/PRTest/grammar.json"],
    benchSuite "Hosted" 10500 [.follow "tools/Bench/Hosted.lean"],
    prSuite "Commands" 5100 [.follow "tools/PR/Main.lean"],
    prSuite "History" 1100 [.text ".github/scripts/land-command/", .text "gate/land_local_git.py",
      .text "tools/PRTest/", .text "tools/PR/"],
    prSuite "Land" 300 [.text ".github/scripts/land-command/", .text "gate/land_local_git.py"],
    mutantSuite "Aggregate" 1000 [.text "eval/mutants/"],
    mutantSuite "Gen" 32200 [.text "eval/mutants/"],
    mutantSuite "Packages" 282900 [.text "eval/mutants/"],
    mutantSuite "Prepare" 187000 [.text "eval/mutants/"],
    mutantSuite "Refute" 25200 [.text "eval/mutants/"] ]

/-- What judging the plugin `p` reads besides the case: the plugin, its model's folder, what they import,
and the core files that a plugin can reach. -/
def judged (p : String) : List Need :=
  [.follow s!"examples/acme/Plugins/{p}.lean", .follow s!"examples/acme/Models/{p}/",
    .text "examples/acme/lakefile.toml", .text "examples/acme/lean-toolchain",
    .text "examples/acme/lake-manifest.json", .follow "core/Mitos/Core.lean"]

/-- What the `run/` suites read of `run/`: all but its `README.md`. -/
def runner : List Need :=
  ["Product.lean", "MitosRun.lean", "MitosRun/", "RunTest.lean", "RunTest/", "check-evidence.sh", "lakefile.toml",
    "lake-manifest.json", "lean-toolchain", "lakefile-reviewed.tsv", "pinned-pairs.tsv", "releases-reviewed.tsv",
    "repos.tsv", "test-files-reviewed.tsv"].map (.text s!"run/{·}")

/-- The checks of a whole folder, which have one key each. -/
def checks : List Entry :=
  [ ⟨"check/core-contract", 55000, [.command "core", .follow "core/"]⟩,
    ⟨"check/gate-tests", 22000, [.command "workflow", .follow "gate-test/MitosGateTest/Native.lean",
      .text "gate-test/MitosGateTest/Main.lean", .text ".github/scripts/land-command/",
      .text ".github/workflows/", .text ".github/actions/", .text "gate/land_local_git.py",
      .text "gate/workflow_tree.py", .text "gate/workflow-tree-check.py",
      .text "gate/workflow-fixtures/"]⟩,
    ⟨"check/kernel", 161000, [.follow "core/"]⟩,
    ⟨"check/oracles", 140000, [.text "eval/oracle/", .follow "eval/diff/", .text "eval/score/",
      .follow "eval/score/LeanImports/", .follow "eval/score/TraceLabels/", .text "gate/vendor/l4yaml/",
      .follow "gate/vendor/l4yaml/", .text "examples/acme/", .text "run/repos.tsv",
      .text "run/pinned-pairs.tsv", .text "run/lakefile-reviewed.tsv",
      .text ".github/scripts/install-go.sh",
      .text ".github/scripts/oracles.sh"]⟩,
    -- Its pass includes that `suites verify` took its record, whose format `run/` has a copy of. That is no
    -- command here, because the runner lane may not run it. `Suite.Units` finds a file of `run/` that is missing.
    ⟨"check/run", 150000, [.command "extract", .follow "gate/MitosGate/SuitesCli.lean"] ++ runner ++
      [.text "core/", .text "examples/acme/",
      .text "tests/contracts/", .text ".github/scripts/runner-inputs.sh"]⟩,
    ⟨"check/run-boundary", 30000, [.command "run-boundary", .text "run/", .follow "core/",
      .text ".github/scripts/run-boundary.sh", .text "examples/acme/lakefile.toml"]⟩ ]

/-- The suites that are no unit and run every time, in the whole checkout: they ask about every tracked
file. -/
def always : List String :=
  ["gate-test/MitosGateTest/Suite/CiSelect.lean", "gate-test/MitosGateTest/Suite/ModuleSystem.lean",
    "gate-test/MitosGateTest/Suite/UnitCache.lean", "gate-test/MitosGateTest/Suite/Units.lean"]

/-- The units that build in the checkout, and not in a folder of their own, so a view gives them copies
of Lake's output that they may write. -/
def building : List String :=
  ["check/core-contract", "check/kernel", "check/oracles", "check/run-boundary"]

inductive Kind where
  | suite | cheat | plugin | fixture
  deriving DecidableEq, Repr

def isLean (f : String) : Bool := hasSuffix ".lean" f

/-- The unit that a tracked file belongs to by its place: the suite or plugin that it is, or the case
folder that holds it. -/
def owner : List String → Option (Kind × List String)
  | ["examples", "acme", "Plugins", f] => some (.plugin, ["examples", "acme", "Plugins", f])
  | "eval" :: "cheats" :: c :: _ :: _ => some (.cheat, ["eval", "cheats", c])
  | "eval" :: "fixtures" :: c :: _ :: _ => some (.fixture, ["eval", "fixtures", c])
  | a :: b :: "Suite" :: f :: fs =>
    if [("gate-test", "MitosGateTest"), ("tools", "BenchTest"), ("tools", "PRTest")].contains (a, b) &&
      isLean ((f :: fs).getLast (by simp)) then some (.suite, a :: b :: "Suite" :: f :: fs) else none
  | "eval" :: "mutants" :: "MutantsTest" :: "Suite" :: f :: fs =>
    if isLean ((f :: fs).getLast (by simp)) then
      some (.suite, "eval" :: "mutants" :: "MutantsTest" :: "Suite" :: f :: fs) else none
  | _ => none

def pathOf (segs : List String) : String := "/".intercalate segs

/-- A need that no checkout meets, so that the unit has no key and runs. -/
def unmet : Need := .text "/"

/-- The cheat cases that import a file which the gate keeps out of the judging directory. With that file
missing from the view, the case would be rejected whatever the gate does. `Suite.Units` finds a case
that belongs here. -/
def keptOut : List String := ["eval/cheats/plugin_imports_resolver_spec"]

/-- What the unit called `name` of kind `k` needs. -/
def row (k : Kind) (name : String) : Entry :=
  match k with
  | .suite => match suites.find? (·.name == name) with
    | some u => { u with name, needs := .follow name :: u.needs }
    | none => ⟨name, 0, [unmet]⟩
  | .cheat => ⟨name, 17000, .text (name ++ "/") :: .command "cheats" ::
      .text "gate-test/LintLibraries.lean" :: judged "ToyRequire" ++
      if keptOut.contains name then [.text "core/Mitos/"] else []⟩
  | .plugin => ⟨name, 85000, .command "accept-ci" ::
      judged ((name.dropPrefix "examples/acme/Plugins/").dropEnd 5).toString⟩
  | .fixture => ⟨name, 27000, [.text (name ++ "/"), .follow "eval/score/Main.lean",
      .text "eval/score/lakefile.toml", .text "eval/score/lake-manifest.json",
      .text "eval/score/lean-toolchain"]⟩

/-- The units whose module or folder is among the tracked `paths`. -/
def found (paths : List String) : List (Kind × String) :=
  ((paths.filterMap fun p => owner (segments p)).map fun (k, n) => (k, pathOf n)).eraseDups.filter
    fun (_, n) => !always.contains n

/-- **Every unit of a checkout**, given its tracked paths. -/
def units (paths : List String) : List Entry :=
  checks ++ (found paths).map fun (k, n) => row k n

/-- The files that a path of a `Need` stands for. A folder that holds no tracked file stands for its own
name, which no file has, so a declaration that went stale gives no key. -/
def expand (paths : List String) (p : String) : List String :=
  if p.endsWith "/" then
    match paths.filter p.isPrefixOf with
    | [] => [p]
    | ps => ps
  else [p]

def sharedName : String := "/shared"
def commandName (c : String) : String := "/command/" ++ c
def unitName (u : String) : String := "/unit/" ++ u

def Need.names (paths : List String) : Need → List String
  | .follow p => expand paths p
  | .text p => (expand paths p).map textOf
  | .command c => [commandName c]

/-- The nodes that are no file. -/
def nodes (paths : List String) : List (String × Node) :=
  let node ds : Node := ⟨"", "", ds⟩
  (sharedName, node (shared.map textOf)) ::
    commands.map (fun (c, needs) =>
      (commandName c, node (textOf "gate/Main.lean" :: needs.flatMap (Need.names paths)))) ++
    (units paths).map fun u => (unitName u.name, node (sharedName :: u.needs.flatMap (Need.names paths)))

/-- What the view of a unit with the input `i` holds, in a checkout with the tracked `paths`. -/
def plan (paths : List String) (i : Input) : List UnitView.Item :=
  let reached := Std.HashSet.ofList (i.2.map (·.1))
  paths.filterMap (fun p => if reached.contains p then some (.source p)
      else if reached.contains (textOf p) then some (.text p) else none) ++
    (commands.filter fun (c, _) => reached.contains (commandName c)).map fun (c, _) => .command c

/-- What is wrong with the table for a checkout. `Suite.Units` refuses any. -/
def problems (paths : List String) : List String :=
  let suitesHere := (found paths).filterMap fun (k, n) => if k = .suite then some n else none
  let known := Std.HashSet.ofList (paths ++ paths.map textOf ++ commands.map (commandName ·.1))
  let dead (who : String) (needs : List Need) :=
    (needs.filter fun d => !(d.names paths).all known.contains).map
      fun d => s!"{who} needs {(repr d).pretty}, which no tracked file or command is"
  (suitesHere.filter fun n => !(suites.map (·.name)).contains n).map
      (s!"{·} has no row in the suites of gate/MitosGate/Workflow/Units.lean") ++
    ((suites.map (·.name)).filter fun n => !suitesHere.contains n).map
      (s!"the row of {·} names no suite") ++
    (if (units paths).map (·.name) |>.Nodup then [] else ["two units share a name"]) ++
    (if (suites.map (·.name)).Nodup then [] else ["a suite has two rows"]) ++
    (if (commands.map (·.1)).Nodup then [] else ["a command has two rows"]) ++
    (always.filter fun n => !paths.contains n).map
      (s!"{·} is in the list of suites that always run, and no tracked file is") ++
    dead "every unit" (shared.map .text) ++ commands.flatMap (fun (c, ns) => dead s!"the command {c}" ns) ++
    (units paths).flatMap fun u => dead u.name u.needs

/-! ## What the table guarantees -/

/-- **No unit is missing.** Every tracked file that belongs to a unit by its place has that unit, but
for the suites in `always`. The places are those of `owner`. -/
theorem listed (hp : p ∈ paths) (ho : owner (segments p) = some (k, n))
    (ha : pathOf n ∉ always) : row k (pathOf n) ∈ units paths := by
  refine List.mem_append_right _ (List.mem_map.mpr ⟨(k, pathOf n), ?_, rfl⟩)
  simp only [found, List.mem_filter, List.mem_eraseDups, List.mem_map, List.mem_filterMap]
  exact ⟨⟨(k, n), ⟨p, hp, ho⟩, rfl⟩, by simpa using ha⟩

theorem row_name : (row k n).name = n := by
  unfold row
  split
  · split <;> rfl
  all_goals rfl

/-- **An accepted table has a row for every suite, no two units share a name, and no suite or command
has two rows**, of which only the first would count. The second is the assumption `uniq` of
`gate_eq_full` for the units of one checkout. -/
theorem problems_eq_nil (h : problems paths = []) :
    (∀ p ∈ paths, ∀ n, owner (segments p) = some (.suite, n) → pathOf n ∉ always →
      ∃ u ∈ suites, u.name = pathOf n) ∧ ((units paths).map (·.name)).Nodup ∧
    (suites.map (·.name)).Nodup ∧ (commands.map (·.1)).Nodup := by
  simp only [problems, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs, -⟩, hn⟩, hr⟩, hc⟩, -⟩, -⟩, -⟩, -⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp n ho ha
    have := hs (pathOf n) (List.mem_filterMap.mpr ⟨(.suite, pathOf n), ?_, by simp⟩)
    · simpa using this
    · simp only [found, List.mem_filter, List.mem_eraseDups, List.mem_map, List.mem_filterMap]
      exact ⟨⟨(.suite, n), ⟨p, hp, ho⟩, rfl⟩, by simpa using ha⟩
  · by_contra h; simp [h] at hn
  · by_contra h; simp [h] at hr
  · by_contra h; simp [h] at hc

/-- **Every unit depends on every shared input.** -/
theorem shared_mem (hu : u ∈ units paths) :
    ∃ x, (unitName u.name, x) ∈ nodes paths ∧ sharedName ∈ x.deps ∧
      ∃ y, (sharedName, y) ∈ nodes paths ∧ ∀ p ∈ shared, textOf p ∈ y.deps := by
  refine ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩), List.mem_cons_self, _,
    List.mem_append_left _ List.mem_cons_self, fun p hp => List.mem_map_of_mem hp⟩

/-- No node of the table has the name of a tracked file, since those never start with a slash. -/
theorem nodes_slash (h : (n, x) ∈ nodes paths) : ['/'] <+: n.toList := by
  simp only [nodes, List.mem_append, List.mem_cons, List.mem_map, Prod.mk.injEq] at h
  rcases h with (⟨rfl, -⟩ | ⟨_, _, rfl, -⟩) | ⟨_, _, rfl, -⟩ <;>
    simp [sharedName, commandName, unitName]

/-- **A unit's view holds a tracked file exactly when its key covers the file**, as a module or as text. So
what the view leaves out is what `Check.sees` says the verdict does not depend on. -/
theorem mem_plan {i : Input} (hi : input n r m = some i) (p : String) :
    (∃ x ∈ plan paths i, x.path? = some p) ↔ p ∈ paths ∧ (Reach r m p ∨ Reach r m (textOf p)) := by
  have reached (x : String) : (Std.HashSet.ofList (i.2.map (·.1))).contains x = true ↔ Reach r m x := by
    simp only [Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, mem_input hi]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => (input_isSome_of_reach hi h).imp fun _ e => ⟨h, e⟩⟩
  simp only [plan, List.mem_append, List.mem_filterMap, List.mem_map, or_and_right, exists_or]
  constructor
  · rintro (⟨x, ⟨q, hq, hx⟩, hp⟩ | ⟨x, ⟨c, -, rfl⟩, hp⟩)
    · split at hx
      · next h => cases hx; cases hp; exact ⟨hq, .inl ((reached _).mp h)⟩
      · split at hx
        · next h => cases hx; cases hp; exact ⟨hq, .inr ((reached _).mp h)⟩
        · cases hx
    · cases hp
  · rintro ⟨hp, h⟩
    refine .inl ?_
    by_cases hs : Reach r m p
    · exact ⟨.source p, ⟨p, hp, by simp [(reached p).mpr hs]⟩, rfl⟩
    · have ht := h.resolve_left hs
      refine ⟨.text p, ⟨p, hp, ?_⟩, rfl⟩
      have : (Std.HashSet.ofList (i.2.map (·.1))).contains p = false := by
        simpa using mt (reached p).mp hs
      simp [this, (reached _).mpr ht]

/-! ## The report -/

/-- The units that a pull request leaves alone: each has a key, and the base has the same one. -/
def same (base head : String → Option String) (us : List Entry) : List Entry :=
  us.filter fun u => (head u.name).isSome && base u.name == head u.name

theorem mem_same_iff : u ∈ same base head us ↔
    u ∈ us ∧ ∃ k, head u.name = some k ∧ base u.name = some k := by
  simp only [same, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists]
  constructor
  · rintro ⟨hu, ⟨k, hk⟩, e⟩; exact ⟨hu, k, hk, e.trans hk⟩
  · rintro ⟨hu, k, hk, e⟩; exact ⟨hu, ⟨k, hk⟩, e.trans hk.symm⟩

/-- The time of `us` in minutes, to a tenth. -/
def minutes (us : List Entry) : String :=
  let tenths := ((us.map (·.ms)).sum + 3000) / 6000
  s!"{tenths / 10}.{tenths % 10}"

/-- The folder that a line of the report counts a unit under. -/
def group (u : Entry) : String :=
  match segments u.name with
  | "check" :: _ => "check"
  | segs => pathOf (segs.take 2)

/-- The report as Markdown, and one line that a script can collect. `keyless` have no key. -/
def report (us kept keyless : List Entry) : List String :=
  let line (name : String) (all some : List Entry) :=
    s!"| {name} | {all.length} | {some.length} | {minutes all} | {minutes some} |"
  let moved := us.filter fun u => !kept.any (·.name == u.name)
  ["### What a cache per CI unit would skip", "",
    "A unit counts as unchanged when neither it nor anything it depends on differs from the base commit. " ++
      "Of these, CI skips the ones that main's ledger holds a pass of (plan/ci-cache.md).", "",
    "| Units | All | Unchanged | Test minutes | Unchanged |", "|---|---|---|---|---|"] ++
    ((us.map group).eraseDups.map fun g =>
      line s!"`{g}`" (us.filter (group · == g)) (kept.filter (group · == g))) ++
    [line "**Total**" us kept, "",
      s!"Changed: {", ".intercalate ((moved.take 40).map fun u => s!"`{u.name}`")}" ++
        (if moved.length > 40 then s!" and {moved.length - 40} more" else "")] ++
    (if keyless.isEmpty then [] else
      [s!"No key, so they always run: {", ".intercalate (keyless.map fun u => s!"`{u.name}`")}"]) ++
    ["", s!"units-report units={us.length} unchanged={kept.length} ms={(us.map (·.ms)).sum} \
      unchanged_ms={(kept.map (·.ms)).sum} keyless={keyless.length}"]

end MitosGate.Workflow.Units
