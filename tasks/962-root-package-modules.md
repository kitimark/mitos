# tasks/962-root-package-modules.md

phase: n/a (milestone 15, Module system everywhere; issue #962)
goal: the root `lakefile.toml` sets `requiresModuleSystem = true` and no `allowNonModules`; `lake build mitos-gate mitos-test +MitosGate.Land.Fifo.Fixtures` logs no module-system warning; every Lean file of the root package's libraries is a module except the two lock fixtures of owner decision 2; every audit reads what it reads at 529fc0f8, now from a probe in `lake test`; every check, case, theorem and `expect` line is at least as strong as at 529fc0f8, except what owner decisions 1 and 2 settle
statement: none (tooling task)
touches: per row, in Design (rows), `modules:`
must_not_touch: statements.lock, models.lock, core/, run/, eval/, examples/, .github/, gate/vendor/, the root lean-toolchain and lake-manifest.json, plan/, models
checks: build, imports, lock, cheats (CI), `lake test` (every suite; per row also the suites its Phase D names, alone), runlog, pre-pr-check
budget: A 8 iterations · 6h wall; B 12 · 10h; C 6 · 4h; D 3 · 2h; tokens not metered. Build budget for every row: one heavy build at a time across all agents, `timeout 2400` on each `lake build`, `timeout 3000` on each `lake test` and `--jobs 1` locally; no local cheat corpus (CI runs it); no mutant beyond the Phase D list.
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

[#962](https://github.com/kitimark/mitos/issues/962), part of
[milestone 15](https://github.com/kitimark/mitos/milestone/15): every Mitos package sets
`requiresModuleSystem = true`, none sets `allowNonModules`, and no build fails on Lake's warning
(no `--wfail`). Prior art: #954 (the core and 31 gate files), the #967 design
(`tasks/967-mutants-modules.md`, its "what each file can see" table and its owner-decision form),
#961 (b) and (d), and `docs/process.md` lines 191 to 209.

At 529fc0f8, `gate/` and `gate-test/` (without `gate/vendor/`) hold 113 Lean files: 34 modules
and 79 files without a module header (a header check that skips comments gives the same split).
The vendored L4YAML is 21 modules: each file starts with a copyright comment, then `module`. Of
the 79:

- 53 import no audit and no lock fixture: 32 in `gate/`, 21 in `gate-test/` (the list is under
  row A). They hold 11 `#guard`, 535 theorems, 106 examples and no `#eval`.
- 26 cannot move without a design:
  - 7 audits that walk their own import closure in a build-time `#eval`: `gate/MitosGate/Watch.lean`,
    `SuitesAudit.lean`, `Yaml.lean`, `Sandbox.lean`, `CheatsRun.lean`, `CheatsFixture.lean`,
    `LandCloses/Fixtures.lean` (78 `#guard`, 74 theorems, 11 `#eval`, 10 of which read the
    environment);
  - the lock's cases `LockCases.lean` (one `run_cmd`) and two fixtures, `LockFixture.lean` and
    `LockFixtureMeta.lean` (43 theorems, one `run_cmd`), beside `LockFixtureModule.lean`, a module;
  - 16 importers: `WatchCli`, `SuitesCli`, `LandClosesCli`, `Workflow/Pins`, `Workflow/Placement`,
    `WorkflowCli`, `BuiltScan`, `gate/Main.lean`, and in `gate-test/MitosGateTest/`
    `Suite/CheatsRunner`, `Suite/CiLogSanitize`, `Suite/ModelFiles`, `Suite/ChildTimeout`,
    `Suite/BuiltCheck`, `Registry`, `Fixtures`, `Main` (25 theorems, 33 examples).

The first draft was grounded on 19e748a7. Since then main gained gate 2's built check (#461,
d36f0a1b): `gate/MitosGate/Built.lean`, a module, and two files without a module header that
import `Sandbox`, `gate/MitosGate/BuiltScan.lean` (which `gate/Main.lean` imports) and
`gate-test/MitosGateTest/Suite/BuiltCheck.lean` (which `Registry` imports). Both are B's importers,
and the counts above include them. The owner closed #977, a library of its own for the gate files
without a module header: the package moves to the module system whole, with no interim library.

## Design

depth: build. The sketch (below) type-checks with the 4.36.0 `lean` against the 19e748a7 sources,
and its runs are listed under "What each file sees". `Sandbox.lean`, the one audit file that main
changed since, was probed again at 529fc0f8, and the discovery of `AuditRun` was probed on the
planted forms of item 7. Nothing that imports Mathlib or Batteries was built (no Mathlib build
here), so `Watch`, `SuitesAudit`, `CheatsRun` and `CheatsFixture` were not converted; see Open
questions.
revisit_when: B and C start after 962-A merges (they import A's files as modules); D after B and
C merge. A file without a module header that main adds under `gate/` or `gate-test/` before a row
merges goes to that row by the row rule (A if its closure holds no audit and no lock fixture, B if
it holds an audit), and the row's builder recomputes the counts. If #967's PR merges first, D's
text for lines 199 to 209 drops the `eval/mutants` warnings (Doc lines).

rows (four issues, one task file; the root files the issues, each linking its row here; #962
stays the umbrella and D's PR closes it; all four rows are trust infrastructure, so the owner
merges each):

| Row | Issue title | What it ships | Depends on | Role |
|---|---|---|---|---|
| 962-A | Root package on modules: the 53 files that import no audit | the 53 files as modules, header lines only | none | PR owner, hard (trust infrastructure) |
| 962-B | Root package on modules: the audits run in `lake test` | `AuditView`, `AuditRun`, suite `Audits`, the Yaml guard probe; the 7 audits and 14 importers as modules | A | PR owner, hard |
| 962-C | Root package on modules: the lock's cases as a suite | suite `LockCases`; the 3 fixtures in a library of their own, `LockFixtures` | A | PR owner, hard |
| 962-D | Root package on modules: the key | `Fixtures.lean` and `MitosGateTest/Main.lean` as modules; the key; the fixtures' docs | B, C | PR owner, hard |

Each issue body: the row's line above, a link to this file's row (`modules:` entry and Phase D
items), its part of the threat model, and "Owner merges (trust infrastructure)".

modules:

- 962-A: the 53 files below. Each gets `module`, `public import` for each import, and a section
  after the header that runs to the file's end. Default `@[expose] public section`, as #954's
  files (`gate/MitosGate/Imports.lean`). Where the build needs it, and only there:
  - `public section` without `@[expose]`, when an exposed body names a private declaration or a
    structure with a private constructor derives an instance (main's `Accept.lean`, `RunLog.lean`
    and `Watch/Wake.lean` use it). Probed: `Yaml/View.lean` and `Lock.lean` need it (with
    `@[expose]`: `Unknown identifier indexed`, `Unknown identifier declaredBySource`);
  - `@[no_expose]` on one definition (probed on `CtorIdx.lean`: `implMirrors` and `kernelOk`);
  - `meta import M` when a `#guard`, `#eval` or `elab` of the file runs code of `M` at build time;
  - `import all M`, after `public import M`, when a `decide` or `rfl` of the file reduces a body
    that `M` does not expose; `M` may be a toolchain module. Probed: `Lock/Canon.lean` needs
    `@[expose] public section` (its `rfl` theorems unfold `canon`) and `import all Init.Prelude`
    (its `example` at line 411 reduces `Name.beq`).
  No other line changes: no proof, no statement, no `#guard` text (A-D3).
  gate/MitosGate/: `CheatsAggregate`, `CheatsPlan`, `CheatsRecord`, `CheatsSlot`, `ContentId`,
  `CtorIdx`, `ImportsCli`, `Land/Fifo`, `Land/Fifo/Fixtures`, `Land/OwnerCommand`, `LandCloses`,
  `LandViewCli`, `Lock`, `Lock/Canon`, `ShardAggregate`, `Snapshot/Fields`, `Snapshot/Types`,
  `SnapshotCli`, `Speech/Stamp`, `SuitesRecord`, `SuitesVerify`, `Watch/Deliver/Move`,
  `Watch/Deliver/Report`, `Watch/Gh`, `Watch/Render`, `Workflow/AppTokenPins`, `Workflow/CiPins`,
  `Workflow/ComparatorPins`, `Workflow/LandCommandPins`, `Workflow/PinNode`, `Workflow/Select`,
  `Yaml/View` (32). gate-test/MitosGateTest/: `Driver`, `Plan`, `Suite`, `Workspace`, and in
  `Suite/`: `AcceptRecord`, `CheatsShard`, `Driver`, `Imports`, `Judgment`, `LandCloses`,
  `LintAllowlist`, `LintRatchet`, `LockHeader`, `LockMeaning`, `OutcomeKernels`, `Reachability`,
  `SuitesVerify`, `SuitesVerifyGateTests`, `WatchAudit`, `WatchCli`, `YamlViewProperty` (21).
- 962-B:
  - `gate/MitosGate/AuditView.lean` (new, about 60 lines, sketch below): which environment an
    audit may read. `Refusal`, `check` and its three theorems, `PrivateView` (private
    constructor), `PrivateView.current`. Layout: `gate/MitosGate/Imports.lean` (types, pure
    functions, theorems in one module).
  - `gate/MitosGate/AuditRun.lean` (new, about 200 lines, sketch below): how audits are found and
    run. `table`, `marker`, `probeLines`, `judge`, `mentions`, `takesView`, `domainsOf`,
    `gateRoots`, `inRoots`, `Entry`, `entriesOf`, `runsAtImport`, `entries`, `viewModule`,
    `isAudit`, `auditsOf`, `initializersOf`, 11 theorems, and `Fixture` (2 theorems, 7 `#guard`s).
    Layout: `gate/MitosGate/SuitesVerify.lean`.
  - `gate-test/MitosGateTest/Suite/Audits.lean` (new, about 300 lines): discovery in the driver's
    process over `Main` and `MitosGateTest.Main`, one probe per `table` entry, the Yaml guard
    probe, and the planted cases (Fixtures and cases). Layout: `Suite/WatchAudit.lean`, whose
    `elaborate`, `failsWithOne` and `errorMatches` it reuses.
  - The 7 audits become modules. In each, the `#eval` that reads the environment becomes the
    body of one public function of type `AuditView.PrivateView → CoreM Unit`, in its current
    text, except Watch's:
    `MitosGate.WatchAudit.auditedStatements`, which keeps its result (`CoreM (Array Name)`, the
    statements that WatchAudit's probe prints), gains the argument, and loses the `#eval` that
    discards its result; `MitosGate.SuitesAudit.audit` (exists; gains the argument),
    `MitosGate.Yaml.audit`,
    `MitosGate.Sandbox.audit`, `MitosGate.CheatsRun.audit`, `MitosGate.CheatsFixture.audit` (in
    `namespace MitosGate.CheatsFixture` after `end MitosGate.CheatsAggregate`, since the file's
    namespace is that of the module `CheatsAggregate`), `MitosGate.LandCloses.Fixtures.audit`
    (`def Fixtures.audit`). Each file also gets `public import MitosGate.AuditView`. Probed:
    - `Sandbox.lean`: `public section` (its `AbsPath` has a private constructor and derives
      `BEq, Repr`); its 7 `#guard`s and its IO `#eval` stay and run at build time, the `#eval`
      with `meta import Lean.CoreM` beside `public import Lean.CoreM`. Probed again on 529fc0f8's
      file (gate 2's `reader` policy added): the same header lines build it, its audit passes
      from a probe, and a module probe is refused with the module-header text.
    - `LandCloses/Fixtures.lean`: `@[expose] public section` and `import all
      MitosGate.Base.Text` (its 34 `decide +kernel` theorems reach `parseNat`, `@[no_expose]` in
      `Base/Text.lean`; `import all MitosGate.LandCloses` is not needed); 24 to 26 s and about
      990 MB to elaborate, three runs.
  - `gate/MitosGate/Yaml.lean` (892 to 639 lines; probed whole): `public section`; `public import`
    of its 13 imports and of `MitosGate.AuditView`; `meta import L4YAML.Parser.Composition` and
    `meta import MitosGate.Yaml.View`, which its 69 build-time `#guard`s need. Lines 614 to 636
    become `def audit (_ : AuditView.PrivateView) : CoreM Unit`. Lines 513 to 540 (the first
    guard `#eval`) and 638 to 890 (the planted declarations, the two `implMirrors` `#guard`s,
    `elabAudit`, `audit_tag_lookalike`, the other two guard `#eval`s and `auditSlow`,
    `auditFast`, `auditSlow_eq`, `auditSource`, `auditTwin` and their two theorems) move to the
    probe below. The 15 names the probe calls drop `private`: `safetyReasons`,
    `overrideReasons`, `CompiledAudit`, `statesSwap`, `standardAxioms`, `proofReasons`,
    `compiledReasons`, `vendorCSimpSources`, `vendorDecl`, `auditReach`, `rawCtorIdx`,
    `tagReader`, `litZero`, `installCtorIdx`, `installRootTag`. `VendorFacts` (6 `Lean.Name`
    fields) and `vendorFacts` are added: the parser's names that the guards read, spelled only
    here, so a renamed parser declaration breaks this file's build.
  - `gate-test/probes/YamlGuards.lean` (new, 298 lines, not a module, in no Lake library; owner
    decision 2): `import MitosGate.Yaml`, `namespace MitosGate.Yaml`, the moved text, whose 12
    mentions of the parser now read `vendorFacts` (`vendorFacts.sampleType`,
    `vendorFacts.root ++ `Fixture` and so on), and a last `#eval IO.println "yaml guards
    passed"`. The suite runs it with `lean`. It must stay without a module header: a module
    sees every imported theorem as an axiom, and two guards read imported theorems as theorems.
    Probed as a module with `import all MitosGate.Yaml`, `meta import MitosGate.Yaml`, `public
    import Lean.Elab.Command`, `elabAudit` marked `meta`, and `auditSlow`, `auditFast` and
    `auditSlow_eq` public (a module refuses `@[csimp]` on a private declaration, fact 4): every
    guard runs, and the vendor guard fails with
    `audit guard: L4YAML.Scanner.scanDoubleQuoted csimp reasons [csimp L4YAML.Scanner.scanDoubleQuoted_eq_fast is not a theorem] … want []`.
    `import all` is not transitive (fact 1), and `import all L4YAML.Scanner.ScalarFast` in
    `gate-test/` would break the seam rule (item 11); probed anyway, it moves the failure to the
    next guard: `csimp Nat.add_comm is not a theorem`, a toolchain theorem. A file without a
    module header cannot name a private declaration of its import and cannot `import all`
    (fact 9), hence the 15 public names.
  - `SuitesAudit.lean`: imports `MitosGate.AuditView` and `MitosGate.AuditRun`; `auditedRoots`
    gains both, `fixtureRoots` gains `MitosGate.AuditRun.Fixture`. `AuditRun.table` spells the
    audits with single backticks, so `AuditRun` imports no audit and no cycle forms; discovery's
    equality catches a renamed audit.
  - The 14 importers that need only the audits: `WatchCli`, `SuitesCli`, `LandClosesCli`,
    `Workflow/Pins`, `Workflow/Placement`, `WorkflowCli`, `BuiltScan`, `gate/Main.lean`,
    `Suite/CheatsRunner`, `Suite/CiLogSanitize`, `Suite/ModelFiles`, `Suite/ChildTimeout`,
    `Suite/BuiltCheck`, `Registry` (which also registers `Suite.Audits`): header lines as in A,
    and `gate/Main.lean`'s `def main` becomes `public def main` (#961 (b): in a module, a private
    `main` lets the linker take the toolchain's `main`, `docs/process.md` lines 204 to 207). Their
    imports stay, so every audit module stays in the closure of `Main` or `MitosGateTest.Main`,
    where discovery and `Reachability` look. `BuiltScan` and `Suite/BuiltCheck` import `Sandbox`;
    `BuiltScan`'s own `importModules (loadExts := false)` reads a judged plugin, not the gate, and
    is unchanged.
  - `Suite/WatchAudit.lean`: its probe calls
    `MitosGate.WatchAudit.auditedStatements (← MitosGate.AuditView.PrivateView.current)`; the case
    "Watch.lean runs the audit when it is built: a copy with an axiom planted does not build" and
    its helper `withAxiom` go (owner decision 1), and so does the claim at lines 11 and 12 of its
    module doc (Doc lines).
  - `docs/process.md`: the `lake test` row (line 167) names `Audits`; the paragraph at lines 191
    to 197 no longer lists the audits (Doc lines).
- 962-C:
  - `gate/MitosGate/LockFixture.lean` → `gate-test/LockFixtures/Plain.lean`,
    `LockFixtureMeta.lean` → `gate-test/LockFixtures/Meta.lean`, `LockFixtureModule.lean` →
    `gate-test/LockFixtures/Module.lean`, each a `git mv` with no byte changed. Module names
    `LockFixtures.Plain`, `.Meta`, `.Module`; the namespaces inside stay `MitosGate.LockFixture…`,
    so every case keeps its names, and only the module part of the 6 private names changes. The
    root `LockFixtures` keeps Lake from resolving them through the `MitosGate` library.
  - `lakefile.toml`: `[[lean_lib]] name = "LockFixtures"`, `srcDir = "gate-test"`,
    `roots = ["LockFixtures.Plain", "LockFixtures.Meta", "LockFixtures.Module"]`, and
    `mitos-test`'s `needs` gains `"LockFixtures"`. Layout: the `LintLibraries` entry.
  - `gate-test/MitosGateTest/Suite/LockCases.lean` (new, module, about 270 lines; sketch
    type-checked and run): `plainRoot`, `metaRoot`, `moduleRoot`, `Fixture`, `fixtures`,
    `isModuleOf`, `kindProblem`, `kindFindings`, and `findings`, which is the `run_cmd` body of main's
    `gate/MitosGate/LockCases.lean` with its lists and failure texts unchanged; only its monad
    (`IO`), the three roots it imports and the last lines (return the failures instead of
    throwing) change. The suite expects no kind problem from `kindFindings` and `findings`
    empty. Layout: `Suite/LockHeader.lean`.
  - `gate/MitosGate/LockCases.lean` is deleted; `gate-test/MitosGateTest/Fixtures.lean` drops its
    import; `Registry.lean` registers `Suite.LockCases`.
  - `docs/process.md`: the `lake test` row names `LockCases`; the paragraph's fixture sentence.
- 962-D: `lakefile.toml` (`requiresModuleSystem = true`, package level, after `testDriver`);
  `gate-test/MitosGateTest/Fixtures.lean` and `Main.lean` (header lines, and `public def main`);
  a module doc in `gate-test/LockFixtures/Plain.lean` and `Meta.lean`, in place of the
  `docs/process.md` edit of Doc lines, which #1058 superseded (Build notes, 962-D).

types (B and C; text in the sketch):

```lean
-- MitosGate.AuditView
public inductive Refusal | moduleHeader | noExtensions
public def check (isModule : Bool) (csimpEntries : Nat) : Except Refusal Unit
public structure PrivateView where
  private mk ::
  env : Environment
public def PrivateView.current : CoreM PrivateView   -- check on getEnv, or throwError (render)

-- MitosGate.AuditRun
public def table : List Name                            -- the 7 audits, closed list
public def marker (fn : Name) : String
public def probeLines (imports : List Name) (fn : Name) : List String
public def judge (fn : Name) (exitCode : UInt32) (stdout : String) : Bool  -- decide (exit 0 ∧ stdout = marker line)
public def mentions (c : Name) : Expr → Bool            -- c anywhere in the expression
public def takesView (domains : List Expr) : Bool       -- some domain mentions PrivateView
public def domainsOf (type : Expr) : MetaM (List Expr)  -- every argument type, unfolded, in whnf
public def gateRoots : List Name                        -- [Main, MitosGate, MitosGateTest]
public def inRoots (roots : List Name) (m : Name) : Bool
public structure Entry where module name : Name; isTheorem : Bool; domains : List Expr; runsAtImport : Bool
public def entriesOf (roots : List Name) (mods : List (Name × Array ConstantInfo)) (doms : Name → List Expr) (runs : Name → Bool) : List Entry
public def runsAtImport (env : Environment) (n : Name) : Bool
public def entries (roots : List Name) (env : Environment) : IO (List Entry)
public def viewModule : Name                            -- MitosGate.AuditView
public def isAudit (e : Entry) : Bool                   -- not a theorem, not viewModule, takesView
public def auditsOf (es : List Entry) : List (Name × Name)
public def initializersOf (es : List Entry) : List Name
-- the audits found and not in `table`, and the reverse: core's `found.removeAll table` and
-- `table.removeAll found`, no function of their own

-- MitosGate.Yaml (seam file)
public structure VendorFacts where root sampleType enumType generatedCtorIdx csimpSource csimpTarget : Lean.Name
public def vendorFacts : VendorFacts

-- MitosGateTest.Suite.LockCases
public structure Fixture where root : Name; isModule : Bool   -- Lean's `ModuleData.isModule`
public def fixtures : List Fixture
public def isModuleOf (root : Name) : IO (Option Bool)   -- the root's `.olean` alone (962-C)
public def kindProblem (f : Fixture) (got : Option Bool) : Option String
public def kindFindings (fs : List Fixture := fixtures) : IO (List (Fixture × Option String))
public def findings : IO (List String)
```

statements (plain theorems, all proved in the sketch): `AuditView.check_eq_ok_iff`,
`check_module`, `check_noExtensions`; `AuditRun.probeLines_eq`, `judge_eq_true_iff`,
`mentions_const`, `mentions_app`, `mentions_forallE`, `takesView_iff`, `inRoots_iff`,
`mem_entriesOf`, `isAudit_iff`, `mem_auditsOf`, `mem_initializersOf`;
`Suite.LockCases.kindProblem_eq_none_iff`. Eight of them are proved by a lemma of Lean's core
library, or by `simp` over such lemmas; "What the proofs reuse" below lists each.

reuse: `MitosGate.Lock.importRoot` and its `ImportedRoot` (private level, no extensions, no
initializer run) for discovery and for the lock's fixtures; `Suite.WatchAudit.elaborate`,
`failsWithOne` and `errorMatches` for every probe case; `Workspace.runProc` with its `env` argument
for the planted modules' `LEAN_PATH`; SuitesAudit's init test (`getInitFnNameFor?`,
`isIOUnitInitFn` and the two builtin forms) as `runsAtImport`; the `LintLibraries` lakefile entry
as the layout of `LockFixtures`; Lean's own `ModuleData.isModule : Bool` as a fixture's kind, with
no type of its own; core's `List.removeAll` for the audits found and not listed and the reverse;
core's list and `decide` lemmas as the proofs of the list functions' theorems ("What the proofs
reuse", below).

fixtures: see "Fixtures and cases" below.

threat_model: see "Threat model" below; the PR of each row states its own part of both lists
before its first review.

cut_line: A ships only header lines; B ships the audit machinery, the Yaml split and every file
that needs only the audits; C ships the lock's cases and fixtures; D ships the key and the last
two headers. No row changes what an audit checks: the walks, scans, guards and case lists move or
keep their text. If B nears a third round, its split line is: B1 = `AuditView`, `AuditRun`,
`Suite/Audits`, the 7 audits as modules, the Yaml probe, `Registry`, the five `Suite/*` importers
and `BuiltScan` (a module `Suite/BuiltCheck` cannot import it otherwise, fact 2); B2 = the other
six `gate/` importers and `gate/Main.lean`.

deferrals:
- #961 (d), a library of its own for the gate files without a module header: not built; the
  owner closed #977, which built it. After B and C no file of `gate/MitosGate/` or
  `gate-test/MitosGateTest/` is without a module header; the two lock fixtures that stay so live in
  `LockFixtures` (row C).
- #961 (b), a private `main`: B and D declare `public def main` in both roots and Phase D runs both
  binaries; the CI pin (below) is the follow-up.
- Follow-up issue (filed by the root): pin, as `.github/scripts/run-boundary.sh` pins them for
  `run/`, the root `lakefile.toml`'s key, the absence of `allowNonModules`, and `_lean_main` in the
  compiled C of `mitos-gate` and `mitos-test`. It touches `.github/`, which no row here may.
- Follow-up issue (filed by the root): Watch's `otherCode`, SuitesAudit's `otherCode` and Yaml's
  `overrideReasons` repeat one code walk with lists that drift (Watch's omits `builtin_init`), and
  `standardAxioms` is written out in 7 files. One shared walk would serve all; it changes what an
  audit checks, so it is not in this issue. Yaml's missing `init` refusal is already #760.
- The module-system warnings of `eval/*` and `examples/acme` stay with milestone 15's other
  issues, the three that D adds in `eval/mutants` included (#967; Doc lines).

owner_decisions:
  1. The audits, the Yaml guards and the lock's cases run in `lake test`, not in `lake build`.
     - What goes: today each audit file's environment-reading `#eval`, Yaml's three guard
       `#eval`s and LockCases' `run_cmd` run when the gate is built, so a gate that fails one
       does not build. WatchAudit pins that with the case "Watch.lean runs the audit when it is
       built: a copy with an axiom planted does not build" and its helper `withAxiom`; both go.
       After B and C the checks run in the suites `Audits` and `LockCases`, which CI runs on
       every PR in the `lean-tests-0` lane before `prove`; `lake build` alone no longer runs
       them. Replaced by `discoveryFindsExactlyTheTable`, `everyTableAuditPassesOnTheGate`,
       `yamlGuardsPass`, `everyFixtureHasItsKind` and `lockCasesHold`.
     - What stays at build time: every `#guard` and theorem of the audit files (A, B-D2), and
       Sandbox's IO `#eval`, which reads no environment.
     - Rule: kitimark-mode, Rounds: a check that the diff removes or weakens blocks as a spec
       change for the user (references/pr-owner.md, step 5); and What stays with the user, Trust
       infrastructure (`gate/`, `gate-test/`: what CI checks).
     - Recommended: accept. From a module, an audit sees only the exported view (no private
       declarations, no proofs, no hidden bodies, no `@[init]` entries, no declaration ranges),
       and Lake does not rerun a module when only a private part of an import changes. The probe
       sees all of it and runs on every `lake test`. Probed: with a `sorry` in a Sandbox theorem
       or in Yaml's `read_size`, the module builds with a warning and the probe fails.
     - If the owner says no: the 7 audits, LockCases and their importers stay without a module
       header, the key cannot be set without warnings, and #962 stays open in milestone 15.
  2. Three Lean files of the repository stay without a module header:
     `gate-test/LockFixtures/Plain.lean` and `Meta.lean`, the lock's fixtures for files without
     one, in the library `LockFixtures`; and `gate-test/probes/YamlGuards.lean`, in no library.
     - Why each: the lock must keep its cases on files without a module header while `core/` can
       still hold one (its key only warns), and these hold the 115 listed and unlisted names and
       the meta checks; they import only `Init` and `Lean`, so the key logs nothing for them
       (Lake warns only at an import of a module whose library has the key). The Yaml guards
       read imported theorems, which a module sees as axioms: probed as a module with `import
       all MitosGate.Yaml`, the vendor guard fails (`csimp
       L4YAML.Scanner.scanDoubleQuoted_eq_fast is not a theorem`), and the `import all` of the
       parser's module that would restore it is barred from `gate-test/` by the seam rule (and,
       probed anyway, the next guard fails on `Nat.add_comm`). Lake never builds the probe, so
       the key logs nothing for it either.
     - Rule: kitimark-mode, references/root.md, Needs you: a call that changes the goal
       (milestone 15 asks for every file on the module system); and Rounds: dropping the
       fixtures or the guards would weaken a check.
     - Recommended: keep all three.
     - If the owner says no to the fixtures: C deletes the two fixtures and their cases, and the
       follow-up that pins the key also refuses a core file without a module header. If the
       owner says no to the probe: the guards stay in `Yaml.lean` as part of
       `MitosGate.Yaml.audit`, in their current order, and `auditSlow`, `auditFast` and
       `auditSlow_eq` become public (a module accepts `@[csimp]` only on a public declaration),
       so the shipped gate keeps the planted declarations and exports one fixture `csimp` entry.
  The four PRs also change `lakefile.toml`, `gate/`, `gate-test/` and `docs/process.md`, which
  What stays with the user keeps, so the owner merges each. That is a merge rule, not a decision.

### What each file sees

Probed on the 4.36.0 toolchain, in a scratch copy of the 19e748a7 sources (no Mathlib), and for
fact 11 and `Sandbox.lean` on 529fc0f8's:

1. A file without a module header is elaborated with
   `importModules (level := .private) (loadExts := true)` (`Lean/Elab/Import.lean`, lines 150 to
   156): every part of every import. A module imports at `.exported`: no private declarations,
   unexposed bodies and theorem values become axioms, no `@[init]` entries, no declaration
   ranges; `extern` and `implemented_by` on public declarations, the csimp map and imported
   initializers stay. `import all M` restores one module's private part and is not transitive.
2. A module cannot import a file without a module header (`cannot import non-module X from
   module`, `Lean/Environment.lean` line 2484). So every importer of an audit waits for that audit.
3. Lake traces a non-module importer by every artifact of an import, `.olean.private` included,
   and a module's plain import by the exported ones only (`Lake/Build/Module.lean`,
   `ModuleImportInfo.addImport`): a build-time audit in a module would not rerun when only a
   private body or a proof changed, and CI builds incrementally from main's cache.
4. `@[csimp]` needs a public declaration in a module (`ensureAttrDeclIsPublic`). On the real
   `Yaml.lean` as a module: `error: Cannot add attribute [csimp]: Declaration
   _private.MitosGate.Yaml.0.MitosGate.Yaml.auditSlow_eq must be public`.
5. Build-time evaluation of imported code in a module needs `meta import` of its module.
   `Yaml.lean`'s 69 `#guard`s fail with `Could not find native implementation of external
   declaration 'MitosGate.Yaml.allowedChar'` until `meta import MitosGate.Yaml.View` and `meta
   import L4YAML.Parser.Composition`; Sandbox's IO `#eval` fails with `Invalid meta definition
   _eval, Lean.Core.instMonadLiftIOCoreM is not accessible here` until `meta import Lean.CoreM`.
   Code of the module itself needs nothing. Mutating one Yaml `#guard` or Sandbox's expected NUL
   text fails the module's build: they still run.
6. `@[expose] public section` is refused where an exposed body names a private declaration
   (`Yaml/View.lean`: `indexed`, `branchLeaves`) or where a structure with a private constructor
   derives (`Sandbox.lean`: `cannot use deriving ... @[expose] with AbsPath`). `public section`
   builds both.
7. A module cannot reduce, by `rfl` or `decide`, a body its imports do not expose, the
   toolchain's included: ``(`u : Lean.Name) == `u = true := rfl`` fails in a module and holds in
   a file without a header (`Name.beq`, `Init.Prelude`). `import all Init.Prelude` restores it;
   `Lock/Canon.lean` needs it, and `LandCloses/Fixtures.lean` needs `import all MitosGate.Base.Text`.
8. Lean resolves a module root once per search path (`Lean/Util/Path.lean`, `findOLean`). With a
   planted folder that holds `MitosGate/Planted/K5.olean` first on `LEAN_PATH`, a probe fails with
   `object file '<planted>/MitosGate/Sandbox.olean' of module MitosGate.Sandbox does not exist`;
   second, the planted module is the one not found. Named `PlantedK5`, with `namespace
   MitosGate.Sandbox` inside, the Sandbox audit refuses it: `MitosGate.Sandbox.plantedK5 depends on
   the axiom sorryAx`. So every planted module is named outside `MitosGate`, and its declarations
   sit in the namespace the audit scans by name.
9. A file without a module header cannot name a private declaration of an import (`Unknown
   identifier`), and `import all` there is refused (`cannot use import all without module`).
10. `lean` runs imported initializers before a probe's `#eval` (a planted `initialize
    IO.println "INIT RAN"` prints first); `Lock.importRoot` runs none and still lists it: on
    `PlantedInit`, `initializersOf` gives the planted `plantedRef` and the hygienic unit
    initializer, and nothing is printed.
11. `Meta.forallTelescopeReducing` and `whnf` run on an environment that `Lock.importRoot` loaded
    without extensions, and unfold aliases there. On a planted module `PlantedForms`, `isAudit`
    finds a definition whose type is an alias of `PrivateView → CoreM Unit`, one whose argument
    is an alias of `PrivateView`, results `CoreM PUnit` and `CoreM (Array Name)`, a defaulted
    argument before or after the view, an implicit argument, `Option PrivateView`, a `do` body
    with loops and closures over the view (no auxiliary constant of it is found), and a
    structure that holds a view, at its constructor and recursors (`Holder.mk`, `Holder.rec`, …).
    It finds no `CoreM` function without a view, no function that takes that structure, and no
    theorem over views. The probe text runs the found definitions, except three that fail to
    elaborate, so their probes fail: a defaulted argument before the view (the view lands on it),
    an implicit argument (`don't know how to synthesize implicit argument`), and `Holder.mk`.
    Unfolding with `forallTelescope` instead misses the alias of the function type, and reading
    only the first argument misses the view after a defaulted one. On 529fc0f8's `Sandbox` as a
    module, discovery finds `MitosGate.Sandbox.audit` and nothing else among the 435 constants
    under the roots.

| What an audit reads | today: a file without a header | from a module | the probe (no header, `lean`) | `importModules` without `loadExts` |
|---|---|---|---|---|
| private declarations | all | none | all | all |
| definition bodies | all | exposed ones only | all | all |
| theorems | with values | axioms without value | with values | with values |
| `@[init]` entries | all | dropped | all | all |
| declaration ranges | all | dropped | all | all |
| csimp map | built | built | built | empty |
| `env.header.isModule` | false | true | false | false |
| imported initializers run | yes | yes | yes | no |

End to end in the scratch: `AuditView` and `AuditRun` build (16 theorems, 7 `#guard`s); each of
`Sandbox`, `Yaml` and `LandCloses/Fixtures` builds as a module and its audit passes from a probe;
the Yaml guard probe prints `yaml guards passed` and exits 0, and with one expectation changed it
exits 1; the Sandbox audit from a module probe is refused with the module-header text;
discovery through `Lock.importRoot` finds a planted `MitosGate.Planted.Extra.audit` only when the
planted root is among the roots, and lists it as unlisted against `table`; the `LockCases` sketch
returns no finding and no kind problem on the moved fixtures.

### Threat model

The closed lists, written before any review. Each row's PR body states its part. "Stopped by"
names the theorem, case or check that refuses each item.

#### In scope

Row B, what an audit could miss under the module system, and the seams of the probe:

1. **Private declarations** of an imported module (a `private theorem` with `sorry`, a private
   `implemented_by`, a private `partial` callee) are absent from a module's view.
   Stopped by: every audit runs only in a probe, whose text has no module header
   (`probeLines_eq`), and takes a `PrivateView`, which `PrivateView.current` makes only when the
   environment is not a module's (`check_eq_ok_iff`, `check_module`).
   Cases: `privateSorryTheorem` (K2), `privateImplementedBy` (K1), `privatePartialCallee` (K7),
   `aModuleTriggerIsRefused`.
2. **Hidden bodies**: a code walk stops at a definition whose body the view lacks, so an `extern`
   or `implemented_by` behind it, or the callee of a `csimp` target, goes unread.
   Stopped by: as item 1. Cases: `externBehindAHiddenBody` (K3), `csimpTargetWithAPrivateCallee` (K6).
3. **Proofs**: a module sees an imported theorem as an axiom, so an audit that selects theorems by
   kind (`c.isTheorem`: Sandbox, CheatsRun, CheatsFixture, LandCloses/Fixtures, SuitesAudit's
   fixture roots) skips every imported theorem, one with `sorry` included.
   Stopped by: as item 1. Case: `anImportedSorryTheoremUnderAKindScan` (K5, CheatsFixture's audit).
4. **`@[init]` entries** of imported modules are dropped from a module's view, so the Watch,
   SuitesAudit and Yaml walks would read no `init`.
   Stopped by: as item 1. Case: `anInitOnAPublicOpaque` (K4).
5. **Declaration ranges**, which the Watch and SuitesAudit walks read to tell a compiler-made
   `_unsafe_rec` from one written by hand, are dropped from a module's view.
   Stopped by: as item 1. Case: WatchAudit's "the audit refuses a compiled body written by hand",
   which runs in a probe.
6. **An environment without its extensions** (an in-process `importModules` without `loadExts`):
   its csimp map is empty, so the csimp walks of SuitesAudit and Yaml would check nothing.
   Stopped by: `PrivateView.current` refuses an environment with no csimp entry
   (`check_eq_ok_iff`, `check_noExtensions`). Case: `anEnvironmentWithoutExtensionsIsRefused`.
7. **An audit that no probe runs**: a gate definition that takes a view and is missing from
   `table`, in any form (an alias of the function type or of `PrivateView`, any result type,
   defaulted or implicit arguments, the view at any argument, a gate structure that holds a
   view), or a `table` entry whose definition is gone or no longer takes a view.
   Stopped by: discovery over `Main` and `MitosGateTest.Main` (which `Reachability` makes cover
   every module under `gate/MitosGate/` and `gate-test/MitosGateTest/`): the union of the audits
   found in the two environments must equal `table` (at 529fc0f8 `Main`'s closure holds all 7
   audit files and `MitosGateTest.Main`'s holds 4). An audit is any definition outside
   `viewModule` one of whose argument types, unfolded and in weak head normal form
   (`domainsOf`, fact 11), names `PrivateView` (`isAudit_iff`, `takesView_iff`,
   `mentions_const`, `mentions_app`, `mentions_forallE`, `mem_entriesOf`, `inRoots_iff`,
   `mem_auditsOf`; the two differences are core's `List.removeAll`; `#guard`s pin `gateRoots`
   and `takesView`). A found definition that the probe text cannot call fails its probe (fact 11).
   Cases: `discoveryFindsExactlyTheTable`, `anUnlistedAuditFails`, `aMissingAuditFails`,
   `anAuditInAnotherFormIsFound`.
8. **Code that runs when a probe imports a gate module** (`initialize`, `builtin_initialize`,
   `@[init]`, `@[builtin_init]`): `lean` runs imported initializers before the probe's `#eval`, so
   one could print the marker and exit 0.
   Stopped by: discovery imports in the driver's own process without extensions, which runs no
   initializer, and the suite fails on any initializer of a gate module (`mem_initializersOf`).
   Cases: `noGateInitializer`, `aGateInitializerFails`. Probed (fact 10).
9. **A probe read wrong**: a probe passes only when `lean` exits 0 and prints the marker line and
   nothing else (`judge_eq_true_iff`; fixtures `aNonZeroExitFails`, `aSecondLineFails`); the
   Yaml guard probe likewise with `yaml guards passed`.
   Cases: `everyTableAuditPassesOnTheGate`, `anAuditThatThrowsFails`, `yamlGuardsPass`.
10. **A build-time check left in a module** (the 76 `#guard`s of the audit files, Sandbox's IO
    `#eval`): none reads an imported private part; one that needs an imported body the module
    does not expose fails the build, and one that runs imported code needs `meta import`, without
    which the build fails (fact 5).
    Stopped by: B-D2's counts (every `#guard` and theorem stays, in the file or in the probe) and a
    green build.
11. **The seam** (candidate 2's T10): the parser's name may appear only under `gate/vendor/` and
    in `gate/MitosGate/Yaml.lean`, and nowhere in `gate-test/` (`ImportsCli.checkSeam`,
    `checkTestSeam`, which scan every `.lean` file's text, comments included, `gate-test/probes/`
    too). Stopped by: the probe reads the parser's names from `vendorFacts`, whose double-backtick
    names break `Yaml.lean`'s build on a rename, and `AuditRun.lean` names no parser module;
    `lake exe mitos-gate imports` (0 violations) and `Suite.Imports`, both unchanged. B-D2 checks
    that the probe and the new gate files hold no mention.
12. **A private `main`** (#961 (b)): in a module, `def main` is private and the linker takes the
    toolchain's `main`, which exits 0.
    Stopped by: `public def main` in `gate/Main.lean` (B) and `gate-test/MitosGateTest/Main.lean`
    (D); B-D9 and D-D4 run both binaries and grep `_lean_main` in their compiled C, and the
    lean-tests lane's record directory (a driver that ran no suite leaves no record, and
    `suites verify` fails). The CI pin is a follow-up.

Row C, the lock's cases:

13. **A fixture of the other kind** (a module header added to `Plain` or `Meta`, or removed from
    `Module`) turns the cases for files without a module header into cases on a module, or the
    reverse. The lock's cases alone do not see it: with `Module.lean` compiled without its header,
    `findings` returns nothing (probed).
    Stopped by: before any case, the suite checks each fixture's kind as Lean recorded it in the
    module data, `ModuleData.isModule` (`kindProblem_eq_none_iff`). Cases:
    `everyFixtureHasItsKind`, `theOtherKindIsRefused` (962-C); mutant C-D4.
14. **A case lost in the move** from LockCases' `run_cmd` to the suite.
    Stopped by: C-D2 (73 listed, 37 unlisted, 5 unlisted when present, 3 `importRoot` calls,
    14 failure sites, 6 private names, each text unchanged) and the suite failing on any finding.
15. **Fixture objects older than their source.** Stopped by: `mitos-test` needs `LockFixtures`,
    so Lake rebuilds a changed fixture before `lake test` and in CI's build lane; mutant C-D5.
16. **Private names formed from the old module name.** Stopped by: `findings` forms them from
    `plainRoot` and `moduleRoot`; a wrong root fails the 6 private-name cases with `missing lock
    fixture`.

Rows A and D, the moves themselves:

17. **A check dropped or bent by a header change** (a `#guard`, theorem, example or `decide`,
    or a proof rewritten to pass in a module, such as a `decide` turned `native_decide`).
    Stopped by: per-file counts at the head equal main's (A-D2, B-D2, D-D2), and every changed
    line of the 53 files is a header, import, section or modifier line (A-D3); a reduction the
    module view cannot make gets `import all` (fact 7), never a new proof.
18. **An audit reading a converted module before B lands**: the audits are still files without a
    module header then, so Lean imports their closure at the private level and Lake reruns them on
    any change of an import's private part (fact 3). Stopped by: A-D6.
19. **A file the key does not reach**: Lake warns at a file without a module header only for each
    import of a module whose library has the key, so a file that imports only the toolchain is
    silent. Stopped by: D-D2 (114 of 117 files are modules, the other three are exactly those of
    owner decision 2) and D-D3 (0 warnings, with a control of 6).

#### Out of scope

1. Code of the toolchain, Mathlib, cslib and their dependencies, and the vendored L4YAML, their
   initializers included, which run in every probe: pinned by `lean-toolchain`, the manifests and
   `.github/scripts/vendor-provenance.sh`; the audits already trust `Init`, `Std` and `Lean`.
2. A view made without `PrivateView.current` (through `import all MitosGate.AuditView` or an
   `unsafe` cast): no verdict depends on one, because each probe is fixed text that calls
   `current` (`probeLines_eq`) and discovery runs no gate code.
3. A wrong audit body or a wrong guard: what each audit checks is unchanged by this issue and
   stays pinned as today (WatchAudit's planted cases; the Yaml guards, now in their probe).
4. An extra build-time trigger in a module (an `#eval` running audit-like code on the exported
   view): it adds a check and removes none, and it cannot call an audit, since `current` refuses
   a module.
5. Lake's warning not failing a build: the owner's choice in milestone 15. A later file without a
   module header shows as a warning in the log; the deferred follow-up pins the lakefile.
6. False refusals from the exported view: fail-closed, and no audit runs in a module.
7. CI time and memory of the probes and of discovery: a cost, measured in B-D7, not a hole.
8. Functions that read Lean's state and so have no characterizing theorem:
   `PrivateView.current` (reads `getEnv`; pinned by `aModuleTriggerIsRefused` and
   `anEnvironmentWithoutExtensionsIsRefused`), `runsAtImport` and `entries` (read Lean's init
   attributes and module data; pinned by `aGateInitializerFails`, `anUnlistedAuditFails` and
   `discoveryFindsExactlyTheTable`), `domainsOf` (runs Lean's `whnf`; pinned by
   `anAuditInAnotherFormIsFound` and two B-D5 mutants), `isModuleOf` and `kindFindings` (read `ModuleData.isModule`;
   pinned by `everyFixtureHasItsKind`, `theOtherKindIsRefused` and C-D4), `findings` (the moved
   case lists; item 14).
9. The suites' harness (scratch files, compiling planted modules, `LEAN_PATH`): a wrong harness
   fails its case, since each planted case expects one named error line; a planted module named
   under `MitosGate` would hide the gate or itself (fact 8) and fail the case, not pass it.
10. Module-system warnings of other packages (`eval/*`, `examples/acme`): milestone 15's other
    issues.
11. An environment-reading function that takes no `PrivateView`: the design defines an audit by
    its view argument, so the requirement is in the type, and discovery cannot tell such a
    function from other `CoreM` code of the gate; adding one adds a check, reviewed in its PR. A
    view held in a gate structure is found at the structure's constructor (fact 11).

#### Compiled code

In scope for the new gate code. `AuditView` and `AuditRun` declare no `implemented_by`, `extern`,
`init`, `builtin_init`, `csimp`, `partial` or `unsafe` definition and run no metaprogram that edits
the environment; SuitesAudit's `auditedRoots` gains both, so its code walk, run in a probe,
refuses each of those sources there, and item 8 refuses an initializer anywhere in the gate. The
theorems and `#guard`s read the kernel definitions, so the walk is what ties them to the compiled
code. The Yaml guards install `implemented_by` and `csimp` entries on purpose, in the probe's
environment only, and restore it (`setEnv saved`), as they do in the build today; after B the
shipped `mitos-gate` no longer holds the planted `unsafe def auditEvil` and its `implemented_by`
twins. The 15 Yaml names made public declare nothing new. The suites in `gate-test/` and the
probe are not audited, as today (out of scope, item 9).

### Touched checks, each at least as strong

| Check | Change | As strong because |
|---|---|---|
| the 7 audits' environment-reading `#eval`s | each becomes the body of `<name>.audit` (Watch's: `auditedStatements`, which its `#eval` ran), text unchanged; run by `everyTableAuditPassesOnTheGate` | the same body reads the same closure at the same level, private parts included; `table` and discovery keep it run; owner decision 1 for the move to `lake test` |
| Yaml's three guard `#eval`s, its planted declarations and two `implMirrors` `#guard`s | moved to `gate-test/probes/YamlGuards.lean`; 12 parser names read from `vendorFacts` | the same text on the same names (`vendorFacts` holds the same `Name`s, checked at `Yaml.lean`'s build); `yamlGuardsPass` runs it; owner decisions 1 and 2 |
| `#guard standardAxioms == …` and the 68 reader `#guard`s of `Yaml.lean` | stay, with `meta import` of the reader's modules | they run at build time (fact 5, mutation probed) |
| Sandbox's IO `#eval` and 7 `#guard`s | stay, with `meta import Lean.CoreM` | they run at build time (fact 5, mutation probed) |
| LandCloses/Fixtures' 34 `decide +kernel` theorems | unchanged; the file gains `import all MitosGate.Base.Text` | the same proofs of the same statements (probed) |
| `Lock/Canon.lean`'s three `rfl` examples | unchanged; the file gains `import all Init.Prelude` | the same proofs (probed) |
| WatchAudit: the clean case and the 20 planted cases | the probe passes `PrivateView.current` to `auditedStatements` | the same 128 statements and refusals |
| WatchAudit: "Watch.lean runs the audit when it is built" and `withAxiom` | removed | owner decision 1 |
| LockCases' `run_cmd` | the suite's `findings`, lists and texts unchanged, roots renamed | C-D2's counts; the kind guard adds a check the cases lacked (item 13) |
| SuitesAudit's roots | `auditedRoots` + `AuditView`, `AuditRun`; `fixtureRoots` + `AuditRun.Fixture` | it audits more |
| `Reachability` | none | still covers `gate/MitosGate/` and `gate-test/MitosGateTest/`; `gate-test/LockFixtures/` and `gate-test/probes/` lie outside both, as `LintLibraries.lean` does |
| `Imports` policy and seam checks | none | `gate-test/probes/` and `gate-test/LockFixtures/` fall under the `gate-test` tree rule (imports `MitosGate.*`, `Init`, `Lean`; no parser name) |

### Fixtures and cases

`AuditRun.Fixture` (in the file, under SuitesAudit's fixture roots): theorems `aNonZeroExitFails`
and `aSecondLineFails`; `#guard`s: a toolchain module and a `Planted…` module lie outside `gateRoots`,
`Main`, `MitosGateTest.Main` and `MitosGate.Watch` inside; one passing and one failing `judge`;
`takesView` holds with the view as a second argument and as `Option` of a view, and fails with no
view.

Suite `Audits`, each case an `expect` with this name. Planted modules are written to a scratch
folder with a prefix only the suite uses, compiled with `lean -R <scratch> -o`, and each probe
runs with that folder first on `LEAN_PATH` (`Workspace.runProc`'s `env`). Every planted module is
a `module`, is named outside `MitosGate` (fact 8), and declares in the namespace the audit scans.
Each planted case expects exactly one `: error: ` line (`failsWithOne`); `…` stands for the
private-name prefix, which names the planted module:

| Case | Planted | Run | Expected |
|---|---|---|---|
| `discoveryFindsExactlyTheTable` | none | `entries gateRoots` of `Lock.importRoot Main` and of `Lock.importRoot MitosGateTest.Main` (two environments, since both declare `main`), in the driver's process | the union of the two lists of audits is the 7 of `table`, with modules `MitosGate.Watch`, `.SuitesAudit`, `.Yaml`, `.Sandbox`, `.CheatsRun`, `.CheatsFixture`, `.LandCloses.Fixtures`; with `found` that union, `found.removeAll table` and `table.removeAll found` empty; and each list is the one at 529fc0f8: `Main`'s the 7, `MitosGateTest.Main`'s the 4 of `Sandbox`, `CheatsRun`, `CheatsFixture` and `LandCloses.Fixtures` (an import change that moves an audit updates this line) |
| `noGateInitializer` | none | same | `initializersOf` empty for both |
| `everyTableAuditPassesOnTheGate` | none | 7 probes, `probeLines [module] fn` | each `judge` is `true` |
| `yamlGuardsPass` | none | `lean gate-test/probes/YamlGuards.lean` | exit 0, stdout exactly `yaml guards passed` and a newline |
| `privateImplementedBy` | `PlantedK1` | Watch audit | `… k1Helper may run other code than its definition: [implemented_by … k1Impl]` |
| `privateSorryTheorem` | `PlantedK2` | Watch audit | `… plantedK2 depends on the axiom sorryAx` |
| `externBehindAHiddenBody` | `PlantedK3` | Watch audit | `k3Ext may run other code than its definition: [extern]` |
| `anInitOnAPublicOpaque` | `PlantedK4` | Watch audit | `MitosGate.Watch.plantedK4 may run other code than its definition: [init]` |
| `anImportedSorryTheoremUnderAKindScan` | `PlantedK5` | CheatsFixture audit | `MitosGate.Watch.plantedK5 depends on the axiom sorryAx` |
| `csimpTargetWithAPrivateCallee` | `PlantedK6` | Watch audit | `… k6Inner may run other code than its definition: [implemented_by … k6Impl]` |
| `privatePartialCallee` | `PlantedK7` | Watch audit | `… plantedK7._unsafe_rec may run other code than its definition: [the body of a partial definition]` |
| `aModuleTriggerIsRefused` | the probe itself is a module that `meta import`s `MitosGate.Watch` | Watch audit | `Refusal.render .moduleHeader` |
| `anEnvironmentWithoutExtensionsIsRefused` | none | a probe whose `#eval` runs the Watch audit on `importModules #[MitosGate.Watch]` without `loadExts` | `Refusal.render .noExtensions` |
| `anUnlistedAuditFails` | `PlantedExtra`: `public def audit (_ : PrivateView) : CoreM Unit := pure ()` in `MitosGate.Planted.Extra` | a child probe: `Lock.importRoot PlantedExtra`, `entries (gateRoots ++ [PlantedExtra])` | prints `found.removeAll table` = `[MitosGate.Planted.Extra.audit]` (probed) |
| `anAuditInAnotherFormIsFound` | `PlantedForms`, in `MitosGate.Planted`: `aliasAudit : AuditFn` with `abbrev AuditFn := PrivateView → CoreM Unit`; `viewAliasAudit (_ : View)` with `@[expose] def View := PrivateView`; `punitAudit (_ : PrivateView) : CoreM PUnit`; `defaultedBefore (n : Nat := 0) (_ : PrivateView)`; `structure Holder where view : PrivateView`; `notAnAudit (n : Nat) : CoreM Unit` | a child probe as above, with `PlantedForms` | `found.removeAll table` holds `aliasAudit`, `viewAliasAudit`, `punitAudit`, `defaultedBefore` and `Holder.mk`, and not `notAnAudit` (probed, fact 11) |
| `aMissingAuditFails` | none | `(table ++ [MitosGate.Planted.Gone.audit]).removeAll found`, with `found` the real discovery | `[MitosGate.Planted.Gone.audit]` |
| `aGateInitializerFails` | `PlantedInit`: `public initialize plantedRef : IO.Ref Nat ← IO.mkRef 0` | a child probe as above | `initializersOf` holds `MitosGate.Planted.plantedRef` (probed) |
| `anAuditThatThrowsFails` | `PlantedThrows`, whose `audit` throws `planted` | its probe | `judge` is `false`, and the one error line ends `planted` |

The planted discovery cases run in a child (a probe file that calls `Lock.importRoot`), because
`importRoot` sets the process's search path and suites run as tasks of one driver process. The
K modules are candidate 1's demo files, renamed: each starts `module` and `public import Init`,
and declares (the names keep `MitosGate.Watch.`, which the Watch audit scans):

```lean
-- PlantedK1
private def k1Impl (_ : Nat) : Nat := 0
@[implemented_by k1Impl] private def k1Helper (n : Nat) : Nat := n
public def MitosGate.Watch.plantedK1 (n : Nat) : Nat := k1Helper n
-- PlantedK2
private theorem MitosGate.Watch.plantedK2 : (2 : Nat) = 2 := sorry
-- PlantedK3
@[extern "mitos_k3"] public def k3Ext (n : Nat) : Nat := n
public def MitosGate.Watch.plantedK3 (n : Nat) : Nat := k3Ext n
-- PlantedK4
public def MitosGate.Watch.plantedK4Init : IO Nat := pure 1
@[init MitosGate.Watch.plantedK4Init] public opaque MitosGate.Watch.plantedK4 : Nat
-- PlantedK5
public theorem MitosGate.Watch.plantedK5 : (5 : Nat) = 5 := sorry
-- PlantedK6
private def k6Impl (_ : Nat) : Nat := 0
@[implemented_by k6Impl] private def k6Inner (n : Nat) : Nat := n
public def k6Fast (n : Nat) : Nat := k6Inner n
public def MitosGate.Watch.plantedK6 (n : Nat) : Nat := n
@[csimp] public theorem k6Swap : @MitosGate.Watch.plantedK6 = @k6Fast := by
  funext n
  rfl
-- PlantedK7
private partial def MitosGate.Watch.plantedK7 (n : Nat) : Nat := MitosGate.Watch.plantedK7 n
public def MitosGate.Watch.useK7 (n : Nat) : Nat := MitosGate.Watch.plantedK7 n
```

`PlantedK4`'s `@[init]` runs when a probe imports it; that is the point of the case, and only the
planted module, never a gate module, may carry one (item 8).
Suite `LockCases`: `everyFixtureHasItsKind` (3 `expect`s, from `kindFindings`),
`theOtherKindIsRefused` (3, from `kindFindings` on the fixtures with each kind flipped; added in
962-C), then `lockCasesHold` (`findings` is empty; on failure the log lists each text). Suite `WatchAudit`:
unchanged but for the probe's call and the removed case.

### Phase D

The builder records each result and its time in the PR body, and a one-line summary in its
run-log record's `note`. A number from one run says so. `<p>` is a scratch prefix unique to the
builder (CLAUDE.md, Working rules). Helpers, run from the repository root:

```bash
mods() { git ls-files gate gate-test | grep '\.lean$' | grep -v '^gate/vendor/' |
  while read -r f; do [ "$(head -1 "$f")" = module ] && echo "$f"; done; }
cnt() { while read -r f; do t=$(git show "$1:$f" 2>/dev/null) || { echo "$f MISSING"; continue; }
  printf '%s guard=%s theorem=%s eval=%s example=%s\n' "$f" \
    "$(printf '%s\n' "$t" | grep -cE '^\s*#guard\b')" \
    "$(printf '%s\n' "$t" | grep -cE '^\s*(@\[[^]]*\]\s*)?((public|private|protected|noncomputable)\s+)*theorem\b')" \
    "$(printf '%s\n' "$t" | grep -cE '^\s*(#eval|run_cmd|run_elab|run_meta)\b')" \
    "$(printf '%s\n' "$t" | grep -cE '^\s*example\b')"; done; }
W='missing .module. header|designed for use with the module system'
```

Row A (`A53` is the file list of row A, one path per line):

- A-D1, headers. `mods | wc -l` prints 87 (34 + 53); `git ls-files gate gate-test | grep '\.lean$' | grep -vc '^gate/vendor/'` prints 113.
- A-D2, counts. `diff <(cnt origin/main < A53) <(cnt HEAD < A53)` prints nothing; the sums stay
  guard 11, theorem 535, eval 0, example 106.
- A-D3, only header lines. `git diff -U0 origin/main...HEAD -- $(cat A53) | grep -E '^[-+]' | grep -vE '^(\+\+\+|---) ' | grep -vE '^[-+](module|((public|meta) )?import( all)? [A-Za-z0-9_.]+|(@\[expose\] )?public section|@\[no_expose\]|)$'`
  prints only lines that add `@[no_expose]`, `meta` or `public` to an existing declaration, each
  named in the PR body with its reason.
- A-D4, build. `timeout 2400 lake build mitos-gate mitos-test +MitosGate.Land.Fifo.Fixtures 2>&1 | tee /tmp/<p>-A-build.log`
  exits 0.
- A-D5, tests. `timeout 3000 lake test -- --jobs 1` ends `mitos-test: 22 suites, 0 failed`, and
  `lake test -- --suite WatchAudit` passes (the audit still finds the 128 statements).
- A-D6, the window. Add `private theorem plantedD : True := sorry` inside
  `namespace MitosGate.Watch` of `gate/MitosGate/Watch/Render.lean` (a module after A); then
  `timeout 2400 lake build +MitosGate.Watch` fails with one error ending
  `plantedD depends on the axiom sorryAx`. Revert.

Row B:

- B-D1, headers. The 7 audits, the 14 importers and the 3 new Lean files of the libraries print
  `module` as their first line; `mods | wc -l` prints 111 of 117 files (112 if C merged first);
  `head -1 gate-test/probes/YamlGuards.lean` prints `import MitosGate.Yaml`.
- B-D2, counts. `cnt` on the 7 audits and the 14 importers at main and at the head: per file equal
  `#guard`, theorem and example counts, except `Yaml.lean` (guard 71 → 69, theorem 10 → 7);
  `gate-test/probes/YamlGuards.lean` has guard 2, theorem 3, eval 4; so the sums over the 7
  audits, the 14 importers and the probe stay guard 78, theorem 99, example 33. `#eval`s in the
  7 files go from 11 to 1:
  `grep -nE '^#eval|^run_cmd' gate/MitosGate/{Watch,SuitesAudit,Yaml,Sandbox,CheatsRun,CheatsFixture}.lean gate/MitosGate/LandCloses/Fixtures.lean`
  prints only Sandbox's `#eval show IO Unit from do`.
  `grep -c L4YAML gate-test/probes/YamlGuards.lean gate/MitosGate/AuditView.lean gate/MitosGate/AuditRun.lean gate-test/MitosGateTest/Suite/Audits.lean`
  prints 0 for each, and `timeout 600 lake exe mitos-gate imports | tail -1` prints
  `0 import violation(s) in core/, gate/ and gate-test/`.
- B-D3, the suite. `timeout 3000 lake test -- --suite Audits` passes, and its log names the 18
  cases of the table above (`everyTableAuditPassesOnTheGate` once per probe, 7 times).
- B-D4, Watch. `lake test -- --suite WatchAudit` passes: 128 statements, 20 planted cases.
- B-D5, pins (each a one-line change, run, revert; expected: the named case fails, or the build
  fails at the named theorem):
  - `check` ignores `isModule`: the build fails at `check_eq_ok_iff`; with the theorem also
    deleted, `aModuleTriggerIsRefused` fails.
  - `check` ignores `csimpEntries`: `check_noExtensions` fails, then
    `anEnvironmentWithoutExtensionsIsRefused`.
  - `table` drops `MitosGate.Yaml.audit`: `discoveryFindsExactlyTheTable` fails with it unlisted.
  - discovery imports `Main` in place of `MitosGateTest.Main`: `discoveryFindsExactlyTheTable`
    fails, the second list being the 7, not the 4.
  - `takesView` reads only the first argument (`domains.take 1`): `takesView_iff` fails; with the
    theorem also deleted, `anAuditInAnotherFormIsFound` fails, `defaultedBefore` not unlisted
    (scratch: the same).
  - `domainsOf` uses `Meta.forallTelescope`, which does not unfold the type:
    `anAuditInAnotherFormIsFound` fails, `aliasAudit` not unlisted (scratch: the same).
  - `gateRoots` drops `MitosGateTest`: a `#guard` of `AuditRun.Fixture` fails.
  - `initializersOf` drops `e.runsAtImport`: `mem_initializersOf` fails, then
    `aGateInitializerFails`.
  - `judge` tests `stdout.startsWith (marker fn)`: `judge_eq_true_iff` fails, then
    `aSecondLineFails`.
  - `probeLines` starts with `"module"`: every probe of `everyTableAuditPassesOnTheGate` fails
    with the module-header refusal.
  - In `YamlGuards.lean`, `expect ``auditSlow [] ``auditFast` expects `["x"]`: `yamlGuardsPass`
    fails (scratch: `audit guard: … auditSlow csimp reasons [] …, want [x]`, exit 1).
- B-D6, the move on real mutations. With `theorem read_size … := by sorry` in `Yaml.lean`:
  `timeout 2400 lake build mitos-gate` exits 0 and `lake test -- --suite Audits` fails with
  `YAML audit: MitosGate.Yaml.read_size depends on axiom sorryAx`; at main the build fails with
  the same words. The same with `private theorem hidden : (1 : Nat) = 1 := sorry` in
  `namespace MitosGate.Watch` of `gate/MitosGate/Watch/Time.lean` and `--suite WatchAudit`
  (`depends on the axiom sorryAx`). Recorded in the PR body once, not committed.
- B-D7, cost. `/usr/bin/time -v timeout 3000 lake test -- --suite Audits` (or the driver's
  `getrusage` if `time` is missing) records wall time and maximum resident size in the PR body,
  and the same for `--suite WatchAudit` at main and at the head; expected under 10 minutes and
  4 GB. The whole `lake test` has a budget too, since CI runs every suite in one job: the
  `lane (lean-tests-0)` job has `timeout-minutes: 30` (`.github/workflows/ci.yml`) and runs
  `lake test -- --jobs 4` and then `lake --dir run test` (`.github/scripts/ci-lane.sh`,
  `lean_tests`). At 529fc0f8 its `Lane lean-tests-0` step took 5 min 21 s, and 5 min 10 s and
  3 min 23 s on the two runs before (three runs). The budget for the step at B's head, and again
  at C's and D's, is 20 minutes, leaving 10 of the job's 30 for setup and spread; the PR body
  records the step's time from CI, and `timeout 3000 lake test -- --jobs 1`'s wall time locally.
  A larger number is reported and not fixed in the row: more shards (`lean_test_shards`) or a
  cheaper suite is a change to `.github/`, which no row here may touch.
- B-D8, CI. Green `gate` at the head; the `lean-tests-0` log names `Audits`.
- B-D9, the binary. `grep -c '_lean_main' .lake/build/ir/Main.c` prints at least 1, and
  `timeout 600 lake exe mitos-gate imports | tail -1` prints the line of B-D2.

Row C:

- C-D1, moves. `git diff -M100% --name-status origin/main...HEAD` shows `R100` for the three
  fixtures, `D` for `gate/MitosGate/LockCases.lean`, `A` for `Suite/LockCases.lean`.
- C-D2, cases. In both main's `LockCases.lean` and the suite: the names between `let listed`,
  `let unlisted` and `let unlistedWhenPresent` and their closing `]` count 73, 37 and 5;
  `grep -c 'fail s!'` 13 and `grep -c 'fail "'` 1; `priv fx` 4 and `priv fm` 2; `importRoot` 3
  in main's file and 3 in the suite (`kindFindings` reads each root's `.olean`). A `diff` of
  main's `run_cmd` body against `findings`' body shows only: the two `CommandElabM` types turned
  `IO`, the three `importRoot` lines and the `let fx` and `let fm` lines (the new roots), and the
  final `throwError` turned into `return (← errs.get).toList`.
- C-D3, suite. `timeout 3000 lake test -- --suite LockCases` passes; `everyFixtureHasItsKind`
  reports `isModule` false, false, true.
- C-D4, kind. Compile `gate-test/LockFixtures/Module.lean` without its header (drop `module`,
  `public import Init` → `import Init`, drop each `public`): the suite fails with
  `LockFixtures.Module was compiled with isModule false, and its cases are for isModule true` (scratch: the
  same, while `findings` alone returns nothing). Revert.
- C-D5, freshness. Rename `proof_2x` in `Plain.lean`: the suite fails with
  `missing lock fixture MitosGate.LockFixture.proof_2x` (scratch: the same). Revert.
- C-D6, Lake. With the key set locally (reverted after),
  `timeout 600 lake build LockFixtures 2>&1 | grep -cE "$W"` prints 0.

Row D:

- D-D1. `grep -n '^requiresModuleSystem = true$' lakefile.toml` prints one line;
  `grep -c allowNonModules lakefile.toml` prints 0.
- D-D2, headers. `mods | wc -l` prints 114 of 117; the three others are exactly
  `gate-test/LockFixtures/Plain.lean`, `gate-test/LockFixtures/Meta.lean` and
  `gate-test/probes/YamlGuards.lean`. `cnt` on `Fixtures.lean` and `MitosGateTest/Main.lean`:
  unchanged (all 0).
- D-D3, warnings. `timeout 2400 lake build mitos-gate mitos-test +MitosGate.Land.Fifo.Fixtures 2>&1 | tee /tmp/<p>-D-build.log | grep -cE "$W"`
  prints 0. Control: with `Fixtures.lean` and `MitosGateTest/Main.lean` at their headers before
  D, the same command prints 6 (one per import of a root-package module: 3 in each).
- D-D4. `timeout 3000 lake test -- --jobs 1` ends `mitos-test: 24 suites, 0 failed`;
  `grep -c '_lean_main' .lake/build/ir/MitosGateTest/Main.c` prints at least 1; green `gate`;
  the `Lane lean-tests-0` step within B-D7's budget.
- D-D5, the eval lane, read from CI's `lane (eval)` logs (no local build of `eval/mutants`): the
  distinct warning lines, `grep -E "$W" <log> | sed 's/^[^ ]* //' | sort -u`, at D's head are
  those at main plus three: `Mutants/Lint.lean` at its imports of `MitosGate.Imports` and
  `MitosGate.Lint`, and `Mutants/Output.lean` at its import of `MitosGate.Lint` (none of the
  three if #967's build merged first). The lane stays green: it already logs `eval/mutants`'s
  warnings at its imports of core modules, and that package's `warningAsError` does not reach
  Lake's warnings.

### Doc lines this issue makes wrong, and their new text

- Line 167 (`lake test` row): B adds `` `Audits` (finds every audit of the gate in `Main` and
  `MitosGateTest.Main` and runs each in a probe with no module header, on the gate and on planted
  modules; runs the Yaml guards) `` after `WatchAudit`; C adds `` `LockCases` (the lock's cases
  on the fixtures of `LockFixtures`, each checked for its kind) ``.
- `gate-test/MitosGateTest/Suite/WatchAudit.lean` lines 11 and 12, its module doc (B): "`gate/MitosGate/Watch.lean`
  runs the audit when it is built, so a copy of it with an axiom planted does not build." becomes
  "`MitosGate.WatchAudit.auditedStatements` takes a `MitosGate.AuditView.PrivateView`, so it runs
  only from a file without a module header, such as this suite's probe; the suite `Audits` runs it
  on the gate in `lake test`, and no build runs it."
- Lines 191 to 197 after D (B rewrites the audits' sentence, C the fixtures' sentence):

  > Every Lean file of the root package's libraries is a module, except the lock's two fixtures
  > for files without a module header, `gate-test/LockFixtures/Plain.lean` and `Meta.lean`, which
  > import only the toolchain, so Lake logs no warning for them. A module sees only what its
  > imports export, so no audit runs when the gate is built: each audit is a gate definition
  > that takes a `MitosGate.AuditView.PrivateView`, and the suite `Audits` runs it in `lake test`
  > from a probe, a scratch file with no module header that the toolchain's `lean` elaborates
  > with every private declaration, proof and body of its imports. `PrivateView.current` refuses
  > a module and an environment imported without its extensions. The suite fails unless the
  > definitions of `Main` and `MitosGateTest.Main` that take a view (an argument whose type,
  > unfolded, names `PrivateView`) are exactly `MitosGate.AuditRun.table`, and on any
  > initializer in the gate. The guards of the YAML audit run the same way from
  > `gate-test/probes/YamlGuards.lean`, which no library holds, because a module would see the
  > theorems they read as axioms. The lock's cases run in the suite `LockCases`.

- Lines 199 to 209 (D): the first sentence becomes "`core/lakefile.toml`, `run/lakefile.toml` and
  the root `lakefile.toml` set `requiresModuleSystem = true`."; the second becomes "All files of
  `run/`, and every file of the root package's libraries but the lock's two fixtures, which
  import only the toolchain, are modules, so neither build logs a warning."; the third becomes
  "Lake warns at each non-module file that imports a module of `core/` or of the root package:
  in `eval/diff`, `eval/score`, `eval/mutants`, `examples/acme` and the workspaces of the
  mutants' judged runs. In `eval/mutants`, `Mutants/Lint.lean` and `Mutants/Output.lean` also
  import `MitosGate.Imports` and `MitosGate.Lint`: three more warnings, which #967's build
  removes when it makes those files modules." If #967's build merged first, the third sentence
  it wrote stands as it is, since no non-module file then imports a module of the root package.
  After the `_lean_main` sentence (lines 204 to 207) add "`gate/Main.lean` and
  `gate-test/MitosGateTest/Main.lean` declare `public def main` for the same reason."; the rest
  stays.

### What the proofs reuse

The owner asked on #998 whether proved libraries could make these proofs easier. Each theorem was
checked against Lean's core library, against Batteries and Mathlib at the revisions that
`lake-manifest.json` pins (the import policy allows both in `gate/` and `gate-test/`, and
`DecideList`, `RunLog` and `Watch/Wake` import them), and against the gate's own lemmas. All that
the design needs is in Lean's core library (`Init`), which every file already loads, so
`AuditView`, `AuditRun` and `Suite/LockCases` gain no import and the seam checks
(`ImportsCli.checkSeam`, `checkTestSeam`) see no change. The rule: a function that is only a
library function is not defined, and its callers use the library function; a function that adds a
rule of its own keeps its theorem, and is written with library functions so that the proof is a
library lemma or one `simp` over library lemmas. Each theorem is stated apart from the body, so a
one-line change to the body still fails the build at the theorem (checked in the scratch for every
proof that changed, below).

| Theorem | Proof before | Proof now | Why |
|---|---|---|---|
| `check_eq_ok_iff`, `check_module`, `check_noExtensions` | `simp`, the first after `unfold` and a case split on `n` | `simp [check]`, the first after `cases m` | a rule of its own (two refusals, in order) |
| `probeLines_eq` | `rfl` | `rfl` | the fixed probe text; Lean's generated `probeLines.eq_1` changes with the body, so only a stated copy pins it |
| `judge_eq_passed_iff` → `judge_eq_true_iff` | case split and `simp`, over a type `Verdict` | `decide_eq_true_iff` | `judge` is now `decide` of its condition; `Verdict` was a copy of `Bool` and goes |
| `mentions_const`, `mentions_app`, `mentions_forallE` | `rfl` | `rfl` | `mentions` is new; core's `Expr.find?`, `foldConsts` and `getUsedConstants` are `opaque` (compiled C), so nothing can be proved about them |
| `takesView_iff` | `simp` | `List.any_eq_true` | `takesView` is `List.any` |
| `inRoots_iff` | `simp` | `List.contains_iff_mem` | `inRoots` is `List.contains` of the module's root |
| `mem_entriesOf` | 12 lines, `rintro` both ways | `simp` (`List.mem_flatMap`, `mem_filter`, `mem_map`) | `entriesOf` is now `filter`, then `flatMap` and `map` |
| `isAudit_iff` | `simp` | `simp` | core's `Bool` lemmas; unchanged |
| `mem_auditsOf` | 9 lines over `filterMap` | `simp` (`List.mem_map`, `mem_filter`) | `auditsOf` is now `filter isAudit`, then `map` |
| `mem_initializersOf` | 9 lines over `filterMap` | `simp` (the same lemmas) | `initializersOf` is now `filter`, then `map` |
| `mem_unlisted`, `mem_missing` | `simp` | removed, with `unlisted` and `missing` | each restated `List.mem_filter` about `List.filter`; the callers use core's `List.removeAll` (`found.removeAll table`, `table.removeAll found`), and the two `#guard`s that tested them go |
| `Kind.ofIsModule_eq_module_iff`, `Kind.ofIsModule_eq_plain_iff` | case split and `simp` | removed, with `Kind` | `Kind` was a copy of `Bool`; a fixture holds Lean's own `ModuleData.isModule` |
| `kindProblem_eq_none_iff` | case split and `by_cases` | `simp [kindProblem]` after `cases` | a rule of its own (the recorded kind against the fixture's cases) |

Considered and not used:

- Batteries' `List.diff` and Mathlib's `List.Nodup.mem_sdiff_iff`: a difference of multisets, whose
  membership lemma needs `Nodup`; `removeAll` is plain membership.
- The gate's `Lock.unreached` and `mem_unreached`, the same `filter`: `AuditRun` would import
  `MitosGate.Lock`, whose `public section` hides the body from other modules.
- The gate's `DecideList.sameNames_iff` (equal as sets, on `List String`): it answers yes or no,
  and the cases print the two differences.
- Mathlib or Batteries in `AuditRun` or `LockCases`: nothing here needs them, and either would load
  a heavy closure into a light file.

Scratch (`/tmp/reuse962-k7q/`, `lean` 4.36.0, one run each): the three files build; `AuditRun` has
13 theorems (2 of them fixtures) and 7 `#guard`s, from 15 and 9, and 194 lines from 243;
`LockCases` has 1 theorem, from 3. Discovery with the new `AuditRun`, over `PlantedForms` and over
`Sandbox`, prints the same audits in the same order and the same initializers as with the old one
(`diff` empty). One-line mutants fail the build at their theorem: `takesView` on the first argument
only (`takesView_iff`), `initializersOf` without its filter (`mem_initializersOf`), `judge` with
`startsWith` (`judge_eq_true_iff`), `isAudit` without its theorem test (`isAudit_iff`),
`entriesOf` without its root filter (`mem_entriesOf`), `auditsOf` without its filter
(`mem_auditsOf`), `inRoots` without `getRoot` (`inRoots_iff`), and `kindProblem` comparing with
`true` (`kindProblem_eq_none_iff`). C-D4's mutant prints the text that C-D4 quotes, and `findings`
alone still returns nothing.

### Sketch

Type-checked with the 4.36.0 `lean`, one file at a time, against the 19e748a7 sources (scratch
folder `/tmp/arch962-synth/`: `src/MitosGate/{AuditView,AuditRun,Sandbox,Yaml,LandCloses/Fixtures,Lock,Lock/Canon,Yaml/View}.lean`,
`src/MitosGateTest/Suite/LockCases.lean`, `src/LockFixtures/*.lean`, `yaml/YamlGuards.lean`,
`probe/*.lean`, `pl/*`; split script `scripts/yamlsplit.py`). `AuditView`, `AuditRun` and
`LockCases` were type-checked again for this revision in `/tmp/reuse962-k7q/` (What the proofs
reuse, below). `MitosGate.AuditView`:

```lean
module

public import Lean.CoreM
public import Lean.Compiler.CSimpAttr

namespace MitosGate.AuditView

open Lean

public inductive Refusal where
  | moduleHeader
  | noExtensions
  deriving DecidableEq, Repr

@[expose] public def Refusal.render : Refusal → String
  | .moduleHeader =>
    "audit: this file is a module, so Lean loaded its imports at the exported level, without \
      their private declarations, proofs, hidden bodies, init entries or declaration ranges; run \
      the audit from a file without a module header"
  | .noExtensions =>
    "audit: this environment was imported without its extensions, so it holds no csimp entry"

@[expose] public def check (isModule : Bool) (csimpEntries : Nat) : Except Refusal Unit :=
  if isModule then .error .moduleHeader
  else if csimpEntries = 0 then .error .noExtensions
  else .ok ()

public theorem check_eq_ok_iff {m : Bool} {n : Nat} :
    check m n = .ok () ↔ m = false ∧ n ≠ 0 := by
  cases m <;> simp [check]

public theorem check_module {n : Nat} : check true n = .error .moduleHeader := by
  simp [check]

public theorem check_noExtensions : check false 0 = .error .noExtensions := by
  simp [check]

public structure PrivateView where
  private mk ::
  env : Environment

public def PrivateView.current : CoreM PrivateView := do
  let env ← getEnv
  match check env.header.isModule (Compiler.CSimp.ext.getState env).map.toList.length with
  | .ok () => return ⟨env⟩
  | .error r => throwError r.render

end MitosGate.AuditView
```

`MitosGate.AuditRun` (docstrings left out; scratch `/tmp/reuse962-k7q/src/MitosGate/AuditRun.lean`
for this revision):

```lean
module

public import Lean.Compiler.InitAttr
public import Lean.Meta.Basic
public import MitosGate.AuditView
meta import Lean.Expr

namespace MitosGate.AuditRun

open Lean

public def table : List Name :=
  [`MitosGate.WatchAudit.auditedStatements, `MitosGate.SuitesAudit.audit, `MitosGate.Yaml.audit,
    `MitosGate.Sandbox.audit, `MitosGate.CheatsRun.audit, `MitosGate.CheatsFixture.audit,
    `MitosGate.LandCloses.Fixtures.audit]

@[expose] public def marker (fn : Name) : String := s!"audit passed: {fn}"

@[expose] public def probeLines (imports : List Name) (fn : Name) : List String :=
  imports.map (s!"import {·}") ++
    ["", "#eval show Lean.CoreM Unit from do",
      s!"  discard <| {fn} (← MitosGate.AuditView.PrivateView.current)",
      s!"  IO.println {repr (marker fn)}"]

public theorem probeLines_eq (imports : List Name) (fn : Name) :
    probeLines imports fn =
      imports.map (s!"import {·}") ++
        ["", "#eval show Lean.CoreM Unit from do",
          s!"  discard <| {fn} (← MitosGate.AuditView.PrivateView.current)",
          s!"  IO.println {repr (marker fn)}"] := rfl

@[expose] public def judge (fn : Name) (exitCode : UInt32) (stdout : String) : Bool :=
  decide (exitCode = 0 ∧ stdout = marker fn ++ "\n")

public theorem judge_eq_true_iff {fn : Name} {c : UInt32} {out : String} :
    judge fn c out = true ↔ c = 0 ∧ out = marker fn ++ "\n" :=
  decide_eq_true_iff

@[expose] public def mentions (c : Name) : Expr → Bool
  | .const n _ => n == c
  | .app f a => mentions c f || mentions c a
  | .lam _ t b _ => mentions c t || mentions c b
  | .forallE _ t b _ => mentions c t || mentions c b
  | .letE _ t v b _ => mentions c t || mentions c v || mentions c b
  | .mdata _ e => mentions c e
  | .proj _ _ e => mentions c e
  | _ => false

public theorem mentions_const {c n : Name} {us : List Level} :
    mentions c (.const n us) = (n == c) := rfl

public theorem mentions_app {c : Name} {f a : Expr} :
    mentions c (.app f a) = (mentions c f || mentions c a) := rfl

public theorem mentions_forallE {c x : Name} {t b : Expr} {bi : BinderInfo} :
    mentions c (.forallE x t b bi) = (mentions c t || mentions c b) := rfl

@[expose] public def takesView (domains : List Expr) : Bool :=
  domains.any (mentions ``MitosGate.AuditView.PrivateView)

public theorem takesView_iff {ds : List Expr} :
    takesView ds = true ↔ ∃ d ∈ ds, mentions ``MitosGate.AuditView.PrivateView d = true :=
  List.any_eq_true

public def domainsOf (type : Expr) : MetaM (List Expr) :=
  Meta.forallTelescopeReducing type fun xs _ => xs.toList.mapM fun x => do
    instantiateMVars (← Meta.whnf (← Meta.inferType x))

public def gateRoots : List Name := [`Main, `MitosGate, `MitosGateTest]

@[expose] public def inRoots (roots : List Name) (m : Name) : Bool := roots.contains m.getRoot

public theorem inRoots_iff {roots : List Name} {m : Name} :
    inRoots roots m = true ↔ m.getRoot ∈ roots :=
  List.contains_iff_mem

public structure Entry where
  module : Name
  name : Name
  isTheorem : Bool
  domains : List Expr
  runsAtImport : Bool

@[expose] public def entriesOf (roots : List Name) (mods : List (Name × Array ConstantInfo))
    (doms : Name → List Expr) (runs : Name → Bool) : List Entry :=
  (mods.filter (inRoots roots ·.1)).flatMap fun (m, cs) =>
    cs.toList.map fun c =>
      { module := m, name := c.name, isTheorem := c.isTheorem, domains := doms c.name,
        runsAtImport := runs c.name }

public theorem mem_entriesOf {roots : List Name} {mods : List (Name × Array ConstantInfo)}
    {doms : Name → List Expr} {runs : Name → Bool} {e : Entry} :
    e ∈ entriesOf roots mods doms runs ↔
      ∃ m cs, (m, cs) ∈ mods ∧ m.getRoot ∈ roots ∧ ∃ c ∈ cs,
        { module := m, name := c.name, isTheorem := c.isTheorem, domains := doms c.name,
          runsAtImport := runs c.name } = e := by
  simp [entriesOf, inRoots_iff, and_assoc]

public def runsAtImport (env : Environment) (n : Name) : Bool :=
  (getInitFnNameFor? env n).isSome || isIOUnitInitFn env n ||
    (getBuiltinInitFnNameFor? env n).isSome || isIOUnitBuiltinInitFn env n

public def entries (roots : List Name) (env : Environment) : IO (List Entry) := do
  let mods := (env.header.moduleNames.zip (env.header.moduleData.map (·.constants))).toList
  let mut doms : NameMap (List Expr) := {}
  for (m, cs) in mods do
    unless inRoots roots m do continue
    for c in cs do
      unless c.isTheorem do
        let (ds, _) ← ((domainsOf c.type).run').toIO
          { fileName := "<discovery>", fileMap := default, maxHeartbeats := 0 } { env := env }
        doms := doms.insert c.name ds
  return entriesOf roots mods (fun n => (doms.get? n).getD []) (runsAtImport env)

public def viewModule : Name := `MitosGate.AuditView

@[expose] public def isAudit (e : Entry) : Bool :=
  !e.isTheorem && e.module != viewModule && takesView e.domains

@[expose] public def auditsOf (es : List Entry) : List (Name × Name) :=
  (es.filter isAudit).map fun e => (e.name, e.module)

public theorem isAudit_iff {e : Entry} :
    isAudit e = true ↔ e.isTheorem = false ∧ e.module ≠ viewModule ∧ takesView e.domains = true := by
  simp [isAudit, and_assoc]

public theorem mem_auditsOf {es : List Entry} {n m : Name} :
    (n, m) ∈ auditsOf es ↔ ∃ e ∈ es, isAudit e = true ∧ e.name = n ∧ e.module = m := by
  simp [auditsOf, and_assoc]

@[expose] public def initializersOf (es : List Entry) : List Name :=
  (es.filter (·.runsAtImport)).map (·.name)

public theorem mem_initializersOf {es : List Entry} {n : Name} :
    n ∈ initializersOf es ↔ ∃ e ∈ es, e.runsAtImport = true ∧ e.name = n := by
  simp [initializersOf, and_assoc]

namespace Fixture

theorem aNonZeroExitFails (fn : Name) (out : String) : judge fn 1 out = false := by
  simp [judge]

theorem aSecondLineFails (fn : Name) :
    judge fn 0 (marker fn ++ "\n" ++ marker fn ++ "\n") = false := by
  simp [judge]

#guard !inRoots gateRoots `Lean.Elab.Command && !inRoots gateRoots `PlantedK1
#guard inRoots gateRoots `MitosGateTest.Main && inRoots gateRoots `Main &&
  inRoots gateRoots `MitosGate.Watch
#guard judge `MitosGate.Yaml.audit 0 "audit passed: MitosGate.Yaml.audit\n"
#guard !judge `MitosGate.Yaml.audit 0 "audit passed: MitosGate.Yaml.audit"
#guard takesView [mkConst ``Nat, mkConst ``MitosGate.AuditView.PrivateView]
#guard takesView [mkApp (mkConst ``Option [.zero]) (mkConst ``MitosGate.AuditView.PrivateView)]
#guard !takesView [mkConst ``Nat, mkApp (mkConst ``Lean.CoreM) (mkConst ``Unit)]

end Fixture

end MitosGate.AuditRun
```

`AuditRun.lean` lies in `gate/` outside the seam, so neither its code nor its comments name the
parser (`checkSeam` reads the text); candidate 1's sketch did, in a `#guard` and a docstring.

The kind guard of `MitosGateTest.Suite.LockCases` (and `findings`, the moved `run_cmd` body):

```lean
public def plainRoot : Name := `LockFixtures.Plain
public def metaRoot : Name := `LockFixtures.Meta
public def moduleRoot : Name := `LockFixtures.Module

public structure Fixture where
  root : Name
  isModule : Bool

public def fixtures : List Fixture :=
  [{ root := plainRoot, isModule := false }, { root := metaRoot, isModule := false },
    { root := moduleRoot, isModule := true }]

public def isModuleOf (env : Environment) (root : Name) : Option Bool := do
  let i ← env.getModuleIdx? root
  let data ← env.header.moduleData[i.toNat]?
  return data.isModule

@[expose] public def kindProblem (f : Fixture) (got : Option Bool) : Option String :=
  match got with
  | none => some s!"{f.root} is not a module of the environment that importRoot loaded"
  | some b =>
    if b = f.isModule then none
    else some s!"{f.root} was compiled with isModule {b}, and its cases are for isModule {f.isModule}"

public theorem kindProblem_eq_none_iff {f : Fixture} {got : Option Bool} :
    kindProblem f got = none ↔ got = some f.isModule := by
  cases got <;> simp [kindProblem]

public def kindFindings : IO (List String) :=
  fixtures.filterMapM fun f => do
    let r ← Lock.importRoot f.root
    return kindProblem f (isModuleOf r.env f.root)

public def findings : IO (List String) := do
  -- main's run_cmd body, with `fail` and `checkListed` in `IO`, the three roots above in place of
  -- `MitosGate.LockFixture`, `MitosGate.LockFixtureMeta` and `MitosGate.LockFixtureModule`, and
  -- `return (← errs.get).toList` in place of the final `throwError`
  …
```

As built in 962-C, `isModuleOf` reads `ModuleData.isModule` from the root's `.olean` alone, and
`kindFindings` gives each fixture with its problem (Build notes, 962-C).

The Yaml split is `scripts/yamlsplit.py` applied to main's file (line ranges under row B), plus
the two `meta import` lines; `VendorFacts`:

```lean
structure VendorFacts where
  root : Lean.Name
  sampleType : Lean.Name
  enumType : Lean.Name
  generatedCtorIdx : Lean.Name
  csimpSource : Lean.Name
  csimpTarget : Lean.Name

def vendorFacts : VendorFacts where
  root := `L4YAML
  sampleType := ``L4YAML.YamlValue
  enumType := ``L4YAML.ScalarStyle
  generatedCtorIdx := ``L4YAML.YamlValue.ctorIdx
  csimpSource := ``L4YAML.Scanner.scanDoubleQuoted
  csimpTarget := ``L4YAML.Scanner.scanDoubleQuotedFast
```

## Rationale

### Problem

Milestone 15 wants the root `lakefile.toml` to set `requiresModuleSystem = true` with no
`allowNonModules` and no `--wfail`. 53 of the 77 gate files without a module header can move as
#954's did. The other 24 hang on 7 audits and the lock's cases, which check the gate by walking
their own import closure in a build-time `#eval` or `run_cmd`, and a module cannot import a file
without a header (fact 2), so their importers wait on them. Three facts make the shape
non-obvious: a module sees only the exported view of its imports (fact 1; candidate 1's demo ran
main's Watch audit body from a module and it missed six of seven planted violations); Lake does
not rerun a module when only a private part of an import changes (fact 3); and a module refuses
some of what the audit files hold (a private `csimp` theorem, fact 4) or needs header lines they
lack (facts 5 to 7). Constraints the design honors: no audit's checks change, the lock keeps its
cases on files without a module header, `Reachability` still reaches every module from `Main` or
`MitosGateTest.Main`, the seam rule stays as it is, and every change here is trust
infrastructure that the owner merges.

### Usage (caller's view)

What a gate developer reads in `docs/process.md` after B: an audit is a gate definition that
takes a `PrivateView`, reads `getEnv` and throws on what it refuses. It runs in `lake test`, never
at build time:

    lake test -- --suite Audits

The suite imports `Main` and `MitosGateTest.Main` in its own process, without extensions, so no
gate code runs. It fails unless the audits it finds in the two are together exactly
`MitosGate.AuditRun.table`, and on any initializer in a gate module. Then it runs each audit in a
probe:

    import MitosGate.Yaml

    #eval show Lean.CoreM Unit from do
      discard <| MitosGate.Yaml.audit (← MitosGate.AuditView.PrivateView.current)
      IO.println "audit passed: MitosGate.Yaml.audit"

Writing an audit, at the end of `gate/MitosGate/Sandbox.lean`:

```lean
def audit (_ : AuditView.PrivateView) : CoreM Unit := do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  -- the body of main's `#eval`, unchanged
```

and one line in `MitosGate.AuditRun.table`. Forgetting the line fails
`discoveryFindsExactlyTheTable`, whatever form the definition takes: discovery unfolds its type
and reads every argument (fact 11), so an alias, another result type or a defaulted argument is
found too, and a form the probe cannot call fails its probe. There is no other way to register an
audit. A mistaken caller, from a module:

```
error: audit: this file is a module, so Lean loaded its imports at the exported level, without
their private declarations, proofs, hidden bodies, init entries or declaration ranges; run the
audit from a file without a module header
```

The lock's cases: `lake test -- --suite LockCases`. A new fixture is a root of `LockFixtures` and
one `Fixture` entry with its kind. A Yaml guard on a planted declaration goes in
`gate-test/probes/YamlGuards.lean` and names the parser only through `vendorFacts`.

### Shape

Data first. `PrivateView` is a structure with a private constructor; its only maker,
`PrivateView.current`, checks the current environment with the pure `check`: not a module's, and
with extensions (a non-empty csimp map). Every audit takes one, so the requirement is in the type,
not in a convention each audit must remember. `AuditRun` owns how audits are found and run, as
pure functions with theorems: `table`, the closed list; `Entry` and `entriesOf` over a list of
modules filtered by `roots`; `takesView` and `mentions`, which tell an audit by its argument
types; `isAudit`, `auditsOf`, `initializersOf`; `probeLines`, the fixed probe text; `judge`, a
`Bool`. The list functions are core's `filter`, `map` and `flatMap`, so core's lemmas prove their
theorems, and the two differences against `table` are core's `List.removeAll`. The module of each
audit is not listed: discovery derives it.
Three functions read Lean's state and stay thin: `entries`, `runsAtImport` and `domainsOf`, which
unfolds a type and puts each argument type in weak head normal form. Both new modules
live in `gate/` under SuitesAudit's roots, so the walk that guards the gate's pure logic guards
them.

Flow, in `Suite/Audits.lean`: `Lock.importRoot` on each root, in process → `entries gateRoots` →
the union of the two `auditsOf` must equal `table`, `initializersOf` must be empty → one probe per entry with `lean` in
a child, as WatchAudit already does → `judge`. The audits change only their trigger. Yaml is the
one audit that also holds guards on planted declarations; those leave the shipped module for a
probe that only the suite runs, and the machinery they call stays in the seam file, made public.

Row C reuses Lake: the fixtures become the library `LockFixtures` (the `LintLibraries` pattern),
which `mitos-test` needs, and the case lists move into `Suite/LockCases.lean`, which loads each
fixture with `Lock.importRoot` as before. The kind guard reads `ModuleData.isModule`, Lean's own
record, and catches the one move the cases alone miss (item 13).

### Synthesis decision

Candidate 1 is the base: four rows (A, then B and C, then D), audits as
`audit (_ : PrivateView)` run from probes in a new `Audits` suite, discovery that must equal a
closed `table`, the lock's cases as a suite on a fixture library, two fixtures left without a
module header as an owner decision. It keeps one rule for every audit (each environment-reading
`#eval` becomes one function), refuses a wrong view by type, and changes no audit's checks.
Candidate 2's per-audit suites (an `AxiomAudit` with `Spec`s, a `CodeWalk` module, a
`ModuleView` suite) re-express the scans and so change what they check.

Grafted from candidate 2, exactly these:

1. **Planted modules named outside `MitosGate`.** Probed (fact 8): a planted folder with a
   `MitosGate/` tree hides the gate or is hidden. Every planted module is `Planted…`, with the
   declarations named in the namespace the audit scans. Consequence beyond the graft: candidate 1's discovery read
   gate modules by name (`isGateModule`), which a `Planted…` module fails, so `entries` takes
   `roots` (`entriesOf`, `mem_entriesOf`, `inRoots_iff`); the gate uses `gateRoots`, pinned by
   `#guard`s and B-D5, and the planted discovery cases add their own root, in a child process
   because `importRoot` sets the process's search path.
2. **The Yaml split along the seam.** Probed on the real file (fact 4): a module refuses
   `@[csimp] private theorem auditSlow_eq`. The guard declarations and their three `#eval`s go to
   a probe without a module header, the parser's names come from `vendorFacts` in the seam file,
   and the seam rule is unchanged. Changed from candidate 2: no `YamlAudit.lean`; the machinery
   stays where it is in `Yaml.lean` and only the 15 names the probe calls become public (fact 9
   says a file without a header cannot reach them otherwise), and the real audit stays in the
   seam file, so its parser names need no indirection. Fewer moved lines, one new file.
3. **Candidate 2's T11** (`public def main` in both roots, #961 (b)), as threat item 12, with
   B-D9 and D-D4 running both binaries and reading `_lean_main` in their compiled C, as
   `run-boundary.sh` does for `run/`.
4. **Candidate 2's D4**, as B-D6: a private `sorry` in a real module is green under
   `lake build` and red under `lake test`. Shown in the scratch on Sandbox and on Yaml's
   `read_size`.

The judge's corrections, each applied at synthesis (the attack pass below re-grounds the
figures): re-grounded on 19e748a7 (110 files, 33 modules, 77 without
a header; `Registry` 21 suites; the docs paragraph at lines 180 to 186 and 188 to 198, the same at
61833091; #978, now merged, does not touch them); Sandbox's IO `#eval` probed as a module (it
runs, with `meta import Lean.CoreM`, fact 5); the axiom-scan consolidation stays a follow-up;
every removed or weakened check is named in owner decision 1 or 2 with its rule; the four rows are
four issues with one task file, and the root files them.

Changes beyond the grafts, found while probing: the row A rule now names `public section`,
`meta import` and `import all` of a toolchain module, with the files that need them (facts 5 to 7);
LandCloses/Fixtures needs `import all MitosGate.Base.Text`; the audits of CheatsFixture and
LandCloses/Fixtures get explicit names, since their files' namespaces are not their modules';
LockCases' `findings` is the real moved body (candidate 1's sketch left it a stub), with
14 failure sites and 6 private names counted (candidate 1 said 13 and 5); the `L4YAML` text in
candidate 1's `AuditRun` `#guard` would break the seam rule (note under the sketch).

The attack pass, folded in: re-grounded on 529fc0f8 (113 files, 34 modules, 79 without a header;
`BuiltScan` and `Suite/BuiltCheck` added to B's importers, now 14, and to the cut line; every count,
suite total and `docs/process.md` line number recomputed); WatchAudit's module doc (lines 11 and
12) added to B's doc lines; D's key paragraph names the three warnings that D adds in
`eval/mutants`, with D-D5 reading them from CI; discovery made semantic (`domainsOf`,
`takesView`, `isAudit`, the case `anAuditInAnotherFormIsFound` and two B-D5 mutants, fact 11), so
Watch's audit is `auditedStatements` itself and the probe `discard`s its result; the union of the
two environments' audits is what equals `table`; every #977 conditional deleted (the owner closed
it); the Yaml guard probe tried as a module and kept without a header, with the probe's result in
owner decision 2; a budget for the whole `lake test` in B-D7.

### Tradeoffs accepted

- We accept that an audit failure fails `lake test`, not `lake build`, in exchange for audits
  that read every part of their closure and run every time (owner decision 1).
- We accept about 30 child `lean` runs per `lake test` (7 audit probes, the Yaml guard probe,
  K1 to K7 and their compiles, the trigger and discovery probes), in exchange for each audit
  keeping exactly its own closure, as today (budget in B-D7).
- We accept a hand-written `table` that discovery must equal, in exchange for a closed,
  reviewable list of what is audited, and failing closed if discovery itself breaks.
- We accept that every gate definition that takes a view counts as an audit, and a gate theorem
  over views cannot be written outside `AuditView`'s module without restructuring, in exchange for
  a discovery that no spelling of an audit's type escapes (fact 11).
- We accept importing the gate twice in the test driver's process (memory, B-D7), in exchange for
  running no gate initializer before the verdict.
- We accept three Lean files without a module header (owner decision 2), in exchange for keeping
  the lock's cases on such files and the Yaml guards on imported theorems read as theorems.
- We accept 15 Yaml machinery names made public, in exchange for guards that live outside the
  shipped gate and a seam file that keeps every parser name.
- We accept four rows where one PR could hold them, in exchange for closed scopes within the round
  budget and a mechanical 53-file row that changes no check.

### Alternatives considered

- **Build-time audits in modules with `import all` of what they walk.** `import all` restores one
  module's private part and is not transitive, so each audit would list its whole closure by hand
  (Watch imports 15 gate modules directly): a hand-synced list on every audit.
- **Build-time audits in modules that load the private view themselves**
  (`importModules (level := .private) (loadExts := true)`). Lake would not rerun them when only a
  private part changed (fact 3), and `loadExts` runs every initializer of the closure inside the
  build.
- **The Yaml guards kept in `Yaml.lean`, inside its audit,** with `auditSlow`, `auditFast` and
  `auditSlow_eq` public: three visibility changes instead of fifteen and no probe file, but the
  shipped gate keeps an `unsafe` fixture and exports a fixture `csimp` entry. Kept as owner
  decision 2's fallback.
- **Candidate 2's `YamlAudit.lean`.** Moves about 215 lines of machinery out of the seam file
  and threads the vendor root through `vendorDecl`; the probe would still need the same public
  names, so the move buys nothing here.
- **#961 (d) as asked: a library of the non-module gate files.** Under the package key every
  library inherits it, so the library only shows the boundary; hiding the warning needs
  `allowNonModules`, which milestone 15 bars. It survives only where nothing needs hiding: the
  two fixtures, which import nothing of the workspace.
- **Discovery in a child `lean` probe, like the audits.** The child runs every imported
  initializer first, so a gate `initialize` could forge discovery's output (fact 10).
- **Discovery by the exact type `PrivateView → CoreM Unit`** (the first draft's `isAuditType`).
  Pure and simple to state, but an alias, `CoreM PUnit` or a defaulted argument escapes it, and
  an audit in such a form would run in no probe (the attack pass's finding).
- **The Yaml guard probe as a module with `import all MitosGate.Yaml`.** Fewer files without a
  module header, and the 15 names could stay private; but a module sees imported theorems as
  axioms, and two guards fail (owner decision 2, probed).
- **Drop the non-module fixtures.** Removes 115 lock-case names and the meta checks while `core/`
  can still hold a file without a module header: owner decision 2's alternative, not a default.

### Open questions and risks

1. Should the audits, the Yaml guards and the lock's cases run in `lake test` instead of
   `lake build`, with WatchAudit's "runs the audit when it is built" case removed? Rule:
   kitimark-mode, Rounds (a removed or weakened check is a spec change for the user,
   references/pr-owner.md step 5), and What stays with the user, Trust infrastructure.
2. May three Lean files stay without a module header: the two lock fixtures in `LockFixtures`, and
   `gate-test/probes/YamlGuards.lean` in no library? Rule: kitimark-mode, references/root.md,
   Needs you (a call that changes the goal), and Rounds (dropping them weakens a check).

Defaults taken, since no rule leaves them to the user: `table` must equal discovery (not a
floor); discovery is semantic, by argument types unfolded (fact 11), not by an exact type; audits
are named `<namespace>.audit`, except Watch's, `MitosGate.WatchAudit.auditedStatements`, which
keeps its result for WatchAudit's probe; discovery runs in process; B and C run in parallel after A; the fixtures' module root is
`LockFixtures`; the probe folder is `gate-test/probes/`; the list functions are written with core's
list functions, so core's lemmas prove their theorems, and a function that would only rename a
core function is not defined (the owner's question on #998; What the proofs reuse).

Risks, each a Phase D item: the memory and time of discovery and the probes (B-D7; importing
`Main` loads Mathlib in the driver, and discovery runs `whnf` on each gate definition's type); `Watch`, `SuitesAudit`, `CheatsRun` and `CheatsFixture` were
not converted here (no Mathlib build), so their header lines are the builder's, by the row A rule;
the K1 to K7 rows rest on candidate 1's demo (a copy of main's Watch audit body in its scratch, on
planted modules), not on the real `MitosGate.Watch`; of the 53 row-A files, five were converted
here (`CtorIdx`, `Yaml/View`, `Lock`, `Lock/Canon`, `LandCloses`), so other files may need
`import all` of a toolchain module (fact 7) where a `decide` or `rfl` reduces one; a future Lean
that changes the import levels would reach `check` only through the header flag and the csimp
count, so the planted K-cases are the pin to rerun on each toolchain bump.

### Next implementation step

Row A: put the 53 files on the module system, `gate/` first, bottom-up, and show A-D2's per-file
counts unchanged and A-D3's diff limited to header lines.

### Build notes, 962-A

- Base b00f542f. Main gained three `lake test` suites after the design,
  `Suite/WorkflowCli.lean`, `Suite/WorkflowSelect.lean` and `Suite/WorkflowPins.lean`, which
  import only `MitosGateTest.Suite`, `MitosGateTest.Workspace` and the toolchain; by
  `revisit_when` they join row A, which moves 56 files. Main also gained `Suite/SandboxArgv.lean`
  and `Suite/SandboxProbes.lean`, which import `Sandbox` and so belong to B. After A, 90 of 118
  files are modules (A-D1), and the registry holds 27 suites, not 22 (A-D5).
- A-D3 prints 69 lines, three kinds, each forced by a public declaration that names a private one
  in a module:
  - 25 fixture definitions of `ShardAggregate` (2), `SuitesRecord` (5) and `SuitesVerify` (18)
    drop `private`: the public fixture theorems name them in their statements (`Unknown
    identifier`). Making the theorems private instead would take `ShardAggregate`'s 10 out of
    `CheatsFixture`'s audit, which selects theorems by the `MitosGate` prefix without
    `privateToUserName`.
  - 7 fixture theorems of `Watch/Deliver/Move.lean` become `private`: their statements build a
    `Moment`, whose constructor is private (`invalid {...} notation, constructor for Moment is
    marked as private`). The constructor stays private, so a `Moment` is still made only by
    `Moment.of` outside the file. The Watch audit selects by `privateToUserName`, so it still
    reads them.
  - 5 `@[expose]` lines in the same file, which needs `public section` (`Moment` derives with a
    private constructor, fact 6): its `rfl` theorems unfold `cut`, `finish`, `stepMs`,
    `freshSlack` and `Moment.minutes` (`Not a definitional equality`), as #954 exposed
    `Change.wakes`.
- Each of the 92 lines beyond `module`, `public import` and `@[expose] public section` was
  removed or reverted alone and its file elaborated again: all 92 are needed (27 `@[no_expose]`,
  25 definitions, 23 `import all`, 7 theorems, 5 `@[expose]`, 3 `public section`, 2
  `meta import`).
- No Mathlib build here: the cache host refuses the proxy. A-D4 to A-D6 ran in a stand-in
  workspace: the gate and gate-test sources, Batteries, and a stub `Mathlib` of the two files the
  gate imports, whose two lemmas are `sorry`, and one proof of `Watch/Wake.lean` rewritten for the
  stub. There, the build of A-D4's targets exits 0, and `lake test -- --jobs 1` gives the same
  result at main and at the head on every case: 702 pass and 23 fail in 12 suites, each failure a
  file the stand-in lacks (`core/`, `eval/`, `examples/`, `.github/`, `statements.lock`) or the
  sandbox's refusal of root. `WatchAudit` passes with its 128 statements. A-D6 fails
  `+MitosGate.Watch` with one error,
  `_private.MitosGate.Watch.Render.0.MitosGate.Watch.plantedD depends on the axiom sorryAx`. CI
  runs the real build and every suite.

### Build notes, 962-B

- Base 065a9a43 (A merged in #1037), rebased onto f3e5c76 before the PR opened, with no conflict.
  Mathlib came from its cache this time, so every run below is on the real build; the build, the
  counts and the whole `lake test` ran again after the rebase. B moves 27 files: the 7 audits and the 14 importers of the design, and
  by `revisit_when` six more that a converted file imports: `Workflow/NoCache.lean` (imports
  `Yaml`; `WorkflowCli` imports it), `Workflow/CiSelect.lean` (`Suite/CiSelect` imports it), and
  the suites `SandboxArgv` and `SandboxProbes` (both import `Sandbox`), `WorkflowNoCache` and
  `CiSelect`, which `Registry` imports. With the 3 new library files, 121 of 127 files are
  modules at f3e5c76 (B-D1; main has 91 of 123, with `Loaded.lean`, a module it gained; the
  design's 111 of 117 predates these and A's three extra suites). The six
  others: `MitosGateTest/Fixtures.lean` and `MitosGateTest/Main.lean` (D), `LockCases.lean`,
  `LockFixture.lean` and `LockFixtureMeta.lean` (C), and the probe.
- `Workflow/CiSelect.lean` imports only `Init`. `ci-lane.sh` appends `def main` after its last
  line and runs it with `lean -DwarningAsError=true --run`. As a module, its `public section`
  comes before the doc and runs to the file's end, so the appended `main` is public. Probed: a
  module whose `main` is private stops with `(interpreter) unknown declaration 'main'`, exit 1;
  with `public section` it runs, exit 0. The file's doc says so. `ci-select.test.sh`'s
  compiled-code check accepts the file. `select` reads the selector from the base commit, so this
  row's own CI runs main's copy, and the suite `CiSelect` runs the head's (16 passed).
- B-D2. Per file, the head's counts equal main's except the 7 audits' `#eval`s (Watch,
  SuitesAudit, CheatsRun, CheatsFixture and LandCloses/Fixtures 1 → 0, Sandbox 2 → 1, Yaml 4 → 0)
  and Yaml's guard 71 → 69 and theorem 10 → 7. The probe holds guard 2, theorem 3, eval 4. Over
  the design's 21 files and the probe: guard 79, theorem 99, example 33 at both (the design's 78
  predates Sandbox's eighth `#guard`). Over all 27 and the probe: guard 114, theorem 136, example
  58 at both. The `#eval` grep prints only `Sandbox.lean:306`. `L4YAML` occurs 0 times in the
  probe, `AuditView`, `AuditRun` and `Audits`. `lake exe mitos-gate imports`: 0 violations.
- A-D3's filter over the 27 files, `Yaml.lean` apart (its move is listed above), prints 75 lines:
  - the 7 audits' `#eval`s become the definitions named above, each taking a view (Watch and
    SuitesAudit also lose the `#eval` that ran them). CheatsFixture's audit moves to
    `namespace MitosGate.CheatsFixture` (an `end`, a `namespace` and the last `end` renamed);
  - SuitesAudit's two root lists (Touched checks), and `Suite.Audits.suite` in `Registry`;
  - WatchAudit: the module doc of Doc lines, the probe's call, and `withAxiom` with its case
    removed (owner decision 1);
  - `gate/Main.lean`: `public def main` (#961 (b));
  - `BuiltScan.lean`: three `rfl` theorems, `getStr?_str`, `getArr?_arr` and
    `extFromJson_extToJson`, become `private`, with `import all Lean.Data.Json.Basic`. A public
    theorem of a module is checked against exposed bodies only, and these unfold
    `Json.getStr?`, `Json.getArr?` and the file's JSON readers. Only two proofs of the file use
    them, and no audit reads `BuiltScan`;
  - `SuitesCli.lean` (`public section`: its private helpers are named by public bodies):
    `@[expose]` on `parseJobSpec`, `isFlag`, `parseVerifyGo` and `parseVerifyArgs`, which its
    three `decide` theorems reduce; `isFlag` and `decExcept` drop `private`, because an exposed
    body and the local instance name them; `import all MitosGate.Base.Text` and `import all
    Init.Data.Repr` for `parseCanonNat`;
  - `SandboxProbes.lean`: `@[expose] def suite` (its file is `public section`), since
    `Registry`'s `all_modules_nodup` reduces every suite's `module` field by `decide`, with
    `import all Init.Prelude` for `Name.beq`;
  - `CiSelect.lean`: the doc's two lines above.
- Header lines beyond `module`, `public import` and a section, each forced by the error named:
  `CheatsFixture.lean`, `import all` of `MitosGate.Base.Text`, `Init.Data.Repr`,
  `Init.Data.String.Defs` and `Init.Data.ByteArray.Lex` (its `decide` theorems reduce `verdict`,
  `hasSub` and `String`'s `<`); `Workflow/Pins.lean`, `import all
  MitosGate.Workflow.AppTokenPins` (a proof projects through `AppTokenPins.holds`,
  `@[no_expose]`: `Invalid projection`); `Workflow/Placement.lean`, `import all
  MitosGate.Yaml.View` (a `decide` reduces `Yaml.exprTok`); `LandCloses/Fixtures.lean` and
  `Registry.lean` as the design says; `Sandbox.lean` and `Yaml.lean`, the design's `meta
  import`s; `SandboxProbes.lean`, `meta import MitosGate.Sandbox` and `meta import
  MitosGateTest.Workspace` (its build-time `#eval` and `#guard`s run them); `AuditRun.lean`,
  `meta import Lean.Expr` (its `#guard`s build `Expr`s). Each `import all` and `meta import`
  line was removed alone and its file built again: every one is needed. `public section` without
  `@[expose]`, each file tried with `@[expose]`: `Sandbox` (`cannot use deriving ... @[expose]
  with AbsPath`), and `Yaml`, `SuitesAudit`, `SuitesCli`, `LandClosesCli`, `WorkflowCli`,
  `Workflow/Pins`, `Workflow/Placement`, `Workflow/NoCache` and `SandboxProbes` (`Unknown
  identifier` for a private name in a public body). `Workflow/CiSelect` builds with `@[expose]`,
  but `ci-select.test.sh`'s compiled-code check refuses any `@[` in that file.
- B-D3: `Audits` passes, 35 checks: the 18 cases, `everyTableAuditPassesOnTheGate` once per
  `table` entry (7), and one check per planted module that it compiles (11). B-D4: `WatchAudit`
  passes, 22 checks (main: 23; the removed case), and finds 127 statements at main and at the
  head, not the design's 128.
- B-D5, each pin run and reverted:
  - `check` ignores `isModule`: the build fails at `check_eq_ok_iff` and `check_module`; with
    both deleted, only `aModuleTriggerIsRefused` fails.
  - `check` ignores `csimpEntries`: the build fails at `check_eq_ok_iff` and
    `check_noExtensions`; with both deleted, only `anEnvironmentWithoutExtensionsIsRefused`
    fails.
  - `table` without `MitosGate.Yaml.audit`: `discoveryFindsExactlyTheTable` fails, naming it.
  - discovery over `[Main, Main]`: `discoveryFindsExactlyTheTable` fails on the per-program
    lists.
  - `takesView` reads `domains.take 1`: the build fails at `takesView_iff` and a `#guard`; with
    both deleted, `anAuditInAnotherFormIsFound` fails, `defaultedBefore` missing.
  - `forallTelescope` in `domainsOf`: `anAuditInAnotherFormIsFound` fails, `aliasAudit` missing.
  - `gateRoots` without `MitosGateTest`: a `#guard` of `AuditRun.Fixture` fails the build.
  - `initializersOf` without its filter: the build fails at `mem_initializersOf`; with the
    filter always false and the theorem deleted, `aGateInitializerFails` fails.
  - `judge` with `startsWith`: the build fails at `judge_eq_true_iff`, `aSecondLineFails` and a
    `#guard`.
  - `probeLines` starting with `module` (body and its stated copy): 16 checks fail, every
    `everyTableAuditPassesOnTheGate` among them. The probes stop before `current` runs, with
    `Invalid meta definition` (a module needs `meta import` to run imported code at
    elaboration), not with the design's module-header text, which `aModuleTriggerIsRefused`
    pins.
  - `YamlGuards.lean` expecting `["x"]`: `yamlGuardsPass` fails with `audit guard: … auditSlow
    csimp reasons [] …, want [x]`.
- B-D6: with `theorem read_size … := by sorry` in `Yaml.lean`, the head builds and `Audits`
  fails with `YAML audit: MitosGate.Yaml.read_size depends on axiom sorryAx`; at main
  `+MitosGate.Yaml` fails to build with the same words. With `private theorem hidden : (1 : Nat)
  = 1 := sorry` in `Watch/Time.lean`, the head builds and `WatchAudit` fails 14 checks with
  `_private.MitosGate.Watch.Time.0.MitosGate.Watch.hidden depends on the axiom sorryAx`; at main
  `+MitosGate.Watch` fails to build with the same words.
- B-D7, one run each, `getrusage` of the children (no `/usr/bin/time` here): `--suite Audits`
  36.2 s and 4138 MB, just over the design's 4 GB; `--suite WatchAudit` 28.6 s and 1613 MB at
  main, 30.3 s and 1571 MB at the head. `timeout 3000 lake test -- --jobs 1` at the head: 753 s
  and a driver peak of 8690 MB at 065a9a43, 875 s and 9822 MB after the rebase onto f3e5c76. The
  two gate environments that discovery imports in the driver's process stay until it exits (the
  only in-process import of any suite); no baseline at main was run (#1054). Both runs end
  `mitos-test: 30 suites, 4 failed`: `BuiltCheck`, `Judgment`, `SandboxArgv` and `SandboxProbes`,
  every failure the sandbox refusing root or `/usr/bin/bwrap` missing here. Every other suite
  passes. CI runs those four as a normal user.
- B-D9: `_lean_main` occurs 4 times in `.lake/build/ir/Main.c`, and `lake build mitos-gate
  mitos-test` logs no module-system warning for a converted file.
- Rebased onto 42adb7c1 after Land stopped on a conflict (#1055). Main had moved the cache-key
  check into `gate/MitosGate/Workflow/CacheKey.lean` and `Suite/WorkflowCacheKey.lean`, both
  without a module header. Three files conflicted: `WorkflowCli.lean` and `Registry.lean` keep
  this row's module header and gain `public import` of main's new file (`Registry` keeps
  `Suite.Audits` and main's `Suite.WorkflowCacheKey` in its list), and `docs/process.md`, whose
  edit this row dropped at the next rebase (below). `WorkflowCli` and `Registry` import the two new files, so by
  `revisit_when` both join this row (29 files): 123 of 129 files are modules at 42adb7c1 (main:
  91 of 125). Header lines only:
  - `Suite/WorkflowCacheKey.lean`: `module`, `public import` of its three imports and `@[expose]
    public section`, as `Suite/WorkflowNoCache.lean`.
  - `Workflow/CacheKey.lean`: `module`, `public import` of its three imports and `public section`
    without `@[expose]` (with it: `Unknown identifier collect`, a private name in the public
    `run`); `import all` of `Init.Data.String.TakeDrop`, `Init.Data.String.Slice`,
    `Init.Data.String.Pattern.String` and `Init.Data.String.Pattern.Basic`, because its three
    `isYaml` examples' `decide +kernel` reduce `String.endsWith` (`Reduction got stuck at
    "a/b.yml".endsWith ".yml"`, then `toSlice.endsWith`, `BackwardSliceSearcher.endsWith` and
    `memcmpSlice`). Each line removed alone fails the build again at the same examples. No other
    line of either file changes: their theorems, `example`s and cases are main's text.
  - The rebuilt `lake build mitos-gate mitos-test` logs no warning; `lake exe mitos-gate imports`:
    0 violations; `lake exe mitos-gate workflow cache-key .` exits 0. `lake test -- --jobs 1
    --suite Audits --suite WatchAudit --suite WorkflowCacheKey --suite WorkflowCli --suite
    Reachability`: 5 suites, 0 failed (Audits 35, WatchAudit 22 with 127 statements,
    WorkflowCacheKey 80, WorkflowCli 360, Reachability 32).
    `timeout 3000 lake test -- --jobs 1`: 1062 s, one run, `mitos-test: 31 suites, 4 failed`, the
    same four host-only failures as above (`BuiltCheck`, `Judgment`, `SandboxArgv`,
    `SandboxProbes`).
- Rebased onto 18ed72c3, after #1058 made `docs/process.md` a rules-only file with no suite list
  and no paragraph on which gate files are modules. This row no longer edits `docs/process.md`:
  the design's two items for it under 962-B (the `lake test` row naming `Audits`, the paragraph
  listing the audits) have nothing left to change, and no rule line of main's file is wrong
  after B. The rebase conflicted only in `docs/process.md`, resolved to main's text; no other
  file changed, so no file is newly converted. `lake build mitos-gate mitos-test` logs no
  warning; `lake exe mitos-gate imports`: 0 violations; `lake test -- --jobs 1 --suite Audits
  --suite WatchAudit --suite Reachability --suite WorkflowCacheKey --suite WorkflowCli`: 5
  suites, 0 failed (Audits 35, WatchAudit 22 with 127 statements, Reachability 32,
  WorkflowCacheKey 80, WorkflowCli 360).

### Build notes, 962-C

- Base f3e5c76, rebased onto 18ed72c3. Row B (#1055) was open and unmerged at both, so C starts
  from main. #1058 made `docs/process.md` a rules-only file with no suite list and no paragraph
  on which gate files are modules, so C no longer edits it: the design's item for it under 962-C
  (the `lake test` row naming `LockCases`, the paragraph's fixture sentence) has nothing left to
  change, and no rule line of main's file is wrong after C. The rebase conflicted only in
  `docs/process.md`, resolved to main's text.
- Rebased onto 08c98f59, after B (#1055) merged. The rebase conflicted in `Registry.lean`, where B
  made the file a module of `public import` lines: C's import is now `public import
  MitosGateTest.Suite.LockCases`, beside B's `Suite.Audits`, and both suites stay in `all`. It
  also conflicted in this file, where both rows add a build-notes section at the same place:
  both are kept, B's first. `Suite/LockCases.lean` was already a module, so `Registry` may
  import it; B touched none of the fixtures, `Fixtures.lean` or `LockCases`, and `Plain` and
  `Meta` still import only `Init` and `Lean`. At 08c98f59: `lake build mitos-gate mitos-test`
  logs no warning; `lake exe mitos-gate imports`: 0 violations; `lake test -- --jobs 1 --suite
  LockCases --suite Audits --suite Reachability`: 3 suites, 0 failed (LockCases 7, Audits 35,
  Reachability 32).
- CI's `lean-tests-0` at 9eaa360 failed `LintAllowlist`: `cannot load Init and Std:
  enableInitializersExecution must be run before calling importModules (loadExts := true)`. With
  B's `Audits` in the registry, CI's `--jobs 4` puts `LintAllowlist`, `LintRatchet`, `LockCases`
  and `LockHeader` in one batch, and the suites of a batch run at once in the driver's process.
  Lean's `importModules` clears that flag when it ends (`Lean.withImporting`), so `LockCases`'
  `importRoot` cleared it between `LintAllowlist`'s `enableInitializersExecution` and its import.
  Before B, `LintAllowlist` and `LockCases` fell in different batches. The suite `Context` now
  holds a mutex, which the driver sets, and `Context.importing` runs an import under it:
  `LockCases`' `findings`, `Audits`' discovery and `LintAllowlist`'s `Lint.Context.new` and fresh
  imports, the only suites that import in the driver's process. `lake test -- --jobs 4` on those
  four suites: with the driver's mutex left out, `LintAllowlist` fails as in CI (two runs of
  two); with it, 4 suites, 0 failed. A mutex, not an `initialize`, since `Audits`'
  `noGateInitializer` refuses an initializer in `MitosGateTest`.
- The kind check reads each fixture's `.olean` alone: `isModuleOf (root : Name) : IO (Option Bool)`
  runs `readModuleData` on `findOLean root`, in place of the design's `isModuleOf (env :
  Environment) (root : Name) : Option Bool` on an `importRoot` environment. It is the same field,
  `ModuleData.isModule`, of the same file. With the design's fourth `importRoot` call, the suite
  imports every fixture's closure twice in the driver's process, `Lean`'s through `Meta` included,
  and `lake test -- --suite LockCases` peaked at 4801 MB (one run); reading the `.olean` alone,
  at 2109 to 2111 MB (three runs), the cost of main's three imports. The driver keeps what it
  imported until it exits (#1054). So the suite calls `importRoot` three times, as main's
  `run_cmd`, not four (C-D2), and `kindProblem`'s `none` text names the missing `.olean`.
- `kindFindings (fs : List Fixture := fixtures) : IO (List (Fixture × Option String))`, in place
  of `IO (List String)`: the suite records one `expect` per fixture, as Fixtures and cases says
  (3), named with the kind it checks, and `mapM` gives each fixture its entry.
- One case added, `theOtherKindIsRefused`: `kindFindings` on the three fixtures with each kind
  flipped must give each a problem. Without it, a `kindFindings` that compares a fixture with its
  own listed kind (`kindProblem f (some f.isModule)`) stayed green at the head, with C-D4 the only
  run that read the flag (pin lens). With it, that mutant fails 3 checks, and an `isModuleOf` that
  returns `some false` fails 2.
- Phase D, one run each unless said; the numbers are in the PR body. C-D1: `R100` for the three
  fixtures, `D` and `A` for the two `LockCases.lean`. C-D2: 73, 37 and 5 names; `fail s!` 13 and
  `fail "` 1; `priv fx` 4 and `priv fm` 2; the body's `diff` shows exactly the design's lines.
  C-D3: `7 passed, 0 failed`. C-D4 and C-D5: the suite fails with the design's texts. C-D6: 0
  warnings, with a control of 16.

### Build notes, 962-D

- Base 2135e0b4 (B merged in #1055, C in #1056). Main added no file without a module header after
  C, so D moves the design's two files and nothing more: `Fixtures.lean` gets `module` and
  `public import` of its three imports, and `MitosGateTest/Main.lean` the same and `public def
  main`. Neither file needs a section: `Fixtures.lean` declares nothing, and `main` is the only
  declaration of `Main.lean`, made public by its own modifier, as the design names it.
- `docs/process.md` is not edited. #1058 made it a rules-only file, and the design's Doc lines
  for D (lines 199 to 209 of the old file: which packages set the key, which files Lake warns at,
  and the two roots' `public def main`) are per-package detail that #1058 moved out. Main's one
  rule line on the module system stays right after D: every package moves to the module system,
  milestone 15 tracks the rest (`eval/diff` and `eval/score` still set no key, #965 and #966),
  none sets `allowNonModules`, and an executable root that is a module declares a public `main`,
  which covers both roots.
- Why a file stays without a module header now goes in that file's own doc (#1057, item 3):
  `gate-test/LockFixtures/Plain.lean` and `Meta.lean` each gain a module doc that says so, and
  why the key logs no warning for them. `gate-test/probes/YamlGuards.lean`'s doc already says
  why. No declaration of the two fixtures changes, and `LockCases` passes on them (below).
- Phase D, one run each, on this host (root, no `bwrap`):
  - D-D1: one line, `4:requiresModuleSystem = true`; `allowNonModules` 0 times.
  - D-D2: 126 of 129 files are modules (main: 124); the three others are exactly `Plain.lean`,
    `Meta.lean` and `YamlGuards.lean`. `cnt` on `Fixtures.lean` and `MitosGateTest/Main.lean`:
    all 0 at main and at the head.
  - D-D3: 0 warnings. Control, with the key set and the two files at main's headers: 12, not the
    design's 6. Lake logs each warning twice, once when it replays the module and once for its
    `irArts` job, so 3 imports in each file give 6 lines a file. After the fixtures' docs, the
    rebuild logs 0 too, and so does `lake build LockFixtures`.
  - D-D4: `timeout 3000 lake test -- --jobs 1`, 1151 s, ends `mitos-test: 32 suites, 4 failed`
    (the registry holds 32, not the design's 24): `BuiltCheck`, `Judgment`, `SandboxArgv` and
    `SandboxProbes`, each failure the sandbox refusing root or missing `bwrap`, as in B's and C's
    notes. Every other suite passes: `Audits` 35, `WatchAudit` 22, `LockCases` 7, `Reachability`
    32, `Imports` 156. The driver's resident size, read with `ps` while it ran, was about
    11.3 GB (#1054 tracks the driver's memory; D changes no suite). `_lean_main` occurs 4 times
    in `.lake/build/ir/MitosGateTest/Main.c` and in `Main.c`, and `mitos-test --suite
    NoSuchSuite` exits 2 with the driver's message. With `public` dropped from `main`: the build
    passes, `_lean_main` occurs 0 times, and the same call answers as the toolchain's `lean`
    (`unknown module prefix 'NoSuchSuite'`, exit 1). Reverted. After the fixtures' docs,
    `--suite LockCases --suite Reachability --suite Imports`: 3 suites, 0 failed.
  - D-D5: #967 merged first, so `eval/mutants`'s files are modules and the design's three
    warnings do not arise; no package but the root and `eval/mutants` requires the root package.
    The eval lane's warning lines are read from CI and recorded in the PR body.

## Done when

- [ ] all `checks` pass locally and in CI, per row
- [ ] Phase D's numbers in each PR body
- [ ] no `sorry`, no new axioms
- [ ] each in-scope function of `threat_model` has its characterizing theorem, proved
- [ ] the PR body states both threat-model lists before its first review
- [ ] run-log record written (ops/runs/)
