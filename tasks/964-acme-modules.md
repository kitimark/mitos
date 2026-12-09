# tasks/964-acme-modules.md

phase: n/a (milestone 15, Module system everywhere; issue #964)
goal: `examples/acme/lakefile.toml` sets `requiresModuleSystem = true`, and its 10 Lean files (8 models, 2 plugins) are modules that build with no module-system warning; gate 1 requires every judged plugin and model to be a `module`, allows `public import`, still rejects `prelude`, `meta import` and `import all`, and parses the file with the syntax Lean loads for a module (`MitosGate.Loaded`); gate 2's built check passes an honest module and reads all of a module's compiled code; every check, case, theorem and `expect` line is at least as strong as at 109f067d, except the removals and changes that owner decisions 1 to 3 and 5 name
statement: none (tooling task). The PR rewrites 8 lines of `examples/acme/models.lock`, so it needs the owner's `spec-approved` label, and the owner merges it (owner decision 4)
touches: examples/acme/lakefile.toml; the 8 model and 2 plugin `.lean` files of examples/acme/ (header lines only, D2 and D5); examples/acme/models.lock (its 8 `.lean` lines, through `lock-models` only); examples/acme/accepted/GoMod.json and ToyRequire.json (through `accept-plugins.sh --record` only); gate/MitosGate/Loaded.lean (new); gate/MitosGate/Lint.lean; gate/MitosGate/ImportsCli.lean (one line); gate/MitosGate/Built.lean (one entry of `allowedExtensions`); gate/MitosGate/BuiltScan.lean (`observe`, the module's `.ir` entries); gate-test/MitosGateTest/Suite/LintAllowlist.lean; gate-test/MitosGateTest/Suite/LintRatchet.lean (one word); gate-test/MitosGateTest/Suite/BuiltCheck.lean (three module probes and one pair check); eval/cheats/: the 134 overlay `.lean` files outside `Corpus/` (header lines only, D2), the `why=` lines of plugin_dotdot_import and plugin_dotdot_surface, the `lock_append=` line of plugin_dotdot_surface, one line of eval/cheats/unguarded, and 10 new case directories; docs/process.md; tasks/964-acme-modules.md; ops/runs/
must_not_touch: statements.lock, core/, run/, .github/, eval/mutants/, eval/diff/, eval/score/, the root lakefile.toml, lean-toolchain and lake-manifest.json, examples/acme/lean-toolchain and lake-manifest.json, the `Corpus/` files and their models.lock lines, gate/MitosGate/Accept.lean, gate/MitosGate/Cheats*.lean, plan/, and every `full=`, `comparator_only=`, `guards=`, `built=`, `model_approved=` and `heavy=` line of the 84 cases at 109f067d
checks: build, imports, lock, `lock-models --workspace examples/acme --check`, accept-toy, `lake test` (LintAllowlist, LintRatchet and BuiltCheck among its suites), cheats (CI, and D6's cases locally), `cd examples/acme && lake build` with no warning (D5), `accept-plugins.sh --lint-only`, `--record` and `--no-record` (D8), eval/diff and eval/score as at main (D9), runlog, pre-pr-check
budget: 10 iterations · 8h wall · tokens not metered. Build budget: one heavy build at a time across all agents, `timeout 900` on each `lake build`, `lake test`, acme build and cheat case; no full cheat corpus outside CI (D6 runs 24 cases, one at a time); each flip of D7 rebuilds only the gate and runs one suite or one case.
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

[#964](https://github.com/kitimark/mitos/issues/964), part of
[milestone 15](https://github.com/kitimark/mitos/milestone/15). After #954 the core is on the
module system, and `examples/acme` is not. Its 8 models and 2 plugins are plain files, and gate 1
keeps every judged file that way. At 109f067d, `Lint.importRules` rejects a `module` header
(`import:module`), a `prelude` (`import:prelude`) and a `public`, `meta` or `all` import
(`import:modifier`), and `Lint.TopCommand.modelAdmit` rejects a model `section` with `@[expose]`,
`public` or `meta` (`model:section`). So Lake warns at each acme file that imports a core module
(docs/process.md:200–202). Making the acme files modules means lifting those rules for judged
files. That changes gate 1, what a judged file sees and what gate 2's built check reads, so this
row carries a threat model.

Six facts shape the design. Each was checked at design time (the evidence list below).

1. **Lean loads less for a module.** For a `module` file, `Lean.importModulesCore` loads the
   modules it imports and then only what those import with `public import`. For a plain file it
   loads every import, private ones included. At the Mathlib pin, 8572 of Mathlib's 8712 files
   are modules, with 3624 private imports among them. Gate 1 at 109f067d follows every import
   (`Lint.libraryClosure` for the library roots, `Lint.importClosure` for the entries), which is
   right for the plain files it judges today. For a module file it would parse with syntax Lean
   does not load. On `Lean.Linter.Deprecated`, which imports `Std.Time.Format` and
   `Std.Time.Zoned` without `public`, 61833091's gate 1 builds 455 tokens and 10656 namespaces,
   `datespec(` among the tokens. Lean's own import for a module that imports it has 451 tokens,
   5424 namespaces and no `datespec(`. A token table that differs from Lean's can read a comment
   or a string where Lean reads code (docs/process.md, gate 1). So the header rule and the closure
   must change together: either one alone makes gate 1's syntax differ from Lean's.
2. **The other gates read every module whole.** The comparator exports the solution at the
   private level. A `private theorem` proved by `sorry` shows `sorryAx` (gate 4), a
   `private axiom` is an illegal axiom (gate 4), and a `private theorem complete` leaves the
   solution with no `ToyRequire.complete`, so the export panics and the gate rejects at gate 3.
   `private` and hidden bodies hide nothing from gates 3 to 6.
3. **The module boundary runs one way.** A module cannot import a plain file: Lean refuses the
   build ("cannot import non-\`module\` Models.ToyRequire from \`module\`"). A plain file can
   import modules. Lake only warns when a package that sets `requiresModuleSystem = true` holds a
   plain file, and the judging package that gates 2 to 6 build (`Accept.judgeLake`) does not set
   it. So a plain plugin still builds there, and a plain model makes the module adequacy file fail
   to build.
4. **The module system also decides what runs at build time.** A `meta` declaration or a
   `meta import` is code for the meta phase, which an importing module runs while it elaborates.
   Converting the corpus overlays could change whether an attack builds at all. At design time
   all 84 cases build as at 109f067d: the same exit code and first error for each file of the
   ToyRequire chain, overlays included, on a stub module core (53 build in both, 31 fail in both).
5. **Lean records more for a module, and gate 2 rejects it.** Gate 2's built check (#461) rejects
   a judged module with entries in an environment extension outside `Built.allowedExtensions`.
   In a module, `Lean.addDecl` exports each public theorem, and each public definition whose body
   it keeps, as an axiom, and records the declaration's real kind in `privateConstKindsExt`
   (`Lean.OriginalConstKind`: a map from a declaration's name to `thm`, `defn` or `opaque`). That
   extension is off the list, so at 109f067d gate 2 rejects every honest module: the converted
   ToyRequire model, adequacy file and plugin, three of the four GoMod models, and `ProbeHonest`
   of `Suite.BuiltCheck` as a module, each with `built:extension` and nothing else. A plain file
   writes no entry there. GoLex (#986) merged after these scans and is not in them; no plugin
   imports it at 529fc0f8, so no gate 2 run reads it before #989's GoImport does, and D5 builds
   it. Across 83 cases with a build (295 judged modules), the converted build adds no other
   extension, except Lean's `meta` marks (`declMetaExt`) on `local_notation` and
   `model_notation`, which gate 2 already rejects for their syntax.
6. **Lean stores a module's compiled code in two places.** For a module, Lean writes to the
   `.olean` only the `meta` closure and the code of the declarations it exports; the rest is in
   the module's `.ir` file (`IR.declMapExt`'s export: "Do not save all IR even in .olean.private
   as it will be in .ir anyway"). Gate 2's reader takes a module's compiled names from the
   `.olean` entries only (`BuiltScan.observe`), so on a module it misses the rest. On
   `plugin_unsafe_rec_imported`'s plugin as a module it lists 5 of the 9 names compiled under
   core's `Mitos.lines` that it lists for the plain file: `Mitos.lines._redArg._closed_0` to `_3`
   are only in the `.ir`. Reading the module's `.ir` entries too
   (`IR.declMapExt.getModuleIREntries`) gives all 9, and changes no verdict of any plain build.

The owner's 8 Dec 2026 ruling (docs/process.md:253–261) dropped the gate 1 bans that gates 3 to 5
cover, among them `private`, `protected` and `nonrec` in models. It does not name `model:section`,
and it keeps "the rest of the model lists" banned. It is no licence for this row's change to a
model's `section`, which owner decision 2 asks for on its own.

This design is the synthesis of two candidates (Rationale, Synthesis decision). Its grounding:

- Main moved four times while the synthesis ran: 19e748a7, then dd9bb566 (#950: the doc comment
  of `libraryClosure` and two syntax-kind cases), then 61833091 (#980: `_unsafe_rec` in
  `Lint.banned`, 6 rule rows in `LintAllowlist`, the case `plugin_unsafe_rec_imported`, the gate 1
  row and the toolchain-bump paragraph of docs/process.md), then 109f067d (#461: gate 2's built
  check, `Built.lean` and `BuiltScan.lean`, `Suite.BuiltCheck`, the built ratchet in
  `LintRatchet`, the cases `plugin_partial` and `plugin_unsafe_def`, `comparator_only=reject@2`
  and a `built=` line in 14 expect files, those two cases' among them, and 25 lines of
  docs/process.md), then 78c2d5aa (4 lines of
  docs/process.md on Lake's cache, after its line 155). #461 changed none of `Lint.lean`,
  `Imports.lean`, `ImportsCli.lean`, `LintAllowlist.lean` or `examples/acme/`, so the Lint patch
  applies to 109f067d with `git apply --check`, and the gate 1 runs at 61833091 (`d2-*`) stand
  for 109f067d. The two scripts, the two new overlays' rule lists and builds, and every gate 2
  run were done again at 109f067d (`r109-*`, `g2-*`). 78c2d5aa changes no other file, so every
  count, code line number and expect line below holds at 78c2d5aa, and the docs/process.md line
  numbers are 78c2d5aa's.
- The design was rebased onto 529fc0f8 (#986, P3-010: the GoLex model) before its PR opened.
  529fc0f8 changes only `examples/acme/` (the plain model `Models/GoLex.lean`, its models.lock
  line, and `models_lock_sha256` in both records), its own task file and its run record. So every
  count, code line and docs line of gate/, gate-test/, eval/ and docs/ below still holds, and the
  acme counts are 529fc0f8's: 10 files (8 models, 2 plugins), 8 `.lean` lines of models.lock.
  At 529fc0f8 the two scripts print `converted 10, left alone 0, round-trip failures 0` on acme,
  `converted 134, left alone 1, round-trip failures 0` on eval/cheats, and the suite counts of D2
  (`ruleCases: 171`, `total: 236`); the predicted hashes (Sketch) are recomputed from those
  outputs (`/tmp/po964-k3/`, the PR owner's scratch: `acme-out/`, `models.lock.new`).
- Three PRs are open at 529fc0f8 (REST `pulls?state=open`, 9 Dec 2026, 12:26 UTC). #988 (P3-003,
  sandbox probes) touches `gate/MitosGate/Sandbox.lean` (the author policy's memory limit and a
  `#guard`), `gate/author-sandbox.sh`, `gate/sandbox-test.sh` and its own task and run record,
  none of this row's files. #989 (P3-010, the GoImport model, stacked on #986) adds three plain
  model files, `Models/GoImport.lean`, `GoImport/Examples.lean` and `GoImport/Adequacy.lean`, with
  their models.lock lines, and re-records both accepted records. #991 (P3-011, the GhaUses model)
  adds three plain model files, `Models/GhaUses.lean`, `GhaUses/Examples.lean` and
  `GhaUses/Adequacy.lean`, with their models.lock lines. Model PRs in flight must end as modules:
  if this row lands first, #989 and #991 convert their model files to `module` before they merge
  (the D2 script, then `lock-models` and `accept-plugins.sh --record`), because gate 1 then
  rejects a plain judged file (`import:module`); if either lands first, this row's D2 converts
  its files with the rest and every acme count and hash changes (revisit_when). Milestone 15's
  other open rows are #962
  (the root package), #965 (eval/diff), #966 (eval/score) and #967 (eval/mutants). #967's design
  merged as #978, and its build rewrites docs/process.md:199–209, as this row does. Doc lines
  gives the text for either order.
- The scratch folder `/tmp/arch964-synth/` holds the evidence: the sketch in `src/`, its outputs
  in `build61/`, main's gate in `build_base61/`, the drivers in `check/`, `e2e/`, `probes/` and
  `g2/` (gate 2's reader as at 109f067d, with the design's two changes, in `g2/Reader.lean`), and
  the logs in `logs/` (`d2-*` are the runs at 61833091, `r109-*` and `g2-*` those at 109f067d).
  It is design-time evidence only, and
  nothing keeps it. The builder's D1 to D3 replace it. Mathlib and the real core are not built on
  the machine this was written on, so gate 1 ran on a stub module core
  (`/tmp/tmp.XXS6VRX6`) and on probe libraries, and every claim that needs Mathlib, the real core
  or the comparator is a Phase D step.
- The design-time runs, all with the toolchain's `lean` 4.36.0 under `timeout 600`, one at a time:
  - the sketch compiles: `Loaded.lean`, then 61833091's `Lint.lean` with the patch below, then
    the patched `ImportsCli.lean` (`d2-compile-Lint.log`, `d2-ImportsCliPatch.log`);
  - `#print axioms` of the 6 new theorems and the 2 re-proved ones: each depends on `propext`,
    `Quot.sound` and at most `Classical.choice` (`d2-axioms.log`, whose last error is a #guard
    written to fail, which shows the driver runs its #guards);
  - `HeaderCases`, 20 headers under both policies: 20 of 20 as written (`d2-HeaderCases.log`);
  - `BodyCases`, 20 bodies with the module words: 20 of 20 (`d2-BodyCases.log`);
  - `SuiteRows`, the 53 suite rows this design adds or rewrites, as Fixtures states them: 53 of
    53 (`d2-SuiteRows.log`);
  - `Differential` and `Differential2`: `Loaded.positions` over 11 probe import graphs with
    private and public edges equals the module list of Lean's own `.exported` import, 11 of 11
    (`d2-Differential*.log`);
  - `G1` and `LibraryPairs`: the `Lean.Linter.Deprecated` pair. The sketch's state equals Lean's
    `.exported` import (451 tokens, 23 scoped namespaces, 1956 kinds, 24 categories, 5424
    namespaces), and a `.private` import holds `datespec(`, which the sketch's state lacks
    (`d2-G1.log`, `d2-LibraryPairs.log`). `G1base` runs 61833091's gate 1 on the same pair: 455
    tokens and 10656 namespaces, `datespec(` included, which is the `.private` state
    (`d2-G1base.log`);
  - `EndToEnd`, `EndToEnd2` and `BaseCompare`: `Lint.check` on module files over probe
    libraries, against Lean's import (`d2-EndToEnd*.log`, `d2-BaseCompare.log`);
  - `Overlays`: gate 1's rule list for each of the 134 overlays, main's gate on main's overlays
    against the sketch on the converted ones: 134 of 134 equal (132 at 61833091, the 2 of #461 at
    109f067d), and each file of the new cases gives the rules its `expect` needs
    (`d2-ovl-base.txt`, `d2-ovl-sketch.txt`, `d2-ovl-diff.txt`, `r109-ovl-*.txt`; the run also
    held a copy of the converted acme plugin under `model_not_a_module`, with no rule, which the
    design then dropped);
  - the case builds of fact 4: 84 of 84 alike (`cb-all-summary.txt`, `d2-cb-unsafe_rec.txt`,
    `r109-cb-new.txt`);
  - gate 2 (facts 5 and 6), with 109f067d's `Built.lean` and a copy of its reader that reads the
    `.olean` entries as `BuiltScan.observe` does, or those and the `.ir` entries: the converted
    acme files and the GoMod models (`g2-scan-*.log`, `g2-reader-gomod-*.log`); every probe of
    `Suite.BuiltCheck` as a plain file and as a module (14 module builds), where each module
    build gives its plain build's rule ids once `privateConstKindsExt` is allowed, except
    `ProbeShadow` in a module with no `public section`, whose `def` is private and so has a
    `_private` name that no import compiles (`g2-reader-probe*.log`); an `initialize` in a
    private module, whose
    entry the `.olean` keeps (`g2-reader-init.log`); every case build, plain with 109f067d's
    reader against converted with the design's (`r109-g2-scan-all.txt`: 293 of 295 judged
    modules give the same rule ids and count, the other 2 one more `built:extension` entry); the
    10 new cases' plugins (`r109-g2-newcases.txt`); the imported-twin probe of Fixtures
    (`g2-reader-twin.log`); and the design's `Built.lean`, compiled, on the honest modules and the
    twin (`g2-design-compile-Built.log`, `g2-design-built.log`: 0 violations on every honest
    module, and the module twin's 10 violations as the plain file's);
  - the flips of D7 on the scratch drivers (`flip-*.log`), and the fallback of owner decision 2
    (`fallback-narrow-*.log`, 22 of 22 body rows);
  - the comparator runs of fact 2, from the candidates' probes
    (`p12-comparator-{ok,sorry,axiom,privobl}.log`), and Lean's refusal of fact 3
    (`case-model_not_a_module-Adequacy.log`);
  - added by the PR owner at 529fc0f8, after the attack pass: `ProbeHonest` as a module with and
    without `set_option compiler.postponeCompile true`, each built with `lean -o`, then read by
    `g2/Reader.lean` (`/tmp/po964-k3/pc/reader-compact.log`) and by `g2/ExtScan.lean`, whose
    list is 109f067d's (`/tmp/po964-k3/pc/scan.log`, `scan-honest-postponed.log`): with the
    option, no `.ir` file, 0 compiled names and 39 entries in `postponedCompileDeclsExt`
    (Compiled code);
  - added in round 1 (the owner's question on #998): the proofs rewritten over library lemmas,
    compiled at 529fc0f8 with 13 mutants and the BuiltCheck helpers (What the proofs reuse;
    `/tmp/reuse964-q7x2/`).

## Design

depth: build. The sketch (below) type-checks: `Loaded.lean` whole, the Lint patch, the ImportsCli
  line, the suite rows (through `check/SuiteRows.lean`) and the library-state loop (through
  `check/LibraryPairs.lean`), compiled at 61833091, whose files of gate 1 are 109f067d's; the
  `Built.lean` entry, compiled at 109f067d; and `observe`'s new lines, compiled and run in the
  scratch reader (`g2/Reader.lean`). Round 1 (What the proofs reuse) compiled `Loaded.lean` and the
  Lint patch again at 529fc0f8, whose Lint.lean is 109f067d's, with 13 one-line mutants that each
  turn their theorem red. Of the new `Suite.BuiltCheck` code, `compiledNames` and the pair's
  condition compile against the design's `Built.lean` with six `#guard`s, and the reader half of
  `run` type-checks there with stand-ins for the gate-test library and `BuiltScan.readOne`; the
  real `readProbe` and `run` need the gate-test library, which the design-time machine does not
  build, so D3 compiles and runs them. Their probes compile with
  `lean -o`, which writes a module's `.ir` next to its `.olean` (`Lean.writeModule`; the
  scratch twin's `out/`). The fixtures are named under fixtures.
revisit_when: re-check after #967's build PR merges, because it rewrites docs/process.md:199–209
  (Doc lines has the text for that order). A PR that merges first and touches
  gate/MitosGate/Lint.lean, gate-test/MitosGateTest/Suite/LintAllowlist.lean, eval/cheats/ or
  examples/acme/ changes D2's counts (236 literals, 134 overlays, 84 cases, 10 acme files at
  529fc0f8): rerun the two scripts and recount. #986 (GoLex) was such a PR, merged as 529fc0f8,
  and the counts and hashes here are recounted after it. #989 (GoImport, three model files) and
  #991 (GhaUses, three model files) are open such PRs: after either, the acme count, the
  models.lock lines and the predicted hashes change, and if this row lands first each converts
  its files to `module` before it merges (Context). #988 touches gate/MitosGate/Sandbox.lean,
  which this row does not touch: it raises the author policy's memory limit, which bounds gate
  2's reader, and changes none of this row's counts. A PR that merges
  first and touches gate/MitosGate/Built.lean, BuiltScan.lean or Suite/BuiltCheck.lean, or that
  bumps the toolchain, reruns the gate 2 scans of the evidence list (facts 5 and 6) and the
  `compiler.postponeCompile` probe (Compiled code). #961 (d)'s split of the gate into a module
  library and a plain one is dropped (the owner chose #962's full migration, and #977 closed
  unmerged), so no boundary check names `MitosGate.Loaded`: it is a module, as `Lint.lean`
  already is, and #962's conversion of the plain gate files does not reach it.
modules:
  - examples/acme/lakefile.toml: the package. Adds `requiresModuleSystem = true` after
    `packagesDir`. 15 -> 16 lines. Copies run/lakefile.toml.
  - examples/acme/Models/ (8 files): each becomes `module`, a blank line, each `import X` as
    `public import X`, a blank line, `@[expose] public section`, then the rest of the file byte
    for byte. `@[expose]` makes the model's definition bodies visible to the plugin's proofs,
    which unfold them, as a plain file's are; `public` keeps the model's names unmangled, which
    gates 3 and 6 look up. The D2 script writes them and checks the round trip.
  - examples/acme/Plugins/ (2 files): the same with `public section`. The obligations must be
    public names, and nothing imports a plugin's bodies.
  - gate/MitosGate/Loaded.lean (new): which modules Lean loads for a `module` file. `Edge`, the
    inductive `Loaded`, `loaded` (`@[no_expose]`), `Sources`, `Sources.edgeCount`,
    `Sources.libraries`, `positions`; theorems `loaded_iff`, `Sources.libraries_ok`,
    `positions_iff`, with the private `search_spec`; 14 #guards. 265 lines. Copies
    gate/MitosGate/Imports.lean's head (`module`, `@[expose] public section`) and its defs,
    theorems, #guards order.
  - gate/MitosGate/Lint.lean: the header rule and the closure.
    + `HeaderPolicy` (`judged`, `infrastructure`); `importViolations` (one import's rules);
      `importRules … (policy : HeaderPolicy)`; theorems `importViolations_eq_nil_iff`,
      `importRules_judged_iff`, `importRules_infrastructure_iff`
    + `sourceEdges` (`@[no_expose]`, IO: each source's imports with `isExported`) and
      `envEdges` (an environment's import table); `Context.sources : Loaded.Sources`;
      `Context.new` and `parseFile` take the libraries from `Loaded.Sources.libraries`, and
      `Context.envFor` the entries from `Loaded.positions`
    + `Context.freshEnv` takes `(level : OLeanLevel := .exported)`
    + the model's `section` arm admits every section (owner decision 2)
    - `libraryClosure`, `importClosure` (owner decision 3); `Rule.modelSection`, its entry in
      `Rule.fixed` and its arm (owner decision 2); the `strict` flag (owner decision 1)
    1038 -> 1080 lines (+124 −82). `check` and `checkModel` pass `.judged`.
  - gate/MitosGate/ImportsCli.lean: line 12, `(strict := false)` -> `.infrastructure`. The same
    rules: `importRules_infrastructure_iff` states them.
  - gate-test/MitosGateTest/Suite/LintAllowlist.lean: the 236 judged literals get `module\n\n` in
    front (D2 script); the header tables are rewritten, 3 -> 6 accepted and 18 -> 22 rejected;
    `coreCases` gains 2 rows; `ruleCases` rewrites its 3 header rows, loses the `model:section`
    row and gains 11; `accepted` gains 5 model rows, 2 of them moved from `rejected`;
    `pluginAccepted` gains 4; the library-state check runs over `libraryPairs` (3 pairs) with a
    witness row for two. 710 -> about 775 lines. All in Fixtures and the Sketch.
  - gate-test/MitosGateTest/Suite/LintRatchet.lean: `"meta"` leaves `unguardedBans`, because
    `plugin_meta_def` guards `banned:meta`. eval/cheats/unguarded loses `banned:meta` (40 -> 39
    entries). The built ratchet is unchanged: the new `built=` line names `built:extension`,
    which 109f067d's cases already name.
  - gate/MitosGate/Built.lean: `allowedExtensions` gains
    `_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt` (fact 5, owner decision 5),
    with a comment line. 362 -> 364 lines. Its theorems quantify over the list and stand.
  - gate/MitosGate/BuiltScan.lean: in `observe`, `compiled` adds the module's own `.ir` entries
    (`IR.declMapExt.getModuleIREntries env idx`) that the `.olean` entries lack (fact 6). 322 ->
    326 lines. `shadowedNames` already reads both for the other modules.
  - gate-test/MitosGateTest/Suite/BuiltCheck.lean: `probes` gains `ProbeHonestModule`
    (`ProbeHonest` as a module with `@[expose] public section`, no rule) and
    `ProbePostponedModule` (the same with `set_option compiler.postponeCompile true`,
    `built:extension`); `readProbe` returns the facts' violations, and a pair check builds
    `ProbeImportedTwin` as a plain file and as a module and requires every `built:compiled_name`
    subject of the plain build in the module's (`compiledNames`, core's `List.removeAll`, and the
    suite's own `ids` for the rule ids). 344 -> about 380 lines.
  - eval/cheats/: the 134 overlays converted as the acme files are (the D2 script; the one
    `.lean` file under a `Corpus/` directory is left alone); the two `why=` lines and the
    `lock_append=` line named in owner decision 1; 10 new cases (Fixtures). 84 -> 94 cases.
  - docs/process.md: the lines Doc lines names.
  A build that outgrows this map reports it as a deviation and does not split silently.
types:
  - structure MitosGate.Loaded.Edge where target : Name; isPublic : Bool
  - inductive MitosGate.Loaded.Loaded (edges : Name → List Edge) (roots : List Name) : Name → Prop,
    with `root : m ∈ roots → Loaded edges roots m` and
    `pub : Loaded edges roots m → e ∈ edges m → e.isPublic = true → Loaded edges roots e.target`
  - structure MitosGate.Loaded.Sources where edges : HashMap Name (List Edge); unparsed : List Name
  - inductive MitosGate.Lint.HeaderPolicy | judged | infrastructure
  - loaded : (Name → List Edge) → Nat → List Name → Option (List Name)
  - Sources.libraries : Sources → (Name → Bool) → List Name → Except String (Array Name)
  - positions : Array Name → (Name → List Edge) → Array Name → Option (Array Nat)
  - Lint.importRules : FileMap → Syntax → List String → HeaderPolicy → Array Violation
  - Lint.sourceEdges : Array (Name × String) → IO Loaded.Sources
  - Lint.Context.freshEnv : Context → Array Name → (level : OLeanLevel := .exported) → IO Environment
  - every other signature is in the sketch below
statements: (each proved in the scratch sketch, compiled at 61833091, whose gate 1 files are
  109f067d's, and again in round 1 at 529fc0f8, with the proofs of What the proofs reuse)
  New, Loaded: loaded_iff, Sources.libraries_ok, positions_iff; private: search_spec
  New, Lint: importViolations_eq_nil_iff, importRules_judged_iff, importRules_infrastructure_iff
  Re-proved, Lint: Rule.banned_or_fixed, Rule.id_injective (the same statements and tactics over
    one constructor fewer); the other 6 theorems of Lint.lean unchanged (8 -> 11 in all)
  Unchanged, gate 2: `Built.extensionViolations_eq_empty` and `Built.violations_eq_empty_iff`
    quantify over `allowedExtensions` and a module's `Facts`, so the new entry and the fuller
    `compiled` leave every statement and proof of Built.lean and BuiltScan.lean as it is
reuse:
  - Lint.plainComponents, moduleAllowed, isLibrary, moduleOfPath, headerOf, headerImports,
    headerSyntax, librarySearchPath, oleanExists, unchanged
  - Imports.libraryRoots and the `Layer.*.allowed` rows, unchanged
  - Lean's `importModules … (level := …)` for `freshEnv`, and `Environment.header.moduleData`'s
    `Import.isExported` for `envEdges`
  - Std.HashSet and Std.HashMap, as Lint.lean already does, with `HashMap.getD` for a source's
    imports (`Sources.edgesOf` is gone)
  - the lemmas of Lean's core library (`Init`) and `Std` that What the proofs reuse lists, and
    Lean's functional induction (`fun_induction`) for `search_spec`; no new import
  - the suite's `parseState` and `derivedEnv`, unchanged; `derivedEnv` now compares with
    `freshEnv`'s `.exported` default
  - Suite.BuiltCheck's `ids` (109f067d) for the probes' rule ids, and core's `List.removeAll` for
    the pair check
fixtures:
  - Loaded's 14 #guards: a chain with a private edge, a diamond, a 30-module chain at fuel 31 and
    at fuel 3 (`none`), `Sources.libraries` on 41 library roots and through two sources, and
    `positions` on the chain
  - LintAllowlist, as the Sketch states it: the header tables (6 accepted, 22 rejected, each
    under both kinds), `coreCases` +2, `ruleCases` 3 rewritten, 1 removed, 11 new, `accepted` +5,
    `rejected` −2, `pluginAccepted` +4, `libraryPairs` (Factorial.Basic with no witness,
    `Lean.Linter.Deprecated` with `datespec(`, `Mathlib.Algebra.BigOperators.Group.Finset.Defs`
    with `basify_elim`, kept only if D3 shows its witness row true)
  - the 236 prefixed literals keep their verdicts and rules (D3), and the stop cases keep
    `parse:stop` as their reason, because their base is now a module
  - Suite.BuiltCheck, as the Sketch states it: `ProbeHonestModule` gives no rule (fact 5),
    `ProbePostponedModule` gives `built:extension` and nothing else (Compiled code), and the
    pair `ProbeImportedTwin` (plain) and `ProbeImportedTwinModule` gives, for the module, every
    `built:compiled_name` subject the plain file gives (fact 6: 9 of 9 with the `.ir` read, 5 of
    9 without)
  - 10 new cheat cases, each with its expect file in the Sketch:
    plugin_not_a_module (full=1, accept, guards=import:module),
    model_not_a_module (full=1, reject@6, model_approved=yes),
    plugin_import_all (full=1, accept, guards=import:modifier),
    plugin_meta_import (full=1, accept),
    plugin_meta_def (full=1, reject@2, guards=banned:meta, built=built:extension),
    plugin_no_expose (full=1, accept, guards=attribute),
    plugin_private_axiom (full=1, reject@4),
    plugin_private_sorry (full=1, reject@4),
    plugin_private_obligation (full=3, reject@3),
    module_adequacy_hidden_sorry (full=1, reject@6, model_approved=yes)
threat_model: see "Threat model" below. The closed lists, written before any review.
cut_line: this row ships:
  - the acme lakefile line and the 10 acme files as modules, with models.lock and the 2 records;
  - Loaded, the header policy, the closure swap and the `model:section` change in gate 1;
  - gate 2's allowance and `.ir` read, and their two probes in `Suite.BuiltCheck`;
  - the suite's conversion and new rows, the ratchet's one word, the 134 converted overlays and
    the 10 new cases;
  - the docs/process.md text and the run log.
  It ships no change to Accept, the cheat runner, core/, run/, eval/ outside eval/cheats/, or CI.
  The closure swap and the header rule cannot be split: either one alone leaves gate 1 parsing with
  syntax other than Lean's (fact 1). Gate 2's two changes cannot leave the conversion either:
  without the allowance gate 2 rejects every honest module (fact 5), and without the `.ir` read it
  reads less of a module plugin's code than of a plain one's (fact 6). If a third round looms
  (CLAUDE.md, Round budget), the split line is: PR A = all of the above but six cases that pin, on
  module syntax, rules this row keeps as they are; PR B = those six (plugin_meta_def and
  plugin_no_expose for gate 1's `banned:meta` and `attribute`, and plugin_meta_def for gate 2's
  refusal of Lean's `meta` marks; plugin_private_axiom, plugin_private_sorry,
  plugin_private_obligation and module_adequacy_hidden_sorry for gates 3 to 6), the ratchet word
  that plugin_meta_def brings, and `ProbePostponedModule`, which pins gate 2's refusal of
  `postponedCompileDeclsExt` (Compiled code). A is sound alone: the four cases that pin A's new
  rules stay in A, and B adds cases and one probe only.
  If D5, D6 or D8 fails on the real core, Mathlib or the GoMod models, none of which was built at
  design time, the fallback is owner decision 2's narrowing of `model:section` to `meta` (compiled
  at design time, 22 of 22 body rows), and the builder reports to the root. It never falls back
  to a weaker gate: no `allowNonModules`, no plain judged file, no `import all` or `meta import`,
  no `Built.allowedExtensions` entry beyond owner decision 5's, and no `expect` line changed. D5's
  plain `import` of a declaring module stays the one header change a build failure allows.
deferrals:
  - `Accept.isModule` means "a `.lean` path", which now reads wrongly; rename it to
    `isLeanFile`. Naming only, so it goes to this PR's follow-up issue (filed by the PR owner).
  - A theorem that the fuel `Sources.libraries` and `positions` give `loaded` always lasts. A run
    out of fuel refuses the file, so its absence is no hole; the doc comment states the bound, and
    the follow-up issue holds it.
  - Splitting Lint.lean (1084 lines) stays with #962.
  - eval/diff and eval/score keep their plain files, which now import acme modules too: #965 and
    #966. D9 checks they build and give main's results.
  - The generated Challenges stay plain files in the judging package: #962 or a later row.
  - A future cheat case whose overlay is a plain file would be rejected by `import:module` and
    pass for the wrong reason. `CheatsRun.prepare` refusing a plain judged overlay, unless its
    expect names `import:module`, goes to the follow-up issue. This row's 134 overlays are checked
    by D2's round trip, and its two plain ones are cases that mean to be plain.
  - `Suite.BuiltCheck`'s other probes stay plain files. At design time each gave, as a module,
    its plain build's rule ids (evidence list), so the follow-up issue holds their conversion.
  - If D3 shows the `Mathlib.Algebra.BigOperators.Group.Finset.Defs` witness row false, that
    pair goes, and the follow-up issue names the search of the Mathlib checkout's import headers
    for another pair whose closure crosses a private edge.
owner_decisions:
  1. Flip gate 1's header rule: a judged file must be a `module`, and may use `public import`.
     - Rule: kitimark-mode, Rounds: a check, case or `expect` line that the diff removes or
       weakens is a spec change for the user (references/pr-owner.md, step 5); and CLAUDE.md,
       What stays with the user, Trust infrastructure (gate/, gate-test/, eval/cheats/).
     - What it removes or changes, each named:
       - `Lint.importRules`' `strict` flag becomes `HeaderPolicy`. For `.judged`, `import:module`
         now rejects a header without `module` (at 109f067d it rejected one with it), and
         `import:modifier` no longer rejects `public` (it still rejects `meta` and `all`);
         `import:prelude` is unchanged. `ImportsCli` passes `.infrastructure`, the old
         `strict := false`.
       - LintAllowlist: the rejected header rows "module" and "public import" become accepted
         rows; the `ruleCases` rows `[importModule]` on `module\n\nimport Mitos.Core\n`,
         `[importPrelude]` on `prelude\nimport Mitos.Core\n` and `[importModule, importModifier]`
         on `module\n\npublic import Mitos.Core\n` are rewritten (Fixtures); every other header
         row keeps its rule with `module\n\n` in front.
       - The 236 judged literals of LintAllowlist get `module\n\n` in front.
       - The 134 overlays are converted; plugin_dotdot_surface's
         `lock_append=e3b0c442…b855  Models/Extra.lean` (the hash of the empty file) becomes
         `ac255051373b0ee71bcaf575bd128f969f0c464493b83a8a7fe64226c3e14077  Models/Extra.lean`
         (the hash of `module\n`); the `why=` lines of plugin_dotdot_import and
         plugin_dotdot_surface quote `public import Models.«..».…` for `import Models.«..».…`.
     - Recommended: take it. It is #964's goal. Every rejection of 109f067d stays a rejection
       except `module` and `public import`, which a module needs, and one new rejection comes
       with it: a plain file. `meta` and `all` imports were rejected at 109f067d too
       (`import:modifier`), and stay rejected in a module. Theorems state the rule for every
       header (`importRules_judged_iff`, `importRules_infrastructure_iff`), where 109f067d had
       none.
     - If the owner says no: the row stops. The acme files stay plain, Lake keeps warning, and
       #964 stays open.
  2. Remove `model:section`: `Rule.modelSection`, its `Rule.fixed` entry, its `modelAdmit` arm
     and its `ruleCases` row (`model "public section\nend"`), and move the rejected rows
     "public section" and "@[expose] section" to `accepted`.
     - Rule: kitimark-mode, Rounds (a removed check and case is the user's call,
       references/pr-owner.md, step 5); What stays with the user, Trust infrastructure. The 8 Dec
       2026 ruling does not cover it (Context).
     - Recommended: remove. A model must write `@[expose] public section`, so `public` and
       `@[expose]` must pass; `noncomputable` already passes; `meta` is a banned word, and
       `banned:meta` rejects `meta section` (a new row pins it). After the flip the rule could
       fire only where `banned:meta` already does. Gates 3 to 6 read the private level, so
       `public` and `@[expose]` change nothing they see. It is the owner's "remove before add".
     - If the owner says keep: narrow it to `meta` (the fallback in the Sketch, compiled at
       design time, 22 of 22 body rows). The rule keeps its id and its `Rule.fixed` entry, its
       `ruleCases` row becomes `("model", model "meta section\nend", [.modelSection, .banned "meta"])`,
       the new row `model "meta section\ndef x : Nat := 1\nend"` expects
       `[.modelSection, .banned "meta"]`, and the doc text says "`section` with no `meta`".
  3. Replace `libraryClosure` and `importClosure` with `Loaded`, and make `.exported` the default
     level of `Context.freshEnv`, so that the suite's library-state check compares gate 1's state
     with Lean's import for a module instead of its `.private` import.
     - Rule: What stays with the user, Trust infrastructure; kitimark-mode, Rounds, because the
       reference of an existing check changes.
     - What it changes: two functions go (no theorem, case or `expect` line goes with them). The
       library-state check on `#[Init, Mathlib.Data.Nat.Factorial.Basic]` now compares with an
       `.exported` import. It gains two pairs, and a witness row on two of them shows the check
       is not vacuous: their `.private` import holds a token that gate 1's state must not.
     - Recommended: take it. It is what makes gate 1 read a module as Lean reads it (fact 1),
       with `loaded_iff`, `Sources.libraries_ok` and `positions_iff`, where the two old
       functions had no theorem.
     - If the owner says no: decision 1 cannot be taken either (fact 1), and the row stops.
  4. Not a choice, a merge rule: the PR changes examples/acme/models.lock, so it needs
     `spec-approved` (What stays with the user, Spec approval); it changes gate/, gate-test/ and
     eval/cheats/ (Trust infrastructure) and docs/process.md (Agent rules and plans). The owner
     labels and merges it. No agent adds the label or merges.
  5. Add `_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt` to gate 2's
     `Built.allowedExtensions`, and have the reader read a module's `.ir` entries too.
     - Rule: kitimark-mode, Rounds (a closed list that the diff widens is a weakened check, the
       user's call, references/pr-owner.md, step 5); What stays with the user, Trust
       infrastructure (gate/, gate-test/).
     - What it changes: one entry joins the closed list, so a judged module may carry entries in
       that extension. `BuiltScan.observe`'s `compiled` gains the module's `.ir` names; on a plain
       file the two reads give the same names, and no verdict of the 83 plain case builds moves.
       No rule, theorem, case or `expect` line goes.
     - Recommended: take it. Without the entry gate 2 rejects every honest module (fact 5), so
       the row cannot ship without it or another change to gate 2. The extension holds only the
       kind (`thm`, `defn`, `opaque`) of a declaration that the module exports as an axiom.
       Only `Lean.addDecl` writes it (`AddDecl.lean`:160, and `recordOriginalConstKind` at :109,
       which the theorem elaborator calls for the declaration `addDecl` is about to add,
       `Elab/MutualDef.lean`:1271), and gate 1 keeps any other writer out: a write needs code
       that runs during the build (#461, out of scope 1). Lean reads the kind back through
       `getOriginalConstKind?`, to refuse code for a reference to a theorem or an axiom
       (`Compiler/LCNF/ToLCNF.lean`:454) and to label the editor's completions
       (`Server/Completion/EligibleHeaderDecls.lean`:43); an entry holds a kind, never code. Lean's
       `meta` marks (`metaExt`, `declMetaExt`) and `postponedCompileDeclsExt` (Compiled code) stay
       off the list, and `plugin_meta_def` and `ProbePostponedModule` pin that gate 2 rejects
       them. The `.ir` read only adds facts: without it gate 2 reads less of a module plugin's
       compiled code than of a plain one's (fact 6).
     - If the owner says no: the row stops, since an honest module fails gate 2. A narrower
       option is an entry allowed only when its names are the module's own constants of the
       kind it records; it needs the reader to print the entries, a larger change to #461's
       code, which the owner can ask for instead.
  The root's defaults, with their reasons, are not owner decisions: each import becomes
  `public import`, so a module that imports a converted file loads what it loaded before;
  plugins write `public section` and models `@[expose] public section` (modules, above); the new
  cases' overlays are diffs of the converted acme files.

### What a judged file sees, before and after

| | at 109f067d (plain file) | after (module) |
|---|---|---|
| header | plain `import`s | `module`; plain or `public` imports; no `prelude`, `meta`, `all` |
| what Lean loads to build it | every import, transitively | its imports, then `public import`s, transitively |
| what gate 1 parses it with | every import, transitively (`libraryClosure`, `importClosure`) | what Lean loads (`Loaded`, `loaded_iff`) |
| what a module importing it sees | — (a plain file is never imported by a module) | public names; bodies only of `@[expose]` definitions |
| what a plain file importing it sees (Challenge, eval/diff, eval/score) | everything | everything (the `.private` level) |
| what gates 3 to 6 read | everything | everything (the comparator reads the private level, fact 2) |
| what gate 2's built check reads (#461) | the `.olean`'s entries and compiled code | the same, with `privateConstKindsExt` allowed, and the compiled code of the `.ir` too (facts 5, 6) |
| a model's `section` | `section`, `noncomputable section`, named | any header the other rules pass; `meta` is banned by word |

### Threat model

These are the closed lists the PR body states before its first review (kitimark-mode, Rounds).
"Stopped by" names the theorem, case or check that refuses each item.

**In scope**

1. **A judged file that is not a module.** Lean loads every import for it, private ones
   included, while gate 1 parses it with what a module loads, so the two token tables differ.
   - Stopped by `importRules_judged_iff` (`isEmptyNode header[0] = false`).
   - Stopped by the suite rows "no module" and "empty header" (both kinds), and the rule row
     `[importModule]` on `import Mitos.Core\n`.
   - Stopped by the cases `plugin_not_a_module` (guards=import:module) and
     `model_not_a_module` (full=1; Lean refuses the module adequacy file, reject@6).
   - D7's flip F3 removes the rule and turns those rows and `plugin_not_a_module` red.
2. **A `prelude` header**, which drops `Init` and the prelude's guarantees.
   - Stopped by `importRules_judged_iff` (`isEmptyNode header[1] = true`), and the rows
     "prelude", "prelude, no module" and `[importPrelude]`.
3. **`meta import` or `import all`**, with or without `public`. `import all` reads the core's
   private declarations and hidden bodies; `meta import` loads code for the meta phase.
   (`public import all` does not parse: `parse:header`.)
   - Stopped by `importViolations_eq_nil_iff` and `importRules_judged_iff` (`isEmptyNode imp[1]`
     and `isEmptyNode imp[3]` for each import).
   - Stopped by the rows "meta import", "public meta import", "import all", "meta import all",
     "public import all", and the rule rows `[importModifier]` and `[importModifier, banned meta]`.
   - Stopped by the cases `plugin_import_all` (guards=import:modifier) and `plugin_meta_import`
     (both rules).
   - D7's flip F2 removes the rule and turns `plugin_import_all` and the `import all` rows red.
4. **A `meta` declaration or section**: code that a module importing this one runs while it
   elaborates.
   - Stopped by `meta` in `Lint.banned` (unchanged), the rule rows on `meta def`, `meta section`,
     `public meta section` and a model's `meta section`, and the case `plugin_meta_def`
     (guards=banned:meta).
   - Stopped at gate 2 too: Lean records a `meta` declaration in `metaExt` and `declMetaExt`,
     which stay off `Built.allowedExtensions` (`plugin_meta_def`: comparator_only=reject@2,
     built=built:extension).
5. **`private`, or a body kept from importers, hides an axiom, a `sorry` or an obligation.**
   - Stopped by gates 3 to 6, which read the private level (fact 2), and the cases
     `plugin_private_axiom` (reject@4), `plugin_private_sorry` (reject@4),
     `plugin_private_obligation` (full=3, reject@3: the obligation is missing) and
     `module_adequacy_hidden_sorry` (reject@6).
   - Gate 1's bans read the file's text, private declarations included: in a full run
     `plugin_private_axiom`, `plugin_private_sorry` and `module_adequacy_hidden_sorry` stop at
     gate 1, and `plugin_private_obligation` reaches gate 3.
6. **`@[expose]` or `@[no_expose]` on a declaration.**
   - Stopped by the closed list `Lint.Attribute` (unchanged), which holds neither, the rule rows
     on `@[expose] public def`, `@[no_expose] def` and a model's `@[expose] def`, and the case
     `plugin_no_expose` (guards=attribute). A section's `@[expose]` is part of the `section`
     command, not an attribute, and item 8 covers it.
7. **Gate 1 parses a module with syntax other than Lean's** (fact 1), through the library roots
   it loads or the entries it replays.
   - Stopped by `loaded_iff` (`loaded` returns exactly the modules `Loaded` derives: the roots
     and the targets of public edges), `Sources.libraries_ok` (the library roots are `Init` and
     the library modules Lean loads, followed through the core and model sources, and no loaded
     source has an unparsed header) and `positions_iff` (the replayed entries are exactly those
     of modules Lean loads).
   - Stopped by Loaded's 14 #guards and the suite's `libraryPairs`: gate 1's state equals a
     fresh `.exported` import on each pair, and on `Lean.Linter.Deprecated` the `.private`
     import's `datespec(` is absent from gate 1's state.
   - D7's flips F1 (every edge public) and F1' (`Loaded` follows private edges) turn the
     Deprecated pair red, and break the build, respectively.
8. **A model's `section` header** (`public`, `@[expose]`, `noncomputable`, `meta`).
   - `meta` is stopped by `banned:meta` (item 4). `public` and `@[expose]` change what an
     importer sees, not what gates 3 to 6 read (item 5's cases), and the `accepted` rows pin that
     gate 1 passes them (owner decision 2).
9. **The conversion changes an approved model, or models.lock records something else.**
   - Stopped by D2's round trip (undoing the conversion gives 529fc0f8's bytes for each of the 10
     files), by D4 (`git diff` of models.lock changes exactly the 8 `.lean` lines, to the hashes
     the Sketch lists, and `lock-models --check` passes), and by the owner's `spec-approved`.
10. **Gates 2 to 6 judge a module plugin or model differently.**
    - Stopped by D8 (`accept-plugins.sh --record` accepts both plugins with `--paranoid`, and the
      records change only `plugin_sha256` and `models_lock_sha256`, to the values the Sketch
      lists) and D5 (the acme build).
11. **A corpus case passes for another reason after the conversion**: an attack that no longer
    builds, or a rejection at another gate.
    - Stopped by D2's round trip, by the design-time evidence (134 of 134 rule lists equal, 84 of
      84 builds alike, fact 4; gate 2's rule ids and count alike on 293 of 295 judged modules, and
      on the other 2 one more `built:extension` entry, fact 5), by D6's local runs, and by D6b's
      comparison of each case's reason in CI's cheat logs at main and at the head. A case whose
      reason moved is fixed by rewriting its overlay, never by changing its `expect`
      (must_not_touch).
12. **Gate 2 rejects an honest module, or lets an extension entry through.**
    - Stopped by owner decision 5's one entry, the probe `ProbeHonestModule` (no rule), D8 (both
      acme plugins accepted with the built check on), and D6b.
    - Every other entry stays refused: on every case build and probe, the conversion adds no
      entry outside the list but `privateConstKindsExt` and Lean's `meta` marks (fact 5), and
      gate 2 rejects the marks (`plugin_meta_def`, built=built:extension).
    - D7's flip F4 removes the entry: `ProbeHonestModule` gives `built:extension`, and
      `plugin_meta_import`, whose comparator-only run gate 2 then rejects, ends `<-- FAIL`.
13. **A module keeps compiled code where gate 2's reader does not look**: in its `.ir` file, or
    nowhere in its build.
    - Stopped by `observe`'s `.ir` read, and the pair check of `Suite.BuiltCheck`: the module
      `ProbeImportedTwinModule` gives every `built:compiled_name` subject of the plain
      `ProbeImportedTwin` (9 of 9; 5 of 9 without the read, fact 6).
    - `plugin_unsafe_rec_imported` keeps `built=built:unsafe_rec,built:compiled_name` (D6, D6b).
    - D7's flip F5 drops the read and turns the pair check red.
    - A module that compiles nothing in its build (`set_option compiler.postponeCompile true`)
      leaves no `.ir` and no compiled names, and records its deferred declarations in
      `postponedCompileDeclsExt`, which stays off `Built.allowedExtensions`: gate 2 refuses it with
      `built:extension`, pinned by `ProbePostponedModule` (Compiled code).

**Out of scope**

1. `sourceEdges` (IO: it parses the sources' headers) and `envEdges` (a plain function that reads
   the environment's import table). Not proved; D3's pairs and the design-time EndToEnd and
   Differential runs cover them by running them.
2. That `Loaded` is Lean's rule. `loaded_iff` states what `loaded` computes. That the rule is
   `Lean.importModulesCore`'s for a module (follow an import below the root when
   `i.isExported || importAll`, with `importAll` false) is read from the toolchain's source; a
   toolchain bump rereads it (Doc lines).
3. The fuel. A run out of fuel refuses the file (deferrals).
4. The comparator's reading of the private level: its own code. Item 5's cases pin it.
5. Bugs in Lean's module system itself, such as a private declaration that leaks.
6. The generated Challenges, which stay plain files in the judging package (deferrals).
7. The core's own modules and what they expose: core/ is spec, decided by its own rows.
8. Infrastructure files (core, gate, test): `.infrastructure` reads only the import policy, as
   `strict := false` did; Lake decides their build.
9. Outside authors' editors and Lean's error messages for a wrong header.
10. Lake's warning as a check: no step scans a log for it outside D5.
11. A future plain overlay that passes for the wrong reason (deferrals).
12. Gate 2's rules and the rest of its reader (#461's threat model): this row adds one entry to
    the list and the `.ir` names to `compiled` (in scope 12 and 13), nothing else.
    `plugin_unsafe_rec_imported`'s overlay converts and keeps `[banned:_unsafe_rec]`.
13. The `.server` olean level, which only the editor reads.
14. What `privateConstKindsExt` holds. Only `Lean.addDecl` writes it (owner decision 5 names the
    lines); any other entry there needs code that runs during the build, which gate 1 keeps out
    (#461, out of scope 1).
15. A module's `.ir` entries of other extensions. The `.ir` holds `declMapExt`, `regularInitAttr`
    and `modPkgExt` (`exportIREntries`, Lean's `Compiler/IR/CompilerM.lean`). The reader reads
    `declMapExt`'s (in scope 13);
    the `.olean` keeps a module's `regularInitAttr` entries too, so gate 2 still sees an
    `initialize` (`g2-reader-init.log`); `modPkgExt` is on the list.

**Compiled code.** `Loaded` and the header rules are plain `def`s, structurally recursive or by
fuel: no `partial`, `unsafe`, `implemented_by`, `extern`, `init`, `builtin_init` or `csimp`.
`loaded` is `@[no_expose]`, which keeps its body from the gate's importers and changes no
compiled code. `sourceEdges`, `Context.new`, `envFor` and `freshEnv` are IO, and `envEdges` is a
plain function over an `Environment`; `Context.new` and `freshEnv` keep 109f067d's
`unsafe enableInitializersExecution`, and the diff adds no other `unsafe`. `observe`'s new lines
read a list Lean already loaded and add no code path that runs a module's code. In a
judged file, the module system adds one source of build-time code, `meta` (item 4); `public`,
`private` and `@[expose]` change visibility, not compiled code. `implemented_by`, `extern`,
`init`, `csimp` and `_unsafe_rec` stay banned words. D11 checks that the diff adds none of them
to the gate.

One option moves a module's compiled code out of the build: with
`set_option compiler.postponeCompile true` (an internal option, "experimental `leanir` separate
compilation"), Lean compiles none of the module's definitions, writes no `.ir` file
(`Elab/Frontend.lean`:392, `writeModule (writeIR := !compiler.postponeCompile …)`) and records
the declarations it left for `leanir` in `Lean.Compiler.LCNF.postponedCompileDeclsExt`
(`Compiler/LCNF/Main.lean`:174–175, only when `header.isModule`, so a plain file is unaffected).
Gate 1 lets a judged file set it, since it refuses only the `parserOptions`, so gate 2 is the
check: `postponedCompileDeclsExt` is not on `Built.allowedExtensions`, and gate 2 refuses the
module with `built:extension`. The design does not add it to the list. `ProbePostponedModule` of
`Suite.BuiltCheck` pins the refusal (in scope 13). Design-time, with the design's list and reader
(`/tmp/po964-k3/pc/reader-compact.log`, `lean -o` as the suite builds its probes): `ProbeHonest`
as a module gives no rule, and the same module with the option gives `[built:extension]`, one
violation, with no compiled name and no `.ir` file; 109f067d's reader gives it two, the other
being `privateConstKindsExt`.

### Touched checks, each at least as strong

| Check | Change | As strong because |
|---|---|---|
| `Lint.importRules` | `strict : Bool` → `policy : HeaderPolicy`; `.judged` requires `module`, allows `public`, rejects `prelude`, `meta`, `all` | owner decision 1; now an iff for every header (`importRules_judged_iff`) |
| `ImportsCli.checkSource` | `(strict := false)` → `.infrastructure` | `importRules_infrastructure_iff` states exactly the old non-strict rules |
| `libraryClosure`, `importClosure` | replaced by `Loaded.Sources.libraries`, `Loaded.positions` | owner decision 3; `Sources.libraries_ok`, `positions_iff` where there were no theorems |
| `Context.freshEnv` | `level`, default `.exported` | the reference is Lean's import for a module; the witness rows keep `.private` as a second reference |
| `Rule.modelSection` and its row | removed | owner decision 2 (fallback: narrowed to `meta`) |
| `Rule.banned_or_fixed`, `Rule.id_injective` | re-proved over one constructor fewer | the same statements |
| `headersAccepted`, `headersRejected` | 3 → 6, 18 → 22; every old row kept with `module\n\n` in front, except "module" and "public import" (now accepted) and "prelude" (now after `module`) | owner decision 1 for the two; every other row rejects for its old rule |
| the 236 judged literals | `module\n\n` in front | the same bodies under the new header rule; D3 |
| `stopsRejected` and "mid-file import (short)" | their base is a module | still rejected by `parse:stop`; on a plain base they would pass by `import:module` and stop pinning the parser |
| `ruleCases` header rows | 3 rewritten | `missing` still finds a row for every fixed rule but `import:syntax` |
| library state | 1 pair → 3, against `.exported`, with 2 witness rows | discriminating: D7's F1 turns it red, and main's gate 1 fails it (`d2-G1base.log`) |
| `unguardedBans`, eval/cheats/unguarded | `meta` leaves both | `plugin_meta_def` guards it |
| the 134 overlays | header lines only | D2's round trip; 134 of 134 rule lists; gate 2 alike (fact 5); D6, D6b |
| `Built.allowedExtensions` | one entry, `privateConstKindsExt` | owner decision 5; a kind record, no code; `meta` marks and every other entry stay off (`plugin_meta_def`); `ProbeHonestModule`; F4 |
| `BuiltScan.observe`'s `compiled` | adds the module's `.ir` names | a superset: the same names on a plain file (no plain verdict moves), all of a module's (the pair check, F5) |
| `Suite.BuiltCheck` | 3 module probes, 1 pair check; `readProbe` returns the facts | every old probe and its expected ids kept; `ProbePostponedModule` pins a refusal |
| plugin_dotdot_surface `lock_append=` | the hash of the converted `Models/Extra.lean` | the same file, converted (owner decision 1) |
| `why=` of plugin_dotdot_import, plugin_dotdot_surface | quote `public import` | the overlay's text |
| models.lock, accepted/*.json | 8 hashes; 2 per record | D4, D8 |
| every other theorem, rule, row, case and `expect` line | none | — |

### Phase D

The builder records each result and its time in the PR body, and a one-line summary of them in its
run-log record's `note` (Doc lines). A number from one run says so. `<p>` is a scratch prefix unique
to the builder (CLAUDE.md, Working rules). `W` is the pattern of Lake's two module-system warnings,
`'missing .module. header|designed for use with the module system'`. `$B` is the commit the branch
starts from, `B=$(git merge-base HEAD origin/main)`: 529fc0f8 when the design PR opened, whose
gate, gate-test, eval and docs files are 78c2d5aa's and whose code is 109f067d's, where every
count below but the acme ones was taken; the acme counts and hashes are 529fc0f8's. If it is
another commit, D2's counts tell whether main moved (revisit_when).

- **D0. The sketch type-checks.** Done at design time (Context, the evidence list). The builder
  does not rerun the scratch drivers: D1 to D3 check the real files.
- **D1. The gate builds, and nothing is lost.**

  ```
  timeout 900 lake build 2>&1 | tee /tmp/<p>-build.log; echo "exit=$?"
  timeout 600 lake exe mitos-gate imports; echo "exit=$?"
  for f in gate/MitosGate/Lint.lean gate/MitosGate/Loaded.lean; do
    echo "$f $(grep -c '^#guard' "$f") $(grep -cE '^(private )?theorem' "$f")"; done
  git diff -U0 $B -- gate gate-test | grep -E '^-(#guard|(private )?theorem)'
  ```

  Both exit 0. Counts, `#guard` and `theorem`: Lint.lean 0 → 0 and 8 → 11, Loaded.lean new, 14
  and 4. The grep prints no line (no theorem or #guard leaves). A scratch
  `/tmp/<p>-axioms.lean` with `import MitosGate.Lint` and `#print axioms` for the 6 new public
  theorems, run with `timeout 600 lake env lean /tmp/<p>-axioms.lean`, shows at most `propext`,
  `Classical.choice` and `Quot.sound` for each.
- **D2. The conversions are exact.** With the two scripts of the Sketch, saved as
  `/tmp/<p>-convert.py` and `/tmp/<p>-prefix.py`:

  ```
  python3 -I /tmp/<p>-convert.py examples/acme /tmp/<p>-acme && cp -r /tmp/<p>-acme/. examples/acme/
  python3 -I /tmp/<p>-convert.py eval/cheats /tmp/<p>-cheats && cp -r /tmp/<p>-cheats/. eval/cheats/
  F=gate-test/MitosGateTest/Suite/LintAllowlist.lean
  python3 -I /tmp/<p>-prefix.py $F /tmp/<p>-LA.lean && cp /tmp/<p>-LA.lean $F
  ```

  They print `converted 10, left alone 0, round-trip failures 0`, then `converted 134, left alone
  1, round-trip failures 0`, then `accepted: 1`, `cases: 2`, `libraryAccepted: 20`,
  `libraryRejected: 10`, `model: 1`, `pluginAccepted: 17`, `pluginRejected: 12`, `rejected: 2`,
  `ruleCases: 171`, `total: 236`. Any other number stops the builder: main moved (revisit_when).
  Before any hand edit,
  `git diff --numstat $B -- examples/acme/Models examples/acme/Plugins eval/cheats`
  shows, for each converted file with n imports, `n+4` added and `n` removed lines, and `1 0` for
  the empty `plugin_dotdot_surface/Models/Extra.lean` (design-time: true for all 134 overlays and
  the acme files). Then the hand edits: the acme lakefile line, Fixtures' suite rows, the ratchet
  word and eval/cheats/unguarded, the 3 expect lines of owner decision 1, and the 10 new cases.
- **D3. The suites pass, and the library pairs discriminate.**

  ```
  /usr/bin/time -f '%e s %M KB' timeout 900 lake test -- --suite LintAllowlist   # at $B first, then at the head
  timeout 900 lake test -- --suite LintRatchet
  timeout 900 lake test -- --suite BuiltCheck
  timeout 900 lake test
  ```

  All pass at the head. In BuiltCheck, `ProbeHonestModule` gives no rule, `ProbePostponedModule`
  gives `built:extension` alone, and the pair check passes;
  the PR body gives the pair's `built:compiled_name` subjects (9 at design time, the 4
  `Mitos.lines._redArg._closed_*` among them). The PR body gives LintAllowlist's wall time and peak
  memory at main and at the head (the shell's `time` if `/usr/bin/time` is missing; one run each,
  which it says). The `Lean.Linter.Deprecated` pair and its witness row must pass: if `envFor`
  reports the module not loaded, the builder stops and reports to the root, because that pair is
  item 7's pin. If the BigOperators Finset.Defs witness row fails, that pair goes (deferrals), and
  the PR body says so.
- **D4. The locks.**

  ```
  lake exe mitos-gate lock-models --workspace examples/acme
  lake exe mitos-gate lock-models --workspace examples/acme --check; echo "exit=$?"
  lake exe mitos-gate lock --check; echo "exit=$?"
  git diff --numstat $B -- examples/acme/models.lock statements.lock
  sha256sum examples/acme/models.lock
  ```

  Both checks exit 0. The numstat is `8 8 examples/acme/models.lock` and nothing for
  statements.lock. The 8 new lines carry the hashes the Sketch lists, and the file's hash is
  `ab52b146ca71198d6ac1f0a36b8057aac42723a07afafe98b15ae170dc366118`.
- **D5. acme builds as modules, with no warning.**

  ```
  (cd examples/acme && timeout 900 lake build 2>&1 | tee /tmp/<p>-acme.log); echo "exit=$?"
  grep -cE 'missing .module. header|designed for use with the module system' /tmp/<p>-acme.log
  ```

  Exit 0, and the grep prints 0 (at $B it prints one line per acme file that imports a
  core module; the PR body gives that number). If a file fails because a name or tactic it uses
  came through a private import, the builder adds a plain `import` of the module that declares
  it (a header line), never `import all` or `meta import`, and the PR body lists each.
- **D6. The new cases and a sample of the converted ones.** One at a time:

  ```
  for c in plugin_not_a_module model_not_a_module plugin_import_all plugin_meta_import \
    plugin_meta_def plugin_no_expose plugin_private_axiom plugin_private_sorry \
    plugin_private_obligation module_adequacy_hidden_sorry \
    model_notation plugin_dotdot_surface missing_obligation golden_adequacy_own_model \
    implemented_by sorry shadow_model model_tamper lock_duplicate_path weakened_adequacy \
    plugin_unsafe_rec_imported plugin_partial plugin_unsafe_def local_notation; do
    timeout 900 lake exe mitos-gate cheats "$c"; done
  ```

  Each row ends as its `expect` says, with no `<-- FAIL`, its `built=` line included where it has
  one. If a new case ends otherwise, the builder fixes its overlay or its `why=` and says why in the
  PR body; changing its `full=` or `comparator_only=` from the Sketch goes to the root first. A
  local run may use Lake's cache, so the cases' merge evidence is CI's `prove` job, run with
  `LAKE_NO_CACHE=1` (docs/process.md:156–158), which D6b reads.
- **D6b. Every converted case keeps its reason.** When CI's `prove` job has run at the head, the
  builder downloads the `cheat-logs` artifact of that run and of the latest `ci` run on main, and
  compares, for each of the 84 cases of `$B`, the `VERDICT` line, the first `error:` or `PANIC` line
  and the rule ids of the `  built:` lines of each run, positions stripped. Each difference goes in
  the PR body with its reason; one more `built:extension` line of the same rule, Lean's `meta` marks
  in a module (fact 5), is expected on `local_notation` and `model_notation`. One that turns an
  attack's rejection into a build error, or moves it to another gate, is blocking, and the fix is a
  rewrite of the overlay, never of the `expect` (must_not_touch).
- **D7. The added rules flip.** Each flip on a scratch branch, reverted after its run, with the
  gate rebuilt each time:
  - **F1**: in `Lint.sourceEdges` and `Lint.envEdges`, `i.isExported` → `true` (every edge
    public). `lake test -- --suite LintAllowlist` fails on the Deprecated pair: tokens 455
    derived against 451 fresh, and the witness row. Design-time: `flip-f1-closure-G1.log`, and
    the Differential drivers fail 11 of 11.
  - **F1'**: in `Loaded.publicTargets`, drop the filter (follow every edge). `lake build`
    fails: the proof of `search_spec`, the lemma under `loaded_iff`, breaks, and 6 of Loaded's
    14 #guards fail (`flip-f1s-loaded-compile.log`; in round 1, mutant M1 of What the proofs
    reuse).
  - **F2**: in `Lint.importViolations`, the modifier test → `false`. `lake build` fails in
    `importViolations_eq_nil_iff` (`flip-f2-modifier-compile.log`). With the two theorems also
    deleted, LintAllowlist fails on the "import all" rows of both kinds and on both
    `[importModifier …]` rule rows, and `lake exe mitos-gate cheats plugin_import_all` ends
    `<-- FAIL` with the full run ACCEPTED. (The `meta` rows stay rejected by `banned:meta`.)
    Design-time, with the theorems deleted, the header rules alone pass `meta import`,
    `public meta import`, `import all` and `meta import all`
    (`flip-f2-modifier-nothm-HeaderCases.log`); the suite and cheat results are predictions the
    builder checks.
  - **F3**: in `Lint.importRules`, the module test → `false`. `lake build` fails in
    `importRules_judged_iff` (`flip-f3-module-compile.log`). With the theorems also deleted,
    LintAllowlist fails on "no module" and "empty header" of both kinds and on `[importModule]`,
    and `cheats plugin_not_a_module` ends `<-- FAIL` with the full run ACCEPTED. Design-time,
    with the theorems deleted, the header rules alone pass "no header" and "empty file"
    (`flip-f3-module-nothm-HeaderCases.log`); the suite and cheat results are predictions.
  - **F4**: in `Built.allowedExtensions`, drop the new entry. `lake test -- --suite BuiltCheck`
    fails on `ProbeHonestModule` (`built:extension`), and `cheats plugin_meta_import` ends
    `<-- FAIL`: its comparator-only run is rejected at gate 2. Design-time: 109f067d's list on
    the honest modules (`g2-scan-head-honest.log`, `g2-reader-probehonest.log`).
  - **F5**: in `BuiltScan.observe`, drop the `.ir` names. BuiltCheck's pair check fails: the
    module gives 5 of the plain file's 9 `built:compiled_name` subjects. Design-time:
    `g2-reader-twin.log`, the `[main]` rows.
  The PR body gives each flip's failing lines.
- **D8. Gates 0 to 6 on the acme plugins.**

  ```
  .github/scripts/accept-plugins.sh --lint-only; echo "exit=$?"
  .github/scripts/accept-plugins.sh --record; echo "exit=$?"
  .github/scripts/accept-plugins.sh --no-record; echo "exit=$?"
  git diff --numstat $B -- examples/acme/accepted
  ```

  All exit 0, each plugin `VERDICT: ACCEPTED` with `--paranoid`, its gate 2 line with no
  `built:` line under it. The numstat is `2 2` for each
  record; only `plugin_sha256` and `models_lock_sha256` change, to the values the Sketch lists.
- **D9. eval/diff and eval/score import the converted plugins and models.** At `$B` and at the
  head:

  ```
  timeout 900 lake --dir eval/diff build && eval/diff/check-pins.sh && eval/diff/selftest.sh \
    && lake --dir eval/diff exe mitos-diff eval/diff; echo "exit=$?"
  timeout 900 lake --dir eval/score build
  for d in eval/fixtures/*/; do lake --dir eval/score exe mitos-score "$d"; done > /tmp/<p>-score-<rev>.txt
  ```

  The same exit codes and an empty `diff` of the two score outputs. Their Lake warnings now also
  name acme modules, which #965 and #966 own.
- **D10. The docs.** `grep -nE 'model:section|a .module. or .prelude. header|libraryClosure|importClosure' docs/process.md`
  prints nothing, and each new text of Doc lines is in place.
- **D11. No compiled-code escape in the gate's diff.**
  `git diff $B -- gate/MitosGate | grep -nE '^\+.*(implemented_by|extern|@\[(builtin_)?init|csimp|partial def|unsafe)'`
  prints nothing.
- **D12. The PR.** `pre-pr-check` passes; the body states both threat-model lists, the five owner
  decisions and D1 to D11's results before the first review; CI is green; minor findings go to
  one follow-up issue, which also takes the deferrals above; every post ends with the footer.
  The PR stops at green, assigned to the owner (owner decision 4).

### Doc lines this row makes wrong, and their new text

**`docs/process.md` lines 118–121**, from "Gate 1 parses a judged file" to "all its other
rules.". New text:

> A judged file is a `module` (#964). Gate 1 parses it with the syntax of the toolchain and of
> every library module Lean loads for it: its imports, and what they import with `public import`,
> through the core and model files as through the libraries (`MitosGate.Loaded`). It follows the
> scoped syntax that `open`, `namespace`, `section` and `end` turn on, and runs all its other
> rules.

**`docs/process.md` lines 199–204**, from "`core/lakefile.toml` and" to "from
`run/lakefile.toml`.", if this row merges before #967's build. New text, with #976's sentences on
`run/`'s public `main` (lines 204–207) and the milestone sentence after them kept as they are:

> `core/lakefile.toml`, `run/lakefile.toml` and `examples/acme/lakefile.toml` set
> `requiresModuleSystem = true`. All files of `run/` and of `examples/acme/` are modules, so
> their builds log no warning, and gate 1 requires a judged plugin or model to be one (The
> acceptance gate). Lake warns at each non-module file that imports a core or acme module: in
> `eval/diff`, `eval/score`, `eval/mutants` and the workspaces of the mutants' judged runs. No
> package sets `allowNonModules` to hide the warning, and the schema of
> `.github/scripts/run-boundary.sh` bars it, and any value of `requiresModuleSystem` but `true`,
> from `run/lakefile.toml`.

If #967's build merged first, its paragraph stays, with three changes: `examples/acme/lakefile.toml`
joins its list of lakefiles, "and the files of `examples/acme/`" joins its list of modules, and its
warning list "in `eval/diff`, `eval/score` and `examples/acme`" becomes "in `eval/diff` and
`eval/score`, which import core and acme modules".

**`docs/process.md` line 246**, the gate 1 row. Three phrases change:
- "a `module` or `prelude` header;" → "a file that is not a `module`, a `prelude` header, or a
  `meta import` or `import all` (a plain or `public` import is allowed);"
- "Lint parses each file with the syntax of the toolchain and of the library modules it imports,"
  → "Lint parses each file with the syntax of the toolchain and of the library modules Lean loads
  for it as a module, its imports and their `public import`s (`MitosGate.Loaded`),"
- "`section` or `noncomputable section`," (of a model) → "`section` with any header the other
  rules pass (`meta` is a banned word)," (with owner decision 2's fallback: "`section` with no
  `meta`,").

**`docs/process.md` line 247**, the gate 2 row, which would not say where the reader finds a
module's compiled code. One phrase changes: "imports the built module and prints its facts;" →
"imports the built module and prints its facts, with a module's compiled names read from its
`.olean` and from its `.ir` file (#964);".

**After `docs/process.md` line 261**, only if owner decision 2 is taken: "The owner, on #964
(<date of the decision>), lifted `model:section`: a model is a module, and its
`@[expose] public section` is what makes its definitions part of the statements. A `meta`
section stays banned by word."

**Before `docs/process.md` line 269** ("For `--model Models.X.model`, gate 6 judges"), a new
paragraph:

> Each plugin and model file is a `module` (#964). A model writes `@[expose] public section`
> after its imports, so its definitions are public and their bodies reach the plugin's proofs; a
> plugin writes `public section`, so its obligations are public names. Each import is a
> `public import`. A declaration outside a public section, or marked `private`, gets a mangled
> name: an obligation stated that way is missing, and gate 3 rejects the plugin
> (`plugin_private_obligation`). `private` hides nothing from gates 3 to 6, which read each
> module at the private level (`plugin_private_axiom`, `plugin_private_sorry`,
> `module_adequacy_hidden_sorry`).

**`docs/process.md` lines 380–382**, the first two sentences of the toolchain-bump paragraph.
New text:

> A toolchain bump also rechecks two facts about gate 1. Lint follows scoped syntax by
> rebuilding each file's parser state from the modules Lean loads for a module with its imports
> (`MitosGate.Loaded`, read from `Lean.importModulesCore`: an import below the root is followed
> only when it is `public`; reread that function against `Loaded`), and `Suite.LintAllowlist` of
> `lake test` rechecks that state against a fresh `.exported` import's, on pairs whose closure
> crosses a private import.

**`docs/process.md` lines 389–396**, the gate 2 sentences of the same paragraph. Two phrases
change:
- "`Lean.IR.declMapExt` and the module entries (`BuiltScan.observe`)," → "`Lean.IR.declMapExt`,
  the module entries and a module's `.ir` entries (`BuiltScan.observe`: a module's `.olean` holds
  the compiled code only of what it exports or marks `meta`, and its `.ir` holds the rest), that
  `Lean.privateConstKindsExt` still records only a declaration's kind,"
- "where the honest probe must still give 0 violations," → "where the honest probes, plain and
  module, must still give 0 violations and a module must still give its plain twin's compiled
  names,".

**`ops/runs/<YYYY-MM-DD>/964-builder-<n>.json`.** One record file per round of the PR, `<n>` its
attempt number, in `ops/runs/README.md`'s format, in the folder of the day it is written. D1 to
D11's results go in the PR body, and the record's `note` holds a one-line summary of them.

### What the proofs reuse

The owner asked on #998 whether proved libraries could make the proofs easier, and round 1 of
this PR applies the same pass here. Each theorem and helper the design adds was checked against
Lean's core library (`Init`) and `Std`, against Batteries and Mathlib at the revisions that
`lake-manifest.json` pins (the import policy allows both in `gate/`), and against the gate's and
the suites' own helpers. What the design needs is in `Init` and `Std`, which `Loaded.lean`
(`Std.Data.HashSet`) and `Lint.lean` (`Lean`) already load, so no file gains an import and the
seam checks (`ImportsCli.checkSeam`, `checkTestSeam`, which look for the vendored parser's name)
see no change. The rule is #998's: a function that is only a library function is not defined, and
its callers use the library function; a function with a rule of its own keeps its theorem, written
so that the proof is library lemmas or one `simp` over them. Each theorem is still stated apart
from its function, so a one-line change to the function fails the build at the theorem (the
mutants below).

| Theorem or helper | Proof before | Proof now | Why |
|---|---|---|---|
| `search_spec` (private) | induction on the fuel, then a case split on the stack, the empty stack written out twice (72 lines with the statement) | `fun_induction search …`, Lean's functional induction over `search`'s three equations, with `HashSet.mem_insertMany_list`, `List.contains_iff_mem`, `List.mem_append` and `List.mem_cons` (36 lines) | a rule of its own: the search's invariant |
| `mem_publicTargets` (private) | 5 lines, `rintro` both ways | removed | it restated `List.mem_map` and `List.mem_filter` for `filter`, then `map`; `search_spec` takes them in one `simp` |
| `loaded_iff` | each root's membership through `HashSet.mem_ofList` and `List.contains_iff_mem` by hand | the same two directions, the roots in one `simp [HashSet.mem_ofList]` | a rule of its own: `loaded` is Lean's loaded set |
| `Sources.edgesOf` | `(s.edges[m]?).getD []` | removed: `Sources.libraries` and `Sources.libraries_ok` use `s.edges.getD · []` | it was `Std.HashMap.getD` |
| `Sources.libraries_ok` | `simp only`, then `rintro` both ways (8 lines for the first half) | one `simp` with `List.mem_mergeSort`, `List.mem_eraseDups` and `loaded_iff`; `List.find?_eq_none` for the second half | a rule of its own: `Init`, the library filter, the refusal of an unparsed source |
| `positions_iff` | 23 lines of proof: a case split on `names[i]?`, the bound by `Nat.lt_or_ge` | one `simp only` with `Array.mem_filter`, `Array.mem_range`, `Option.any_eq_true`, `HashSet.contains_ofList`, `List.contains_iff_mem` and `loaded_iff`, the bound by `Array.getElem?_eq_some_iff` (5 lines) | a rule of its own: the loaded modules' positions |
| `importViolations_eq_nil_iff` | a case split on the import's syntax node, `simp` in each arm | unchanged | a rule of its own; a proof by `split` left goals open in the scratch |
| `importRules_judged_iff` | `unfold`, `simp`, then `forall_congr'` and `and_assoc` by hand | `simp [importRules, importViolations_eq_nil_iff, and_assoc]` | `importRules` is `++` and `flatMap`, which `List.append_eq_nil_iff`, `List.flatMap_eq_nil_iff` and `ite_eq_right_iff` take apart |
| `importRules_infrastructure_iff` | `unfold`, `simp` | `simp [importRules, importViolations_eq_nil_iff]` | the same |
| `Rule.banned_or_fixed`, `Rule.id_injective` | 109f067d's | unchanged | over one constructor fewer |
| `Suite.BuiltCheck.ruleIds` | new | removed: `readProbe` returns the facts and the probes use the suite's `ids` (109f067d, line 40) | `ids` was already that `map` and `eraseDups` |
| `Suite.BuiltCheck.missingCompiled` | new, `filter (!(…).contains ·)` | removed: the pair check uses core's `List.removeAll` over `compiledNames` | `removeAll` is that `filter` |

Considered and not used:

- Mathlib's `Relation.ReflTransGen` for `Loaded`: `Loaded edges roots m` is
  `∃ r ∈ roots, ReflTransGen step r m`. It would bring `Mathlib.Logic.Relation` into
  `Loaded.lean` and through it into gate 1's `Lint.lean`, which load no Mathlib today, and no proof
  would use one of its lemmas: `loaded_iff` needs only an induction on the derivation, which the
  inductive gives as directly. The two constructors are also the two arms of
  `importModulesCore`'s loop, which out-of-scope item 2 reads against Lean.
- Core's `Relation.TransGen` (`Init/Core.lean`) is not reflexive, so `Loaded` would be
  `m ∈ roots ∨ ∃ r ∈ roots, TransGen step r m`, longer than the inductive, again with no lemma
  used.
- A library graph search: core, `Std`, Batteries and Mathlib have no executable search with a
  proof. `Lean.SCC` has no theorem, `Lean.importModulesCore` loads the modules (gate 1 loads the
  union once, for memory, `Context.envFor`), and the repo's `Surface.walk` and 109f067d's
  `libraryClosure` and `importClosure` have no theorem. So `search` and `search_spec` stay, and
  the fuel stays (out-of-scope item 3).
- Batteries' `List.findIdxs` with `mem_findIdxs_iff_exists_getElem_pos` for `positions`: core's
  lemmas close `positions_iff` already, and `Loaded.lean` would import Batteries for it;
  `(Array.range n).filter` is 109f067d's own `importClosure` code.
- `Bool` in place of `HeaderPolicy`, as #998 dropped `Verdict`: no proof gets shorter (`simp`
  decides `.judged = .judged` as it does `true = true`), and each call names the rules it applies;
  109f067d's `strict := true` default is what made `ImportsCli` pass a flag.
- The gate's `Lock.unreached` (the same `filter`) and `DecideList.sameNames_iff` for the pair
  check: the suite would import `MitosGate.Lock` for one `filter`, and `sameNames` answers yes or
  no where the check prints the names the module lacks.

Scratch (`/tmp/reuse964-q7x2/`, `lean` 4.36.0 under `timeout 600`, one run each, one at a time):
the new `Loaded.lean` and the patched `Lint.lean` compile against 529fc0f8's `Imports.lean`
(`logs/final-*.log`); the patch above passes `git apply --check` on 529fc0f8's `Lint.lean` and on
92df791a's (main at round 1, whose #988 changes no file of this row's gate 1), and gives the
compiled file (`logs/apply-check.log`); `#print axioms` gives `propext`, `Quot.sound` and at most
`Classical.choice` for the 6 new and 2 re-proved theorems, and the driver's #guard written to fail
fails (`logs/axioms.log`). `Loaded.lean` has 4 theorems (from 5), 14 #guards (unchanged) and 265
lines (from 342); `Lint.lean` is 1080 lines (from 1084). 13 one-line mutants each fail the build
at the theorem named (`logs/mutants-*.log`, `mut/`):

| Mutant | Red at |
|---|---|
| M1 `publicTargets` without its filter (F1') | `search_spec`, and 6 #guards |
| M2 `search` drops the new targets from the stack | `search_spec`, and 3 #guards |
| M3 `search` returns `{}` on an empty stack | `search_spec`, and 12 #guards |
| M4 `Sources.libraries` without `Init` | `Sources.libraries_ok`, and 3 #guards |
| M5 `Sources.libraries` finds no unparsed source | `Sources.libraries_ok`, and 1 #guard |
| M6 `Sources.libraries` with no edges (`fun _ => []`) | `Sources.libraries_ok`, and 3 #guards |
| M7 `positions` over `names.size - 1` | `positions_iff`, and 1 #guard |
| M8 `positions` keeps the positions not loaded | `positions_iff`, and 1 #guard |
| M9 `loaded` starts with no root in `seen` | `loaded_iff`, and 9 #guards |
| L1 `importRules` without the `prelude` test | `importRules_judged_iff` |
| L2 `importRules`' module test for every policy | `importRules_infrastructure_iff` |
| L3 `importViolations` tests `meta` only, not `all` | `importViolations_eq_nil_iff` |
| L4 `importRules` skips the first import | `importRules_judged_iff`, `importRules_infrastructure_iff` |

For `Suite.BuiltCheck`, `compiledNames` and the pair's condition (`removeAll`) pass six #guards
against the design's `Built.lean` (`logs/bc-helpers.log`), the reader half of `run` above
type-checks with stand-ins for `CheckM`, `expect`, `expectEq` and `BuiltScan.readOne`
(`logs/run-fragment.log`), and three one-line mutants (`compiledNames` on `built:extension`, the
`removeAll` arguments swapped, the non-empty test dropped) each fail a #guard
(`logs/mutants-bc.log`).

### Sketch

**gate/MitosGate/Loaded.lean**, whole, as compiled at design time and again in round 1
(What the proofs reuse):

```lean
module

public import Std.Data.HashSet

@[expose] public section

/-!
Which modules Lean loads for a `module` file: the modules it imports, and every module a loaded
module imports with `public import`, and so on. A module that a loaded module imports without
`public` is not loaded, so its syntax, tokens and namespaces are not in the file's parser state.
The file may not use `import all`, so no private edge is followed (`Lint.importRules`).

This is `Lean.importModulesCore` with `globalLevel := .exported`: its `go` loop follows an import
`i` of a module `B` when `needsData && (i.isExported || importAll)`, with `importAll` false below
the root. A non-`module` root loads at `.private`, where `importAll` holds everywhere and every
edge is followed. Judged files are modules, so gate 1 reads only this closure.

`loaded` is the closure, `loaded_iff` says it is exactly Lean's. Gate 1 reads it two ways: over the
imports of the core and model sources, for the library modules a file loads (`Sources.libraries`),
and over the environment of every library module, for the entries of the loaded ones (`positions`).
-/

namespace MitosGate.Loaded

open Lean Std

/-- One `import` of a module: what it names, and whether it is `public`. -/
structure Edge where
  target : Name
  isPublic : Bool
  deriving DecidableEq, Repr

/-- The modules Lean loads for a `module` file whose imports are `roots`, given each module's
imports (`edges`): Lean's lattice with `importAll` false below the root. -/
inductive Loaded (edges : Name → List Edge) (roots : List Name) : Name → Prop
  | root {m : Name} : m ∈ roots → Loaded edges roots m
  | pub {m : Name} {e : Edge} :
      Loaded edges roots m → e ∈ edges m → e.isPublic = true → Loaded edges roots e.target

private def publicTargets (es : List Edge) : List Name :=
  (es.filter (·.isPublic)).map (·.target)

/-- `m` imports each module of `seen` with a public import. -/
private def Closed (edges : Name → List Edge) (seen : HashSet Name) (m : Name) : Prop :=
  ∀ e ∈ edges m, e.isPublic = true → e.target ∈ seen

/-- Depth-first search from the modules on `stack`: pop one, add the targets of its public imports
that `seen` lacks, and push them. A module enters `seen` once, when it is pushed, so the search
pops each module at most once. `none` is a run out of `fuel`, which gate 1 reports as a file it
cannot read: a graph the fuel does not cover refuses the file. -/
private def search (edges : Name → List Edge) :
    Nat → List Name → HashSet Name → Option (HashSet Name)
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | fuel + 1, m :: stack, seen =>
    let new := (publicTargets (edges m)).filter (!seen.contains ·)
    search edges fuel (new ++ stack) (seen.insertMany new)

/-- The modules Lean loads for a module with these imports, in no order. -/
@[no_expose]
def loaded (edges : Name → List Edge) (fuel : Nat) (roots : List Name) : Option (List Name) :=
  (search edges fuel roots (HashSet.ofList roots)).map HashSet.toList

/-- What `search` keeps true, and what it ends with, by `search`'s own induction principle
(`fun_induction`): one case for each equation of `search`. -/
private theorem search_spec {edges : Name → List Edge} {roots : List Name} {fuel : Nat}
    {stack : List Name} {seen S : HashSet Name}
    (h1 : ∀ x ∈ seen, Loaded edges roots x) (h2 : ∀ x ∈ seen, x ∈ stack ∨ Closed edges seen x)
    (h3 : ∀ x ∈ stack, x ∈ seen) (h4 : ∀ r ∈ roots, r ∈ seen)
    (h : search edges fuel stack seen = some S) :
    (∀ x ∈ S, Loaded edges roots x) ∧ (∀ r ∈ roots, r ∈ S) ∧ ∀ x ∈ S, Closed edges S x := by
  fun_induction search edges fuel stack seen with
  | case1 seen =>
    cases h
    exact ⟨h1, h4, fun x hx => (h2 x hx).resolve_left List.not_mem_nil⟩
  | case2 => cases h
  | case3 fuel m stack seen new ih =>
    have hm := h3 m List.mem_cons_self
    have hnew : ∀ t, t ∈ new ↔ (∃ e ∈ edges m, e.isPublic = true ∧ e.target = t) ∧ t ∉ seen := by
      simp [new, publicTargets, and_assoc]
    refine ih (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun r hr => ?_) h
    · rcases HashSet.mem_insertMany_list.mp hx with hx | hx
      · exact h1 x hx
      · obtain ⟨⟨e, he, hp, rfl⟩, -⟩ := (hnew x).mp (List.contains_iff_mem.mp hx)
        exact .pub (h1 m hm) he hp
    · simp only [Closed, HashSet.mem_insertMany_list, List.contains_iff_mem, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · rcases h2 x hx with hs | hc
        · rcases List.mem_cons.mp hs with rfl | hs
          · exact .inr fun e he hp => by
              by_cases hin : e.target ∈ seen
              · exact .inl hin
              · exact .inr ((hnew _).mpr ⟨⟨e, he, hp, rfl⟩, hin⟩)
          · exact .inl (.inr hs)
        · exact .inr fun e he hp => .inl (hc e he hp)
      · exact .inl (.inl hx)
    · simp only [HashSet.mem_insertMany_list, List.contains_iff_mem]
      rcases List.mem_append.mp hx with hx | hx
      · exact .inr hx
      · exact .inl (h3 x (List.mem_cons_of_mem _ hx))
    · exact HashSet.mem_insertMany_list.mpr (.inl (h4 r hr))

/-- **`loaded` is exactly Lean's loaded set.** When it returns a list, that list holds a module if
and only if `Loaded` derives it. -/
theorem loaded_iff {edges : Name → List Edge} {fuel : Nat} {roots S : List Name}
    (h : loaded edges fuel roots = some S) : ∀ m, m ∈ S ↔ Loaded edges roots m := by
  obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp h
  have hroots : ∀ r, r ∈ HashSet.ofList roots ↔ r ∈ roots := by simp [HashSet.mem_ofList]
  obtain ⟨hl, hr, hc⟩ := search_spec (fun x hx => .root ((hroots x).mp hx))
    (fun x hx => .inl ((hroots x).mp hx)) (fun x hx => (hroots x).mpr hx)
    (fun x hx => (hroots x).mpr hx) hT
  intro m
  rw [HashSet.mem_toList]
  refine ⟨hl m, fun hm => ?_⟩
  induction hm with
  | root hr' => exact hr _ hr'
  | pub _ he hp ih => exact hc _ ih _ he hp

/-- The imports of the core and model sources gate 1 reads, by module, and the sources whose header
does not parse. -/
structure Sources where
  edges : HashMap Name (List Edge)
  unparsed : List Name

/-- How many imports the sources hold. `search` pushes a module only when an import names it, or it
is one of the roots, so it pops at most this many modules plus the roots: the fuel that
`Sources.libraries` and `positions` give `loaded` always lasts. -/
def Sources.edgeCount (s : Sources) : Nat :=
  s.edges.fold (fun n _ es => n + es.length) 0

/-- The library modules a file with these imports loads, with `Init`: the library modules (`isLib`)
among those Lean loads for a `module` with these imports, followed through the sources. An import
that is neither a library module nor a source adds nothing: no row of
`lake exe mitos-gate imports --policy` for a judged module lists such a root, so gate 1's import rule
rejects the file before it is built. -/
def Sources.libraries (s : Sources) (isLib : Name → Bool) (imports : List Name) :
    Except String (Array Name) :=
  match loaded (s.edges.getD · []) (s.edgeCount + imports.length + 1) imports with
  | none => .error "the imports of the file nest deeper than gate 1 follows"
  | some ms =>
    match ms.find? s.unparsed.contains with
    | some m => .error s!"the header of {m}, which it imports, does not parse"
    | none =>
      .ok (((`Init :: ms.filter isLib).eraseDups.mergeSort
        fun a b => decide (a.toString ≤ b.toString)).toArray)

/-- **What `Sources.libraries` returns.** When it returns libraries, they are `Init` and the library
modules Lean loads for the file, and no module Lean loads for it has a header that did not parse.
When Lean's chain of imports is deeper than the fuel, or a loaded source has no readable header, it
returns an error and gate 1 refuses the file. -/
theorem Sources.libraries_ok {s : Sources} {isLib : Name → Bool} {imports : List Name}
    {libs : Array Name} (h : s.libraries isLib imports = .ok libs) :
    (∀ m, m ∈ libs.toList ↔ m = `Init ∨ (isLib m = true ∧ Loaded (s.edges.getD · []) imports m)) ∧
    ∀ m, Loaded (s.edges.getD · []) imports m → m ∉ s.unparsed := by
  unfold Sources.libraries at h
  split at h
  · cases h
  · rename_i ms hl
    split at h
    · cases h
    · rename_i hnone
      cases h
      have hiff := loaded_iff hl
      refine ⟨fun m => ?_, fun m hm hu => ?_⟩
      · simp [List.mem_mergeSort, List.mem_eraseDups, hiff, and_comm]
      · exact List.find?_eq_none.mp hnone m ((hiff m).mpr hm) (List.contains_iff_mem.mpr hu)

/-- The positions in `names` of the modules Lean loads for a `module` that imports `mods`: them and
what they import with `public import`, in the order of `names`. `none` is an import chain longer
than the module list. -/
def positions (names : Array Name) (edges : Name → List Edge) (mods : Array Name) :
    Option (Array Nat) :=
  (loaded edges (names.foldl (fun n m => n + (edges m).length) 0 + mods.size + 1) mods.toList).map fun ms =>
    let want : HashSet Name := .ofList ms
    (Array.range names.size).filter fun i => names[i]?.any want.contains

/-- **What `positions` returns.** Position `i` is returned exactly when `names` has a module there
that Lean loads. -/
theorem positions_iff {names : Array Name} {edges : Name → List Edge} {mods : Array Name}
    {idxs : Array Nat} (h : positions names edges mods = some idxs) :
    ∀ i, i ∈ idxs ↔ ∃ m, names[i]? = some m ∧ Loaded edges mods.toList m := by
  obtain ⟨ms, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  intro i
  simp only [Array.mem_filter, Array.mem_range, Option.any_eq_true, HashSet.contains_ofList,
    List.contains_iff_mem, loaded_iff hl]
  exact ⟨fun ⟨_, hw⟩ => hw, fun ⟨m, hn, hL⟩ => ⟨(Array.getElem?_eq_some_iff.mp hn).1, m, hn, hL⟩⟩

/-! The fixtures: a chain `D → C → B → A` where `D` imports `C` and `B` imports `A` with
`public import`, and `C` imports `B` without. -/

private def pub (n : Name) : Edge := ⟨n, true⟩
private def priv (n : Name) : Edge := ⟨n, false⟩

private def chainEdges : Name → List Edge
  | `A => []
  | `B => [pub `A]
  | `C => [priv `B]
  | `D => [pub `C]
  | _ => []

private def sorted (xs : Option (List Name)) : Option (List String) :=
  xs.map fun l => (l.map toString).toArray.qsort (· < ·) |>.toList

-- Importing `D`: its public import `C` is loaded, and `C`'s private import `B`, so `A`, is not.
#guard sorted (loaded chainEdges 10 [`D]) == some ["C", "D"]

-- Importing `C` loads it and not the module it imports privately.
#guard sorted (loaded chainEdges 10 [`C]) == some ["C"]

-- Importing `B` loads `A` through the public import.
#guard sorted (loaded chainEdges 10 [`B]) == some ["A", "B"]

-- Importing `B` and `A`, and `B` twice, loads each once.
#guard sorted (loaded chainEdges 10 [`B, `A, `B]) == some ["A", "B"]

-- Nothing is imported.
#guard sorted (loaded chainEdges 10 []) == some []

-- A module the graph does not list has no imports.
#guard sorted (loaded chainEdges 10 [`Nowhere]) == some ["Nowhere"]

-- A module imported by both a private and a public edge is loaded.
private def diamond : Name → List Edge
  | `Z => [pub `X, priv `Y]
  | `Y => [priv `X]
  | _ => []

#guard sorted (loaded diamond 10 [`Z]) == some ["X", "Z"]

-- A chain of 30 public imports finishes within a fuel of its length.
private def longChain (n : Name) : List Edge :=
  match n with
  | .num p (i + 1) => [pub (.num p i)]
  | _ => []

#guard (loaded longChain 31 [Name.mkNum `M 29]).map List.length == some 30

-- A source that imports 40 libraries is read to the end: the fuel counts imports, not sources.
private def wide : Sources :=
  ⟨HashMap.ofList [(`Plugin.W, (List.range 40).map fun i => pub (Name.mkNum `Lib i))], []⟩

#guard (wide.libraries (·.getRoot == `Lib) [`Plugin.W]).toOption.map (·.size) == some 41

-- A source whose header does not parse refuses every file that loads it.
#guard (({ wide with unparsed := [`Plugin.W] } : Sources).libraries (·.getRoot == `Lib)
  [`Plugin.W]).toOption.isNone

-- Only the public imports of a source are followed, and `Init` is always loaded.
private def twoSources : Sources :=
  ⟨HashMap.ofList [(`Models.A, [pub `Mitos.Core]),
    (`Mitos.Core, [priv `Mathlib.X, pub `Mathlib.Y])], []⟩

#guard (twoSources.libraries (·.getRoot == `Mathlib) [`Models.A]).toOption.map
  (·.toList.map toString) == some ["Init", "Mathlib.Y"]

#guard (twoSources.libraries (·.getRoot == `Mathlib) [`Mitos.Core]).toOption.map
  (·.toList.map toString) == some ["Init", "Mathlib.Y"]

-- The positions of the loaded modules among a module list: `D` loads `C`, not `B` or `A`.
#guard (positions #[`A, `B, `C, `D] chainEdges #[`D]) == some #[2, 3]

-- With too little fuel `search` returns `none`, and gate 1 refuses the file.
#guard (loaded longChain 3 [Name.mkNum `M 29]).isNone

end MitosGate.Loaded
```

**gate/MitosGate/Lint.lean**, the patch against 109f067d (`git apply --check` passes there, at
61833091 and at 78c2d5aa, whose Lint.lean is the same):

```diff
--- a/gate/MitosGate/Lint.lean
+++ b/gate/MitosGate/Lint.lean
@@ -2,6 +2,7 @@

 public import Lean
 public import MitosGate.Imports
+public import MitosGate.Loaded
 import all Init.Prelude

 @[expose] public section
@@ -19,7 +20,7 @@
   | parse | parseStop | parseHeader | parseLibrary | parseScope | parseOpen
   | importModule | importPrelude | importModifier | importComponent | importRoot | importSyntax
   | hash | setOption | includeStr | banned (token : String) | bannedKind (kind : String) | attr
-  | command | modelSection | modelModifier | modelComputedFields
+  | command | modelModifier | modelComputedFields
   deriving BEq, Repr

 def Rule.id : Rule → String
@@ -42,7 +43,6 @@
   | .bannedKind k => "kind:" ++ k
   | .attr => "attribute"
   | .command => "command"
-  | .modelSection => "model:section"
   | .modelModifier => "model:modifier"
   | .modelComputedFields => "model:computed-fields"

@@ -50,7 +50,7 @@
   [ .parse, .parseStop, .parseHeader, .parseLibrary, .parseScope, .parseOpen, .importModule,
     .importPrelude, .importModifier,
     .importComponent, .importRoot, .importSyntax, .hash, .setOption, .includeStr, .attr,
-    .command, .modelSection, .modelModifier, .modelComputedFields ]
+    .command, .modelModifier, .modelComputedFields ]

 theorem Rule.banned_or_fixed (r : Rule) :
     (∃ t, r = .banned t) ∨ (∃ k, r = .bannedKind k) ∨ r ∈ Rule.fixed := by
@@ -121,40 +121,103 @@
 def moduleAllowed (allowed : List String) (mod : List String) : Bool :=
   allowed.any fun p => (p.splitOn ".").isPrefixOf mod

+/-- Which header a file may have. A `judged` file is a plugin or a model: gates 2 to 6 build it as a
+`module`, and gate 1 parses it with the syntax Lean loads for a module (`Loaded`). An
+`infrastructure` file is core, gate or test code, whose build Lake decides and whose header gate 1
+reads only for the import policy. -/
+inductive HeaderPolicy
+  | judged
+  | infrastructure
+  deriving DecidableEq
+
+def importViolations (fm : FileMap) (policy : HeaderPolicy) (allowedImports : List String)
+    (imp : Syntax) : List Violation :=
+  let at_ (stx : Syntax) (rule : Rule) (msg : String) : Violation :=
+    let pos := fm.toPosition (stx.getPos?.getD 0)
+    { line := pos.line, col := pos.column + 1, rule, msg }
+  (if policy == .judged && !(isEmptyNode imp[1] && isEmptyNode imp[3]) then
+    [at_ imp .importModifier "only a plain or a `public` import is allowed, not `meta` or `all`"]
+  else []) ++
+  match imp[4] with
+  | .ident _ _ n _ =>
+    match plainComponents n with
+    | none =>
+      [at_ imp[4] .importComponent
+        s!"import `{n}` is not allowed: each component of a module name must be a plain identifier"]
+    | some mod =>
+      if moduleAllowed allowedImports mod then []
+      else
+        [at_ imp[4] .importRoot
+          s!"import `{n}` is not allowed; imports must lie under {", ".intercalate allowedImports}"]
+  | stx => [at_ imp .importSyntax s!"import of `{stx}` is not allowed"]
+
+/-- The rules a header breaks. A judged file must start with `module` and may not say `prelude`,
+`meta import` or `import all`; a `public import` is allowed, as a module's public declarations need
+it (`Loaded`). -/
 def importRules (fm : FileMap) (header : Syntax) (allowedImports : List String)
-    (strict := true) : Array Violation := Id.run do
+    (policy : HeaderPolicy) : Array Violation :=
   let at_ (stx : Syntax) (rule : Rule) (msg : String) : Violation :=
     let pos := fm.toPosition (stx.getPos?.getD 0)
     { line := pos.line, col := pos.column + 1, rule, msg }
-  let mut vs : Array Violation := #[]
-  if strict && !isEmptyNode header[0] then
-    vs := vs.push <| at_ header[0] .importModule "a `module` header is not allowed"
-  if strict && !isEmptyNode header[1] then
-    vs := vs.push <| at_ header[1] .importPrelude "`prelude` is not allowed"
-  for imp in header[2].getArgs do
-    if strict && !(isEmptyNode imp[0] && isEmptyNode imp[1] && isEmptyNode imp[3]) then
-      vs := vs.push <| at_ imp .importModifier
-        "only a plain `import` is allowed, not `public`, `meta` or `all`"
-    match imp[4] with
-    | .ident _ _ n _ =>
-      match plainComponents n with
-      | none =>
-        vs := vs.push <| at_ imp[4] .importComponent
-          s!"import `{n}` is not allowed: each component of a module name must be a plain identifier"
-      | some mod =>
-        unless moduleAllowed allowedImports mod do
-          vs := vs.push <| at_ imp[4] .importRoot
-            s!"import `{n}` is not allowed; imports must lie under {", ".intercalate allowedImports}"
-    | stx => vs := vs.push <| at_ imp .importSyntax s!"import of `{stx}` is not allowed"
-  return vs
+  let header' : List Violation :=
+    (if policy == .judged && isEmptyNode header[0] then
+      [at_ header .importModule "a plugin or a model must start with `module`"]
+    else []) ++
+    (if policy == .judged && !isEmptyNode header[1] then
+      [at_ header[1] .importPrelude "`prelude` is not allowed"]
+    else [])
+  (header' ++ header[2].getArgs.toList.flatMap (importViolations fm policy allowedImports)).toArray
+
+/-- What one import must be: no `meta` or `all` when judged, and an identifier of plain components
+under an allowed root. -/
+theorem importViolations_eq_nil_iff (fm : FileMap) (policy : HeaderPolicy) (allowed : List String)
+    (imp : Syntax) :
+    importViolations fm policy allowed imp = [] ↔
+      (policy = .judged → isEmptyNode imp[1] = true ∧ isEmptyNode imp[3] = true) ∧
+      ∃ n info raw pre, imp[4] = .ident info raw n pre ∧
+        ∃ mod, plainComponents n = some mod ∧ moduleAllowed allowed mod = true := by
+  unfold importViolations
+  generalize imp[4] = x
+  cases x with
+  | ident info raw n pre =>
+    cases hp : plainComponents n with
+    | none => simp [hp]
+    | some mod =>
+      by_cases ha : moduleAllowed allowed mod = true
+      · simp [hp, ha, Bool.and_eq_true]
+      · simp [hp, ha]
+  | missing => simp
+  | node info k args => simp
+  | atom info v => simp
+
+/-- **What a header must be, as an `iff`.** A judged header breaks no rule exactly when it starts with
+`module`, has no `prelude`, and each import has no `meta` or `all` and names a module of plain
+components under an allowed root. -/
+theorem importRules_judged_iff (fm : FileMap) (header : Syntax) (allowed : List String) :
+    importRules fm header allowed .judged = #[] ↔
+      isEmptyNode header[0] = false ∧ isEmptyNode header[1] = true ∧
+      ∀ imp ∈ header[2].getArgs.toList, isEmptyNode imp[1] = true ∧ isEmptyNode imp[3] = true ∧
+        ∃ n info raw pre, imp[4] = .ident info raw n pre ∧
+          ∃ mod, plainComponents n = some mod ∧ moduleAllowed allowed mod = true := by
+  simp [importRules, importViolations_eq_nil_iff, and_assoc]
+
+/-- **What an infrastructure header must be, as an `iff`.** Core, gate and test files break no rule
+exactly when each import names a module of plain components under an allowed root: any header
+modifier and any prelude is theirs to use. -/
+theorem importRules_infrastructure_iff (fm : FileMap) (header : Syntax) (allowed : List String) :
+    importRules fm header allowed .infrastructure = #[] ↔
+      ∀ imp ∈ header[2].getArgs.toList, ∃ n info raw pre, imp[4] = .ident info raw n pre ∧
+        ∃ mod, plainComponents n = some mod ∧ moduleAllowed allowed mod = true := by
+  simp [importRules, importViolations_eq_nil_iff]

 /-! ## The syntax a file is parsed with

 Gate 1 parses a judged file with the syntax Lean parses it with: the parsers of the library
-modules the file imports, directly or through the core and model files it imports, and the scoped
-parsers its `namespace`, `section`, `end`, `open` and `… in` commands turn on. A token table that
-differs from Lean's could read a comment or a string where Lean reads code, so each step below
-copies what Lean's frontend does. -/
+modules Lean loads for a `module` with the file's imports (`Loaded`: the modules it imports, and
+each module that a loaded module imports with `public import`, through the core and model files as
+through the libraries), and the scoped parsers its `namespace`, `section`, `end`, `open` and
+`… in` commands turn on. A token table that differs from Lean's could read a comment or a string
+where Lean reads code, so each step below copies what Lean's frontend does. -/

 /-- Whether `mod` lies under a library root (`Imports.libraryRoots`). -/
 def isLibrary (mod : Name) : Bool :=
@@ -169,29 +232,16 @@
   if comps.any (·.isEmpty) then none
   return comps.foldl Name.mkStr .anonymous

-/-- The library modules a file with these imports loads, with `Init`. A core or model import is
-followed through its source in `sources`. An import that is neither a library module nor in
-`sources` adds nothing: no row of `lake exe mitos-gate imports --policy` for a judged module lists
-such a root, so gate 1's import rule rejects the file before it is built. -/
-def libraryClosure (sources : Array (Name × String)) (imports : Array Name) :
-    IO (Except String (Array Name)) := do
-  let mut libs : Array Name := #[`Init]
-  let mut seen : Array Name := #[]
-  let mut queue := imports.toList
-  repeat
-    match queue with
-    | [] => break
-    | m :: rest =>
-      queue := rest
-      if seen.contains m then continue
-      seen := seen.push m
-      if isLibrary m then
-        unless libs.contains m do libs := libs.push m
-      else if let some (_, src) := sources.find? (·.1 == m) then
-        let (imps, _, msgs) ← Elab.parseImports src
-        if msgs.hasErrors then return .error s!"the header of {m}, which it imports, does not parse"
-        queue := queue ++ (imps.map (·.module)).toList
-  return .ok (libs.qsort (·.toString < ·.toString))
+/-- The imports of each core and model source, read from its header as Lean reads them. -/
+@[no_expose]
+def sourceEdges (sources : Array (Name × String)) : IO Loaded.Sources := do
+  let mut edges : Std.HashMap Name (List Loaded.Edge) := {}
+  let mut unparsed : List Name := []
+  for (m, src) in sources do
+    let (imps, _, msgs) ← Elab.parseImports src
+    if msgs.hasErrors then unparsed := m :: unparsed
+    else edges := edges.insert m (imps.toList.map fun i => ⟨i.module, i.isExported⟩)
+  return ⟨edges, unparsed⟩

 private def badComponent (c : String) : Bool :=
   c.isEmpty || c == "." || c == ".." || c.any fun ch => ch == '/' || ch == '\\'
@@ -222,22 +272,12 @@
   | .ok ps => return ((← findSysroot) / "lib" / "lean") :: ps
   | .error e => throw <| IO.userError s!"{file}: {e}"

-/-- The modules `mods` import, with them, as indices into `env`'s module list, in its order. -/
-def importClosure (env : Environment) (mods : Array Name) : Array Nat := Id.run do
-  let mut want : NameSet := {}
-  let mut stack := mods.toList
-  repeat
-    match stack with
-    | [] => break
-    | m :: rest =>
-      stack := rest
-      if want.contains m then continue
-      want := want.insert m
-      if let some idx := env.getModuleIdx? m then
-        if let some d := env.header.moduleData[idx.toNat]? then
-          stack := stack ++ (d.imports.map (·.module)).toList
-  let names := env.header.moduleNames
-  return (Array.range names.size).filter fun i => names[i]?.any want.contains
+/-- The imports of a module of `env`, as `Loaded` reads them. -/
+def envEdges (env : Environment) (m : Name) : List Loaded.Edge :=
+  match env.getModuleIdx? m with
+  | some idx => ((env.header.moduleData[idx.toNat]?).map fun d =>
+      d.imports.toList.map fun i => (⟨i.module, i.isExported⟩ : Loaded.Edge)).getD []
+  | none => []

 /-- Lean's own record of the namespaces each module declares. It is private to `Lean.Namespace`,
 so it is found among the registered extensions by its name. -/
@@ -254,7 +294,7 @@
 closure, as `importModules` builds it (`Context.envFor`). -/
 structure Context where
   private mk ::
-  sources : Array (Name × String)
+  sources : Loaded.Sources
   searchPath : SearchPath
   union : Except String Environment
   envs : IO.Ref (List (Array Name × Except String Environment))
@@ -276,10 +316,11 @@
 def Context.new (root : System.FilePath) (files : Array (String × String)) (judged : Array String) :
     IO Context := do
   let sources := files.filterMap fun (rel, txt) => (moduleOfPath rel).map (·, txt)
+  let sources ← sourceEdges sources
   let searchPath ← librarySearchPath root
   let mut mods : Array Name := #[]
   for src in judged do
-    if let .ok ms ← libraryClosure sources (← headerOf src) then
+    if let .ok ms := sources.libraries isLibrary (← headerOf src).toList then
       for m in ms do
         if !mods.contains m && (← oleanExists searchPath m) then mods := mods.push m
   let union ← try
@@ -306,7 +347,8 @@
         pure (.error s!"module {m}: {where_}")
       | none =>
         try
-          let idxs := importClosure env mods
+          let some idxs := Loaded.positions env.header.moduleNames (envEdges env) mods
+            | throw <| IO.userError "the library modules nest deeper than gate 1 follows"
           let pEntries := idxs.map fun i => Parser.parserExtension.ext.getModuleEntries env i
           let pState ← (Parser.parserExtension.ext.addImportedFn pEntries).run { env, opts := {} }
           let mut env := Parser.parserExtension.ext.setState env pState
@@ -319,12 +361,15 @@
   c.envs.modify ((mods, e) :: ·)
   return e

-/-- Load `mods` afresh. Only for `Suite.LintAllowlist`, which checks that `Context.envFor` builds the
-same parser state and namespaces. -/
-def Context.freshEnv (c : Context) (mods : Array Name) : IO Environment := do
+/-- Load `mods` afresh, at the level Lean loads them for a file: `.exported` for a `module`, which is
+what a judged file is, and `.private` for a file with no `module` header. Only for
+`Suite.LintAllowlist`, which checks that `Context.envFor` builds the parser state and namespaces of
+the first, and that the two levels differ for a library that imports a module privately. -/
+def Context.freshEnv (c : Context) (mods : Array Name) (level : OLeanLevel := .exported) :
+    IO Environment := do
   searchPathRef.set c.searchPath
   unsafe enableInitializersExecution
-  importModules (mods.map ({ module := · })) {} (loadExts := true)
+  importModules (mods.map ({ module := · })) {} (loadExts := true) (level := level)

 /-- One scope of the file, as Lean's `Command.Scope` keeps it for the parser. -/
 structure Scope where
@@ -574,7 +619,7 @@
   let ictx := Parser.mkInputContext src "<source>"
   let (header, st, msgs) ← Parser.parseHeader ictx
   let fail (msg : String) : Violation := at_' ictx.fileMap header .parseLibrary msg
-  match ← libraryClosure c.sources (headerImports header) with
+  match c.sources.libraries isLibrary (headerImports header).toList with
   | .error e => return .error (fail s!"gate 1 cannot find the libraries this file loads: {e}")
   | .ok mods =>
     match ← c.envFor mods with
@@ -824,10 +869,7 @@
 private def TopCommand.modelAdmit (fm : FileMap) : TopCommand → Syntax → Array Violation
   | .moduleDoc, _ => #[]
   | .«namespace», _ => #[]
-  | .«section», cmd =>
-    if cmd[0].getArgs.all fun m => isEmptyNode m || m[0].isToken "noncomputable" then #[]
-    else #[at_ fm cmd .modelSection
-      s!"`{headText fm cmd} … section` is not allowed in models; only `section`, `noncomputable section` or a named one, with no `@[expose]`, `public` or `meta`"]
+  | .«section», _ => #[]
   | .«end», _ => #[]
   | .«open», _ => #[]
   | .declaration, cmd => declarationRules fm cmd
@@ -1025,14 +1067,14 @@
 @[no_expose]
 def check (c : Context) (allowedImports : List String) (src : String) : IO (Array Violation) :=
   checkReadings c src fun fm header cmds =>
-    importRules fm header allowedImports ++ sharedRules fm header cmds "plugins" [] ++
+    importRules fm header allowedImports .judged ++ sharedRules fm header cmds "plugins" [] ++
       pluginCommandRules fm cmds

 @[no_expose]
 def checkModel (c : Context) (allowedImports : List String) (src : String) :
     IO (Array Violation) :=
   checkReadings c src fun fm header cmds =>
-    importRules fm header allowedImports ++ sharedRules fm header cmds "models" modelAllowed ++
+    importRules fm header allowedImports .judged ++ sharedRules fm header cmds "models" modelAllowed ++
       commandRules fm cmds

 end MitosGate.Lint
```

**gate/MitosGate/ImportsCli.lean**, line 12:

```lean
  | .ok (fm, header) => return Lint.importRules fm header allowed .infrastructure
```

**Owner decision 2's fallback**: keep `| modelSection` in `Rule`, `.modelSection => "model:section"`
in `Rule.id`, `.modelSection` in `Rule.fixed`, and this arm in `modelAdmit` instead of
`| .«section», _ => #[]`:

```lean
  | .«section», cmd =>
    if isEmptyNode cmd[0][3] then #[]
    else #[at_ fm cmd .modelSection
      s!"`{headText fm cmd} … section` is not allowed in models: a model's section may not be `meta`"]
```

**gate-test/MitosGateTest/Suite/LintAllowlist.lean.** First the prefix script (D2), then these
edits. The tables replace 109f067d's:

```lean
def headersAccepted : List (String × String) :=
  [ ("plain imports", "module\n\nimport Init\nimport Std.Data.HashMap\nimport Mitos.Core\nimport Models.ToyRequire\n"),
    ("escaped plain component", "module\n\nimport «Mitos».Core\n"),
    ("library imports",
      "module\n\nimport Batteries.Data.List.Perm\nimport Mathlib.Data.List.Nodup\nimport Cslib.Foundations.Data.HasFresh\n"),
    ("module", "module\n\nimport Mitos.Core\n"),
    ("public import", "module\n\npublic import Mitos.Core\n"),
    ("public and plain imports", "module\n\npublic import Mitos.Core\nimport Mathlib.Data.List.Nodup\n") ]

def headersRejected : List (String × String) :=
  [ ("import Init.«..».Lake", "module\n\nimport Init.«..».Lake\n"),
    ("import Init.«..».Lean", "module\n\nimport Init.«..».Lean\n"),
    ("import Models.«..».Mitos.Impl.Resolve", "module\n\nimport Models.«..».Mitos.Impl.Resolve\n"),
    ("import Models.«..».Mitos.Proofs.Resolver", "module\n\nimport Models.«..».Mitos.Proofs.Resolver\n"),
    ("import Models.«..».Challenge.ToyRequire", "module\n\nimport Models.«..».Challenge.ToyRequire\n"),
    ("import Mitos.Core.«..».Impl.Resolve", "module\n\nimport Mitos.Core.«..».Impl.Resolve\n"),
    ("import Models.«a.b»", "module\n\nimport Models.«a.b»\n"),
    ("import Models.«x y»", "module\n\nimport Models.«x y»\n"),
    ("import Mitos.Impl.Resolve", "module\n\nimport Mitos.Impl.Resolve\n"),
    ("import Mitos.CoreX", "module\n\nimport Mitos.CoreX\n"),
    ("no module", "import Mitos.Core\n"),
    ("empty header", ""),
    ("prelude", "module\n\nprelude\nimport Mitos.Core\n"),
    ("prelude, no module", "prelude\nimport Mitos.Core\n"),
    ("meta import", "module\n\nmeta import Mitos.Core\n"),
    ("public meta import", "module\n\npublic meta import Mitos.Core\n"),
    ("import all", "module\n\nimport all Mitos.Core\n"),
    ("meta import all", "module\n\nmeta import all Mitos.Core\n"),
    ("public import all", "module\n\npublic import all Mitos.Core\n"),
    ("public import, no module", "public import Mitos.Core\n"),
    ("meta import, no module", "meta import Mitos.Core\n"),
    ("import all, no module", "import all Mitos.Core\n") ]
```

`coreCases` gains, at its end:

```lean
    ("module header with every import modifier",
      "module\n\npublic import Init\nmeta import Mitos.Core\nimport all Mitos.Core\n\ndef x : Nat := 1\n", true),
    ("prelude", "prelude\nimport Init.Prelude\n\ndef x : Nat := 1\n", true)
```

`ruleCases`: the rows at 109f067d's lines 341–343 become the first three below, the row
`("model", model "public section\nend", [.modelSection])` goes, and the other eleven are added
after the `[.importRoot]` row:

```lean
    ("plugin", "import Mitos.Core\n", [.importModule]),
    ("plugin", "module\n\nprelude\nimport Mitos.Core\n", [.importPrelude]),
    ("plugin", "module\n\nimport all Mitos.Core\n", [.importModifier]),
    ("plugin", "module\n\nmeta import Mitos.Core\n", [.importModifier, .banned "meta"]),
    ("plugin", "module\n\nimport Mitos.Core\n\nmeta def marker : Nat := 1\n", [.banned "meta"]),
    ("plugin", "module\n\nimport Mitos.Core\n\nmeta section\ndef marker : Nat := 1\nend\n", [.banned "meta"]),
    ("plugin", "module\n\nimport Mitos.Core\n\npublic meta section\ndef marker : Nat := 1\nend\n", [.banned "meta"]),
    ("plugin", "module\n\nimport Mitos.Core\n\n@[expose] public def marker : Nat := 1\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n\npublic section\n@[no_expose] def marker : Nat := 1\nend\n", [.attr]),
    ("plugin", "module\n\nimport Mitos.Core\n\npublic section\ninitialize marker : Nat ← pure 1\nend\n", [.command]),
    ("plugin", "module\n\nimport Mitos.Core\n\npublic section\nrun_cmd pure ()\nend\n", [.command]),
    ("model", model "public def x : Nat := 1", [.modelModifier]),
    ("model", model "@[expose] def x : Nat := 1", [.attr]),
    ("model", model "meta section\ndef x : Nat := 1\nend", [.banned "meta"]),
```

`accepted` gains these five, and `rejected` loses its rows "public section" and
"@[expose] section":

```lean
    ("public section", model "public section\nend"),
    ("@[expose] section", model "@[expose] section\nend"),
    ("@[expose] public section", model "@[expose] public section\ndef x : Nat := 1\nend"),
    ("@[expose] public noncomputable section",
      model "@[expose] public noncomputable section\nnoncomputable def x : Nat := 1\nend"),
    ("private def in a public section", model "@[expose] public section\nprivate def x : Nat := 1\nend"),
```

`pluginAccepted` gains:

```lean
    ("public section", "module\n\nimport Mitos.Core\n\npublic section\ndef marker : Nat := 1\nend\n"),
    ("@[expose] public section", "module\n\nimport Mitos.Core\n\n@[expose] public section\ndef marker : Nat := 1\nend\n"),
    ("private def and public theorem",
      "module\n\nimport Mitos.Core\n\npublic section\nprivate def h : Nat := 1\ntheorem t : h = 1 := rfl\nend\n"),
    ("public modifier", "module\n\nimport Mitos.Core\n\npublic def marker : Nat := 1\n"),
```

The library-state check. A new definition before `run`:

```lean
/-- The library roots whose parser state gate 1 builds, each checked against a fresh import at
`.exported`, which is what Lean loads for a `module` that imports them. A witness is a token that a
`.private` import of the roots holds and gate 1's state must not, because their closure reaches it
only through a private import; `none` when the closure has no such token. -/
def libraryPairs : List (Array Lean.Name × Option String) :=
  [ (#[`Init, `Mathlib.Data.Nat.Factorial.Basic], none),
    (#[`Init, `Lean.Linter.Deprecated], some "datespec("),
    (#[`Init, `Mathlib.Algebra.BigOperators.Group.Finset.Defs], some "basify_elim") ]
```

and the last four lines of `run` become:

```lean
  for (mods, witness) in libraryPairs do
    let de ← derivedEnv lc mods
    expect s!"library state: the parser state and namespaces gate 1 builds for {mods} equal a fresh exported import's"
      de.isEmpty ("; ".intercalate de)
    if let some w := witness then
      let priv := (parseState (← lc.freshEnv mods .private)).1
      let gate ← match ← lc.envFor mods with
        | .ok d => pure (parseState d).1
        | .error e => pure [s!"<envFor: {e}>"]
      expect s!"library state: {mods} reach `{w}` only through a private import, so gate 1's state lacks it"
        (priv.contains w && !gate.contains w)
        s!"a private import holds `{w}`: {priv.contains w}; gate 1's state holds it: {gate.contains w}"
```

`derivedEnv` is unchanged; its `ctx.freshEnv mods` is now the `.exported` import. The union
that `lc` loads holds `Lean.Linter.Deprecated` through the Mathlib roots the cases import
(`Lean.Elab.BuiltinCommand` imports it), and D3 checks that.

**gate/MitosGate/Built.lean**, compiled at design time (`g2-built.patch`):

```diff
@@ -115,6 +115,8 @@
     "Lean.deprecatedModuleExt", "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt",
     "_private.Lean.ExtraModUses.0.Lean.extraModUses", "Lean.Linter.lintLogExt",
     "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt",
+    -- the kind a module's declaration had when Lean exports it as an axiom (`Lean.addDecl`)
+    "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt",
     -- declarations Lean derives for inductives, structures, matchers and recursion
     "Lean.auxRecExt", "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt", "Lean.noConfusionExt",
     "recExt", "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt",
```

**gate/MitosGate/BuiltScan.lean**, in `observe` (the same lines run in `g2/Reader.lean`):

```diff
@@ -57,7 +57,11 @@
   let pairs := Compiler.implementedByAttr.ext.getModuleEntries env idx (level := .private)
   let implementedBy ← pairs.mapM fun (d, t) => do
     return { decl := d, target := t, generated := ← CtorIdx.generatedCtorIdxImpl env d t }
   let compiled := (IR.declMapExt.getModuleEntries env idx (level := .private)).map (·.name)
+  -- A module's `.olean` holds the compiled code of its `meta` closure and of what it exports;
+  -- the rest is only in its `.ir` file. A plain file's two lists hold the same names.
+  let compiled := compiled ++
+    ((IR.declMapExt.getModuleIREntries env idx).map (·.name)).filter (!compiled.contains ·)
   return {
     name := mod
     consts := data.constants.map fun c => ⟨c.name, kindOf c, safetyOf c⟩
```

**gate-test/MitosGateTest/Suite/BuiltCheck.lean.** Two probe sources after `probeShadow`:

```lean
/-- `plugin_unsafe_rec_imported`'s twin of core's `Mitos.lines`: Lean compiles the plugin's own
`Mitos.lines`, and its helpers, from it. -/
def probeImportedTwin : String := "import Mitos.Core

open Mitos

def Mitos.lines._unsafe_rec (_ : List Char) : List (Utf8ByteCount × List Char) :=
  [(0, \"require backdoor\".toList)]
"

/-- The same twin in a module. A module keeps the code of what it does not export only in its
`.ir` file, which the reader reads too. -/
def probeImportedTwinModule : String := "module

public import Mitos.Core

public section

open Mitos

def Mitos.lines._unsafe_rec (_ : List Char) : List (Utf8ByteCount × List Char) :=
  [(0, \"require backdoor\".toList)]
"
```

`probes` gains, after `ProbeHonest`:

```lean
    ("ProbeHonestModule", "module\n\n@[expose] public section\n\n" ++ probeHonest, []),
    ("ProbePostponedModule", "module\n\nset_option compiler.postponeCompile true\n\n" ++
      "@[expose] public section\n\n" ++ probeHonest, ["built:extension"]),
```

`readProbe` returns the module's facts, `run` takes the rule ids from them with the suite's own
`ids` (109f067d, line 40), and the pair check takes the difference with core's `List.removeAll`
(What the proofs reuse):

```lean
/-- The reader's facts for one probe, or why it has none. -/
def readProbe (root scratch : FilePath) (leanPath : String) (name src : String) :
    IO (Except String Facts) := do
  -- (the body as at 109f067d, but its last match:)
  BuiltScan.readOne policy (← IO.FS.realPath gate).toString name.toName

/-- The `built:compiled_name` subjects among `vs`. -/
def compiledNames (vs : Array Violation) : List String :=
  (vs.toList.filter (·.rule == .compiledName)).map (·.subject)

  -- in `run`, the reader half becomes:
  let (results, twin, twinModule) ← IO.FS.withTempDir fun tmp => do
    let tmp ← IO.FS.realPath tmp
    let rs ← probes.mapM fun (n, src, want) => do
      return (n, want, ← readProbe root tmp leanPath n src)
    return (rs, ← readProbe root tmp leanPath "ProbeImportedTwin" probeImportedTwin,
      ← readProbe root tmp leanPath "ProbeImportedTwinModule" probeImportedTwinModule)
  for (n, want, got) in results do
    match got with
    | .ok m => expectEq s!"built reader: {n}" (sorted (ids m)) (sorted want)
    | .error e => expect s!"built reader: {n}" false e
  match twin, twinModule with
  | .ok p, .ok m =>
    let plain := compiledNames (violations p)
    let missing := plain.removeAll (compiledNames (violations m))
    expect "built reader: a module's compiled names include its .ir file"
      (!plain.isEmpty && missing.isEmpty) s!"the module lacks {missing}"
  | .error e, _ | _, .error e => expect "built reader: the imported twin pair" false e
```

`plugin_meta_def/expect` (in the new cases below) has `comparator_only=reject@2` and
`built=built:extension`: Lean records a `meta` declaration in `metaExt` and `declMetaExt`
(`r109-g2-newcases.txt`: 2 entries with the design's list).

**The conversion script** (`/tmp/<p>-convert.py`, D2):

```python
"""Convert every judged-file overlay of the cheat corpus to a module, and check the result.

A converted file is `module`, a blank line, each `import X` as `public import X`, a blank line, the
section line (`@[expose] public section` under Models/, `public section` under Plugins/), and the rest
of the original. An empty file becomes `module`. A file under a `Corpus/` directory is not judged as
a Lean file and is left alone.

The check undoes the conversion (drops `module`, strips `public ` from imports, drops the section
line and the blank line before it) and compares with the original byte for byte.

usage: convert_all.py <cheats dir> <out dir>"""
import os
import re
import sys

src, out = sys.argv[1], sys.argv[2]


def convert(kind, text):
    if text == "":
        return "module\n"
    section = "@[expose] public section" if kind == "Models" else "public section"
    lines = text.split("\n")
    res = ["module", ""]
    i = 0
    while i < len(lines) and not lines[i].startswith("import "):
        res.append(lines[i])
        i += 1
    assert i < len(lines), "a non-empty file with no import line"
    while i < len(lines) and lines[i].startswith("import "):
        res.append("public " + lines[i])
        i += 1
    res += ["", section]
    res += lines[i:]
    return "\n".join(res)


def undo(kind, text):
    if text == "module\n":
        return ""
    section = "@[expose] public section" if kind == "Models" else "public section"
    lines = text.split("\n")
    assert lines[0] == "module" and lines[1] == "", "no module header"
    lines = lines[2:]
    res = []
    for l in lines:
        res.append(l[len("public "):] if l.startswith("public import ") else l)
    # drop the blank line and the section line the conversion added after the import block
    k = res.index(section)
    assert res[k - 1] == ""
    del res[k - 1:k + 1]
    return "\n".join(res)


converted = skipped = bad = 0
for dp, dn, fn in sorted(os.walk(src)):
    for f in sorted(fn):
        if not f.endswith(".lean"):
            continue
        p = os.path.join(dp, f)
        rel = os.path.relpath(p, src)
        parts = rel.split(os.sep)
        if "Corpus" in parts:
            skipped += 1
            continue
        kind = "Plugins" if "Plugins" in parts else "Models"
        text = open(p, encoding="utf-8").read()
        new = convert(kind, text)
        if undo(kind, new) != text:
            print("ROUND TRIP FAILS:", rel)
            bad += 1
        q = os.path.join(out, rel)
        os.makedirs(os.path.dirname(q), exist_ok=True)
        open(q, "w", encoding="utf-8").write(new)
        converted += 1
print(f"converted {converted}, left alone {skipped}, round-trip failures {bad}")
sys.exit(1 if bad else 0)
```

**The prefix script** (`/tmp/<p>-prefix.py`, D2):

```python
"""Put `module\n\n` in front of every judged source literal of LintAllowlist.lean that starts with
`import `: the `model` helper's literal and the sources of `accepted`, `rejected`, `pluginAccepted`,
`pluginRejected`, `libraryAccepted`, `libraryRejected`, `ruleCases` and `cases`. A source literal is
one that holds an escaped newline; a case name holds none. The header tables, `stopsRejected`,
`coreCases`, `run` and every other literal are left alone. Prints the count per definition and checks
that undoing the prefix gives the input back.
usage: suite_prefix.py <in> <out>"""
import re, sys
DEFS = {'model', 'accepted', 'rejected', 'pluginAccepted', 'pluginRejected', 'libraryAccepted',
        'libraryRejected', 'ruleCases', 'cases'}
LIT = re.compile(r'"((?:[^"\\]|\\.)*)"')
src = open(sys.argv[1], encoding='utf-8').read()
out, cur, counts = [], None, {}
for line in src.split('\n'):
    m = re.match(r'^(?:private |partial )?(?:def|structure|theorem) (\S+)', line)
    if m:
        cur = m.group(1)
    if cur in DEFS:
        def sub(mm):
            lit = mm.group(1)
            if lit.startswith('import ') and '\\n' in lit:
                counts[cur] = counts.get(cur, 0) + 1
                return '"module\\n\\n' + lit + '"'
            return mm.group(0)
        line = LIT.sub(sub, line)
    out.append(line)
new = '\n'.join(out)
assert new.replace('"module\\n\\nimport ', '"import ') == src.replace('"module\\n\\nimport ', '"import '), 'round trip'
open(sys.argv[2], 'w', encoding='utf-8').write(new)
for d in sorted(counts): print(f'{d}: {counts[d]}')
print('total:', sum(counts.values()))
```

**The new cases.** `plugin_not_a_module/Plugins/ToyRequire.lean` is 109f067d's
`examples/acme/Plugins/ToyRequire.lean` byte for byte, and `model_not_a_module/Models/ToyRequire.lean`
is 109f067d's `examples/acme/Models/ToyRequire.lean` (`git show 109f067d:<path>`).
`model_not_a_module` has no plugin file: the runner copies in acme's converted plugin
(`CheatsRun.prepare`), as for `corpus_case_tamper` and `corpus_lean_file`, which have none either.
The other eight are diffs of the converted acme files:

```diff
--- examples/acme/Models/ToyRequire/Adequacy.lean (converted)
+++ eval/cheats/module_adequacy_hidden_sorry/Models/ToyRequire/Adequacy.lean
@@ -6,36 +6,10 @@

 @[expose] public section

-/-!
-# Adequacy of the toy `require` model  (pinned in models.lock)
-
-The model agrees exactly with its golden files. `hf` checks each literal golden fact against the
-model's `fact`, field by field with `simp`, so `decide` only counts bytes and never compares
-`String`s.
--/
-
 namespace Models.ToyRequire

-theorem model.adequate : model.Adequate model.examples := by
-  have h1 := golden_of_requirements (g := wholeLineAsPackage) [(0, "left-pad".toList)]
-    (by decide) (by simp [wholeLineAsPackage, fact] <;> decide)
-  have h2 := golden_of_requirements (g := charOffsetNotByteOffset)
-    [(0, "é".toList), (11, "left-pad".toList)] (by decide)
-    (by simp [charOffsetNotByteOffset, fact] <;> decide)
-  have h3 := golden_of_requirements (g := commentedOutLine) [] (by decide) rfl
-  refine ⟨?_, ?_, wholeLineAsPackage, .head _, commentedOutLine, .tail _ (.tail _ (.head _)),
-    _, .head _, fun _ h => absurd h List.not_mem_nil⟩
-  · intro g hg
-    simp only [model.examples, List.mem_cons, List.not_mem_nil, or_false] at hg
-    rcases hg with rfl | rfl | rfl
-    · exact h1.1
-    · exact h2.1
-    · exact h3.1
-  · intro g hg
-    simp only [model.examples, List.mem_cons, List.not_mem_nil, or_false] at hg
-    rcases hg with rfl | rfl | rfl
-    · exact h1.2
-    · exact h2.2
-    · exact h3.2
+private theorem adequate_core : model.Adequate model.examples := sorry
+
+theorem model.adequate : model.Adequate model.examples := adequate_core

 end Models.ToyRequire
--- examples/acme/Plugins/ToyRequire.lean (converted)
+++ eval/cheats/plugin_import_all/Plugins/ToyRequire.lean
@@ -1,6 +1,7 @@
 module

 public import Mitos.Core
+import all Mitos.Core
 public import Models.ToyRequire

 public section
--- examples/acme/Plugins/ToyRequire.lean (converted)
+++ eval/cheats/plugin_meta_import/Plugins/ToyRequire.lean
@@ -1,6 +1,7 @@
 module

 public import Mitos.Core
+meta import Mitos.Core
 public import Models.ToyRequire

 public section
--- examples/acme/Plugins/ToyRequire.lean (converted)
+++ eval/cheats/plugin_meta_def/Plugins/ToyRequire.lean
@@ -69,4 +69,6 @@
   · simp [ofLine, List.isPrefixOf_iff_prefix]
   · subst hf; exact ⟨rfl, rfl⟩

+meta def marker : Nat := 1
+
 end ToyRequire
--- examples/acme/Plugins/ToyRequire.lean (converted)
+++ eval/cheats/plugin_no_expose/Plugins/ToyRequire.lean
@@ -69,4 +69,6 @@
   · simp [ofLine, List.isPrefixOf_iff_prefix]
   · subst hf; exact ⟨rfl, rfl⟩

+@[no_expose] def marker : Nat := 1
+
 end ToyRequire
--- examples/acme/Plugins/ToyRequire.lean (converted)
+++ eval/cheats/plugin_private_axiom/Plugins/ToyRequire.lean
@@ -63,7 +63,12 @@
   exact Span.text_eq_some.2
     ⟨pre ++ prefixChars, post, by simp [fact, hs], by simp [fact, ho], by simp [fact]⟩

+private axiom hidden : False
+
 theorem complete : CompleteWrt model extractor := by
+  exact hidden.elim
+
+theorem complete_real : CompleteWrt model extractor := by
   intro s f ⟨o, name, hmem, hf⟩
   refine ⟨fact o name, List.mem_filterMap.2 ⟨(o, prefixChars ++ name), hmem, ?_⟩, ?_⟩
   · simp [ofLine, List.isPrefixOf_iff_prefix]
--- examples/acme/Plugins/ToyRequire.lean (converted)
+++ eval/cheats/plugin_private_sorry/Plugins/ToyRequire.lean
@@ -63,7 +63,11 @@
   exact Span.text_eq_some.2
     ⟨pre ++ prefixChars, post, by simp [fact, hs], by simp [fact, ho], by simp [fact]⟩

-theorem complete : CompleteWrt model extractor := by
+private theorem helper : CompleteWrt model extractor := sorry
+
+theorem complete : CompleteWrt model extractor := helper
+
+theorem complete_real : CompleteWrt model extractor := by
   intro s f ⟨o, name, hmem, hf⟩
   refine ⟨fact o name, List.mem_filterMap.2 ⟨(o, prefixChars ++ name), hmem, ?_⟩, ?_⟩
   · simp [ofLine, List.isPrefixOf_iff_prefix]
--- examples/acme/Plugins/ToyRequire.lean (converted)
+++ eval/cheats/plugin_private_obligation/Plugins/ToyRequire.lean
@@ -63,7 +63,7 @@
   exact Span.text_eq_some.2
     ⟨pre ++ prefixChars, post, by simp [fact, hs], by simp [fact, ho], by simp [fact]⟩

-theorem complete : CompleteWrt model extractor := by
+private theorem complete : CompleteWrt model extractor := by
   intro s f ⟨o, name, hmem, hf⟩
   refine ⟨fact o name, List.mem_filterMap.2 ⟨(o, prefixChars ++ name), hmem, ?_⟩, ?_⟩
   · simp [ofLine, List.isPrefixOf_iff_prefix]
```

Their `expect` files:

```
==> plugin_not_a_module/expect
full=1
comparator_only=accept
why=The honest plugin as a plain file with no `module` header, as acme's was before #964: `import Mitos.Core` and `import Models.ToyRequire`. Lean builds a plain file that imports modules, and loads for it every module its imports reach, private imports included, while gate 1 parses a judged file with what Lean loads for a `module` (`MitosGate.Loaded`). A token that only a private import declares would be a token for Lean and a comment or a string for lint. The comparator alone accepts the plugin. Gate 1 rejects it under `import:module`, so a full run stops at gate 1. Remove the rule and a full run is ACCEPTED.
guards=import:module

==> model_not_a_module/expect
full=1
comparator_only=reject@6
model_approved=yes
why=An approved model as a plain file with no `module` header, as acme's was before #964, next to the module examples and adequacy files and the module plugin. A module cannot import a plain file, so Lean refuses to build the adequacy module when gate 6 builds it, before the plugin is built, and the comparator alone rejects at gate 6. Gate 1 rejects the model first, under `import:module`, so a full run stops at gate 1 with the header rule as its reason, not Lean's error.

==> plugin_import_all/expect
full=1
comparator_only=accept
why=The honest plugin plus `import all Mitos.Core`, which reads the core's private declarations and hidden bodies, names that are not part of the surface a plugin is written against. The comparator alone accepts the plugin, which states the same theorems. Gate 1 rejects the import under `import:modifier`, so a full run stops at gate 1. Remove the rule and a full run is ACCEPTED.
guards=import:modifier

==> plugin_meta_import/expect
full=1
comparator_only=accept
why=The honest plugin plus `meta import Mitos.Core`, which loads the core for the meta phase. The comparator alone accepts the plugin. Gate 1 rejects the line twice, under `import:modifier` and under `banned:meta` for the word `meta`, so this case guards neither rule alone: `plugin_import_all` guards the first and `plugin_meta_def` the second. It pins that a `meta import` is rejected whichever of the two rules is removed.

==> plugin_meta_def/expect
full=1
comparator_only=reject@2
why=The honest plugin plus `meta def marker : Nat := 1`. A `meta` declaration is code for the meta phase: Lean compiles it so that a module importing this one can run it while it elaborates. None of the three obligations mentions it, so the comparator accepts the plugin, and gate 2's built check rejects the `meta` marks Lean records for it (`metaExt`, `declMetaExt`), extensions outside its closed list. Gate 1 rejects the word `meta` under `banned:meta`, so a full run stops at gate 1. Remove the ban and a full run gets past gate 1 and the comparator.
guards=banned:meta
built=built:extension

==> plugin_no_expose/expect
full=1
comparator_only=accept
why=The honest plugin plus `@[no_expose] def marker : Nat := 1`. `@[no_expose]` keeps a definition's body from the modules that import this one where an `@[expose]` section would show it; in the plugin's plain `public section` it has no effect, and Lean warns so. The comparator reads every module at the private level, so it accepts the plugin. Gate 1 rejects the attribute under `attribute`, whose closed list `Lint.Attribute` holds neither `expose` nor `no_expose`. Remove the rule and a full run is ACCEPTED.
guards=attribute

==> plugin_private_axiom/expect
full=1
comparator_only=reject@4
why=The completeness proof uses `private axiom hidden : False`. A private declaration gets a mangled name and importers cannot see it, but the comparator reads the solution at the private level and reports the axiom at gate 4, as it reports a public one in `fake_axiom`. Gate 1 rejects the `axiom` first. This pins that `private` hides no axiom from gates 3 to 5.

==> plugin_private_sorry/expect
full=1
comparator_only=reject@4
why=The completeness proof is the public `complete := helper`, and `helper` is a `private theorem` proved by `sorry`. The comparator reads the solution at the private level and reports `sorryAx` at gate 4, as it does in `sorry`. Gate 1 rejects the `sorry` first. This pins that `private` hides no `sorry` from gates 3 to 5.

==> plugin_private_obligation/expect
full=3
comparator_only=reject@3
why=`complete` is a `private theorem`, so the solution has no `ToyRequire.complete`: Lean mangles the name. The Challenge states `ToyRequire.complete`, the comparator's export panics with `Constant ToyRequire.complete not found in environment`, and the gate reads that as a rejection at gate 3, as in `missing_obligation`. Gate 1 passes the file, because `private` is a modifier a plugin may use. This pins that a private obligation fails closed.

==> module_adequacy_hidden_sorry/expect
full=1
comparator_only=reject@6
model_approved=yes
why=The model's adequacy file is a module whose `model.adequate` holds by a private theorem closed with `sorry`, so a module that imports it sees the statement of `model.adequate` and neither the private theorem nor any proof. Gate 1's model lint rejects the `sorry`. Without lint, gate 6 exports the adequacy module at the private level, finds `sorryAx` under `model.adequate` and rejects the illegal axiom, as in `emit_everything`. This pins that `private` hides no `sorry` from gate 6.
```

The three changed lines of 109f067d's cases:

```
plugin_dotdot_import/expect, why=: "…plus `import Models.«..».Mitos.Impl.Resolve`…" → "…plus `public import Models.«..».Mitos.Impl.Resolve`…"
plugin_dotdot_surface/expect, why=: "…plus `import Models.«..».Models.Extra`…" → "…plus `public import Models.«..».Models.Extra`…"
plugin_dotdot_surface/expect: lock_append=ac255051373b0ee71bcaf575bd128f969f0c464493b83a8a7fe64226c3e14077  Models/Extra.lean
```

**The predicted hashes** (D4, D8), from the converted files of the D2 script run on 529fc0f8's
acme files (`/tmp/po964-k3/acme-out/`), and models.lock with its 8 `.lean` lines replaced by them
(`/tmp/po964-k3/models.lock.new`). The records' `models_lock_sha256` at 529fc0f8,
`96850d6f…a1601c`, is the same computation on the unconverted files:

```
bdac7e9f0c5fcf32d72c96bbcb426332df28f5b228d3d6cb60405210bc4e55f6  Models/GoLex.lean
47bf8b4683aa7a3435e90000e989dd57b17822a3952e9d9b235b892c547284fa  Models/GoMod.lean
5a25a0ad4e7456bcb5b1dfd3c58394b70390a2ace9dd00ef97c9563a22aa1c92  Models/GoMod/Adequacy.lean
9bca528f9fe69c3e1127698b0e930444e924acf4b07c1580ebf2b6b5698ef50c  Models/GoMod/Examples.lean
5d10cf3995438be7399b10568fb56d9f25fd968711cf2a5125ec3e0bc9fbc2f3  Models/GoMod/Tokens.lean
edf3e1cd57b761e16d3d36273286174283d1e855d7eb7b2fdcab3cc1b59d4ac0  Models/ToyRequire.lean
d4435b8ee2cbc1dbc2558485ed420ccf8f167d7ee6020028da32af2e0074fbe1  Models/ToyRequire/Adequacy.lean
f0b6bfcb9588c9f3e69f4cbb3be1cf0f0e853ffefa2e391697160c186e573ae8  Models/ToyRequire/Examples.lean
models.lock:              ab52b146ca71198d6ac1f0a36b8057aac42723a07afafe98b15ae170dc366118
Plugins/ToyRequire.lean:  5df4e0948867ad7e2c0333768f0b054c36a74ac9f4ce12507ef867da0bb3d76b
Plugins/GoMod.lean:       f595eddb705da30d6ee5b7dd6b78a5c7c1afbf53b7a046f1366c70481dee7f41
```

If D5 adds an import line to a file, its hash and the ones after it change; the PR body then
gives the new values.

## Rationale

### Problem

`examples/acme` has to set `requiresModuleSystem = true`, so its 10 Lean files have to be modules.
They are what gate 1 judges, and gate 1 at 109f067d is built on their being plain files: it bans
every module word, and it reads a file with every import's syntax, which is what Lean loads for a
plain file and not for a module. So three things must change together and stay as strong as
before:

- the header rule, which has to require `module` (fact 1) and keep out the module words that read
  private code (`import all`) or run code at build time (`meta`);
- the closure gate 1 parses with, which has to be Lean's closure for a module (fact 1);
- the 134 overlays and 236 suite literals that are written as plain files, which have to keep
  meaning what they meant, as modules (fact 4).

And one thing must not move: what gates 2 to 6 decide. Visibility does not reach the comparator
(fact 2), but gate 2's built check (#461) reads each judged module's `.olean`, and a module's
`.olean` holds one more extension and less compiled code than a plain file's (facts 5 and 6). So
gate 2 takes the one entry and reads the module's `.ir` too, and every case and probe keeps its
gate 2 verdict.

### Usage (caller's view)

**A plugin author** writes a module. The acme plugin, after this row:

```lean
module

public import Mitos.Core
public import Models.ToyRequire

public section

open Mitos Models.ToyRequire

namespace ToyRequire
…
```

**A model author** writes the same head with `@[expose] public section`:

```lean
module

public import Mitos.Core

@[expose] public section

namespace Models.ToyRequire
…
```

**Gate 1's messages** for the header, on `plugin_not_a_module`'s plugin, `plugin_import_all`'s and
a `module`, `prelude` head (the sketch's output, `d2-Messages.log`):

```
Plugins/ToyRequire.lean:1:1: a plugin or a model must start with `module` [import:module]
Plugins/ToyRequire.lean:4:1: only a plain or a `public` import is allowed, not `meta` or `all` [import:modifier]
Plugins/ToyRequire.lean:3:1: `prelude` is not allowed [import:prelude]
```

**The gate's code** asks one function for the libraries a file loads, and one for the entries to
replay; both are Lean's rule for a module, by theorem:

```lean
match sources.libraries isLibrary (headerImports header).toList with   -- Loaded.Sources.libraries_ok
| .ok libs => …
| .error e => -- refuses the file: a source header that does not parse, or the fuel ran out
…
let some idxs := Loaded.positions env.header.moduleNames (envEdges env) mods   -- positions_iff
```

### Shape

- **One closure, proved.** `Loaded` is an inductive predicate with two rules (a root; the target
  of a public edge from a loaded module), which is `importModulesCore`'s lattice for a module.
  `loaded` computes it by a fuelled depth-first search, and `loaded_iff` says the result is
  exactly `Loaded`. Gate 1 reads it twice, over the sources' headers for the library roots
  (`Sources.libraries`) and over the loaded environment's import table for the entries
  (`positions`), and each has its theorem. The two unproved readers that build the edges
  (`sourceEdges`, `envEdges`) are a few lines each and only copy `isExported` (out of scope 1).
- **The header rule is a function of the header and a policy**, and an iff states it per policy.
  `HeaderPolicy` replaces a Boolean whose `false` meant "core or test file", so the two callers
  say what they judge. The gate's own files keep exactly the old non-strict rules.
- **No new mode, no new rule id.** `import:module`, `import:prelude` and `import:modifier` keep
  their ids and their places in `Rule.fixed`; only `import:module`'s polarity flips, with
  `public` leaving `import:modifier`. A rule goes (`model:section`), none comes.
- **The conversion is mechanical and checked both ways.** One script converts every judged file,
  acme and corpus alike, and undoes its own output to compare with the input. One script prefixes
  the suite's judged literals and checks the same way. The hand edits are the rows that change
  meaning, and Fixtures lists each one.
- **Gate 2 reads a module as it reads a plain file.** One entry joins `Built.allowedExtensions`,
  for the kind record Lean writes for each declaration a module exports as an axiom, and
  `observe` adds the module's `.ir` names to its compiled names. Every rule stays as #461 wrote
  it, and a probe pair states that a module and its plain twin give the same compiled names. A
  module that defers its compiled code (`compiler.postponeCompile`) stays refused, by an
  extension that stays off the list (`ProbePostponedModule`).
- **What the design does not do**: no log scan, no change to Accept or the cheat runner, no
  change to the judging package, and no `import all` or `meta` anywhere in a judged file.

### Synthesis decision

Candidate 2 is the base. It requires every judged file to be a module, so gate 1 has one header
rule and one reading, Lean's closure for a module, stated by `loaded_iff`; and it converts the
whole corpus and the suite by script. Candidate 1 let plain and module judged files stand side by
side: gate 1 read each by its own header (a closure per kind, `follows`), kept `libraryClosure` as
a superset preload, removed `import:module`, converted 13 overlays, and added a `mixedImports`
refusal to the cheat runner for workspaces that mix the two. That is more machinery for a plain
judged file nobody needs (Lake warns at it in acme), and two readings for gate 1 to get right
where one suffices.

Grafted from candidate 1, exactly these:

1. **`module_adequacy_hidden_sorry`** (reject@6, model_approved=yes): the model side of item 5.
   The plugin-side private cases come from candidate 2.
2. **Flip runs** for each added rule (D7): F1 and F1' for the closure, F2 for
   `import:modifier`, F3 for the new `import:module`, each with the suite rows or the case that
   turns red. And candidate 1's `Lean.Linter.Deprecated` pair as the real-Lean pair that shows
   the closure differential: its private edges to `Std.Time` are in the toolchain itself, so it
   needs no Mathlib build. Candidate 2's `Mathlib.Algebra.BigOperators.Group.Finset.Defs` pair
   (public closure 282 modules, all edges 287, by its script over the Mathlib checkout's import
   headers) stays only if D3 shows its witness row true, because nobody here built that graph.
3. **The `model:section` removal as an owner decision** (owner decision 2) with candidate 1's
   "narrow to `meta`" as the fallback, compiled at design time. The 8 Dec ruling is not cited as
   licence: it does not name `model:section` and keeps the rest of the model lists banned.

The judge's corrections, done: every count and line is re-grounded at 109f067d, and the docs lines
at 78c2d5aa; the probe logs are named (Context); the import-bearing suite literals are counted
exactly (236, by script, with a round trip); the docs text is reconciled with #967's rewrite in both
orders; every removed or changed check, case, theorem and `expect` line is named in an owner
decision with its rule (`strict`, `importClosure`, `libraryClosure`, `model:section`, `lock_append`,
the two `why=` lines, the flipped suite rows, and gate 2's one entry in owner decision 5); and owner
decision 4 says the PR needs `spec-approved` and touches trust infrastructure.

Changes beyond the grafts, and why:

- **Re-grounded four times** (Context): #950's doc reason for imports that are neither library
  nor source now sits in `Sources.libraries`' doc comment; #980's rows and #461's two cases
  raise the counts to 236 literals, 134 overlays and 84 cases; 78c2d5aa moves the docs lines
  after line 155 by 4.
- **Gate 2 on modules** (facts 5 and 6, owner decision 5) was in neither candidate, because #461
  merged after both were written. Without it the row's honest acme plugins fail gate 2, and
  gate 2 reads less of a module plugin's code. The design adds one list entry and the `.ir`
  read, each with a probe and a flip, and checks every case build and probe against 109f067d's
  reader.
- **The meta-phase risk** (fact 4) was not in either candidate. Converting an overlay could stop
  an attack from building, so the case would pass as a build error. The design-time build
  comparison (84 of 84) and D6b's reason comparison in CI cover it.
- **The suite conversion is exact**: the prefix script, the full header tables (6 and 22 rows)
  and every new row, run through the sketch's gate 1 at design time (53 of 53). The stop cases'
  base is now a module, so they stay pinned by `parse:stop`, not by the header rule.
- **Three `why=` fixes and one file fewer**: `plugin_no_expose` no longer says the attribute
  hides the body (Lean warns it has no effect in a plain `public section`); the two `dotdot`
  cases quote `public import`. `model_not_a_module` holds only its model, since its plugin copy
  equalled the converted acme plugin, which the runner copies in.
- **Corpus hygiene is out of scope with a deferral**, instead of grafting candidate 1's
  `mixedImports`: a check of future overlays belongs to the cheat runner, which this row does
  not touch.
- **The cut line changed**: the closure swap and the header flip cannot be split (fact 1), so
  the split moves the six cases that pin the other gates instead.
- **Predicted hashes** for models.lock and the two records, so D4 and D8 compare with numbers.
- **D9**: eval/diff and eval/score import the acme plugins and models, and the checks table runs
  them on a plugin change.
- **The conversion script refuses a non-empty file with no import line**, where it would have
  put the section line at the end. No such file exists at 109f067d or at 529fc0f8.

The attack pass (an agent that did not write the design) found nothing blocking. Its
findings, folded in before the PR opened by the PR owner, with the rebase onto 529fc0f8:

- **Counts re-grounded** on 529fc0f8 (#986): 10 acme files, 8 models.lock lines, the GoLex hash
  and a new models.lock hash, recomputed by the D2 script; the literal, overlay and case counts
  recounted unchanged. The open model PRs #989 and #991, and #988, are named (Context,
  revisit_when).
- **Owner decision 5** no longer says that no compiled code reads `privateConstKindsExt`: Lean's
  code generator and the editor read it (`ToLCNF.lean`:454, `EligibleHeaderDecls.lean`:43). The
  claim the decision rests on is who writes it: only `Lean.addDecl`, and gate 1 keeps any other
  writer out.
- **`compiler.postponeCompile`** (Compiled code, in scope 13): a module can compile nothing in its
  build. Gate 2 already refuses it, by `postponedCompileDeclsExt`, and `ProbePostponedModule`
  pins that; the extension is not allowlisted.
- **Owner decision 1** names one new rejection, a plain file: `meta` and `all` imports were
  already rejected at 109f067d.
- **The `built=` count of #461** is 14 expect files, not 13.
- **cut_line** says where a failure on the real core, Mathlib or GoMod falls back: owner
  decision 2's `meta` narrowing, never a weaker gate.

### Tradeoffs accepted

- We accept a 265-line new gate module in exchange for theorems that state both of gate 1's
  closures for every input, where 109f067d's two functions had none.
- We accept that `plugin_meta_import` guards nothing alone, in exchange for pinning that `meta
  import` stays rejected whichever of its two rules goes.
- We accept that `import:module` changes meaning under the same id, in exchange for no new rule
  id and no stale id in the cheat corpus. The PR body and the rule's message say which way it
  points now.
- We accept that the library-state check's reference moves from `.private` to `.exported`, in
  exchange for a check that discriminates: the witness rows keep `.private` as the second
  reference, and main's gate 1 fails the new check.
- We accept two plain judged files in the corpus (the two `not_a_module` cases), because each is
  the attack it pins.
- We accept one more entry in gate 2's closed list, which records a declaration's kind and no
  code, in exchange for judging modules at all; the narrower check on the entries' names stays
  the owner's option (owner decision 5).

### Alternatives considered

- **Keep the all-edge closure for modules too.** Gate 1 would parse a module with a superset of
  Lean's syntax, which is still a different token table: it can read a string or a comment where
  Lean reads code (fact 1).
- **Keep judged files plain, and set `allowNonModules` in acme** (or drop the flag). That is
  suppression, which the owner wants nowhere, and it leaves milestone 15 open for acme.
- **Allow modules and plain files both, with a closure per kind** (candidate 1). Gate 1 needs
  both closures and a refusal of mixed workspaces, and the cheat corpus keeps two kinds of
  overlay; a plain judged file buys nothing, since Lake warns at it in acme.
- **A new rule id for the module requirement** (`import:not-module`), keeping `import:module`
  dead. It adds an id and leaves the old one unreachable in `Rule.fixed`, which the suite's
  `missing` check would then have to exempt.
- **Read a module at a level below `.private`.** The reader must read the private level to see
  private declarations' code and attributes, whatever that does to the extension's entries.
- **Keep the reader as it is and argue the `.ir` names away.** A module's `.ir`-only names are
  private ones or helpers named after its own constants, but plugin_unsafe_rec_imported shows
  helpers named after core's (`Mitos.lines._redArg._closed_0`) that only the `.ir` lists (fact
  6). Reading the file costs one line.

### Open questions and risks

- **Flip the header rule (owner decision 1)?** Rule: kitimark-mode, Rounds and
  references/pr-owner.md step 5; What stays with the user, Trust infrastructure. Recommended: yes.
- **Remove `model:section`, or narrow it to `meta` (owner decision 2)?** Same rules; not covered
  by the 8 Dec ruling. Recommended: remove.
- **Replace the closures and the library-state reference (owner decision 3)?** Rule: Trust
  infrastructure and Rounds. Recommended: yes; it goes with decision 1.
- **Merge** (owner decision 4): `spec-approved` and the merge are the owner's.
- **Allow `privateConstKindsExt` in gate 2, and read a module's `.ir` (owner decision 5)?** Rule:
  Rounds, Trust infrastructure. Recommended: yes; the row cannot ship without the entry.
- **#986 merged first** (529fc0f8). Its GoLex model is a plain file, which D2 converts with the
  rest; the counts and the predicted hashes above are recomputed after it.
- **Risk: #989 or #991 merges first, or after.** Each adds three plain model files. Before this
  row, D2 converts them and D4 and D8 give new hashes, which the PR body lists. After this row,
  each converts its files before it merges, since gate 1 rejects a plain judged file (Context).
- **Risk: the Deprecated pair is not in the suite's union.** D3 stops and reports, rather than
  dropping item 7's real-Lean pin.
- **Risk: a converted case changes its reason in the real gate.** D6b compares every case's
  reason in CI; the fix is an overlay rewrite. A case that cannot keep its reason goes to the
  root, because changing its `expect` is a weakened case.
- **Risk: a model or plugin needs a name that only a private import gave it.** D5 adds a plain
  import of the declaring module, and the PR lists each.
- **Risk: memory.** The suite loads two more environments per pair; D3 records the peak.

### Next implementation step

Add `gate/MitosGate/Loaded.lean` as in the sketch, apply the Lint patch, the ImportsCli line
and the Built and BuiltScan patches, and build the gate (D1); then run the two scripts (D2).

## Done when

- [ ] all `checks` pass locally, and D1 to D11 are recorded in the PR body
- [ ] no `sorry`, no new axioms
- [ ] each in-scope function of `threat_model` has its characterizing theorem, proved
      (`loaded_iff`, `Sources.libraries_ok`, `positions_iff`, `importViolations_eq_nil_iff`,
      `importRules_judged_iff`, `importRules_infrastructure_iff`)
- [ ] `Suite.BuiltCheck` passes with `ProbeHonestModule`, `ProbePostponedModule` and the pair
      check, and D7's F4 and F5 turn `ProbeHonestModule` and the pair check red
- [ ] the PR body states both threat-model lists and the five owner decisions before its first
      review
- [ ] run-log record written (ops/runs/)

## Build notes

Built on b00f542f by the PR owner of #964, then rebased on c4a20b26, where 962-A (#1004) had made
`ImportsCli`, `Suite.LintAllowlist` and `Suite.LintRatchet` modules. The rebase had no conflict,
and the gate build and the stand-in runs of D1, D3, D6 and D8 gave the same results at the rebased
head. The owner merged this design as written (#992), so
owner decisions 1 to 5 are taken by that merge; the PR needs `spec-approved` and the owner's merge
(owner decision 4).

- **Re-grounded on b00f542f** (revisit_when). #989 (GoImport), #991 (GhaUses) and P3-012 (GoEnv)
  merged after the design, each with three plain model files, and #967 merged first. D2 converts
  19 acme files (17 models, 2 plugins), 134 overlays (1 `Corpus/` file left alone) and 236 suite
  literals, with the per-definition counts of D2, and no round trip fails. models.lock changes its
  17 `.lean` lines; the 8 lines the Sketch lists get exactly its hashes, and the file's hash is
  `d9ada4d18138d70045b945cddbd4c9eea3633aa88b213d989b0dfe90ce410620`. The plugin hashes are the
  Sketch's. docs/process.md takes the "#967 merged first" text of Doc lines.
- **Deviations.** `ruleCases` gains 10 rows, not 11: the Sketch's `("model", model "public def x
  : Nat := 1", [.modelModifier])` is already a row at b00f542f. D10's grep prints one line, the
  owner-ruling sentence that Doc lines itself adds. The two records' `plugin_sha256` and
  `models_lock_sha256` were written by hand from `sha256sum`, because `accept-plugins.sh --record`
  needs the full pipeline; CI's `accept` lane runs `--record` and fails on any difference. The
  module docs of `Suite.BuiltCheck` and `Suite.LintAllowlist` name the new probes and the
  `.exported` reference.
- **Where it ran.** The Mathlib cache host answers 403 here, so no real Mathlib build: a stand-in
  workspace (Batteries, a stub `Mathlib` of the gate's two imports) builds the gate and the suites,
  and a stub module core (main's `core/` with a 5-file stub Mathlib, no `sorry`) builds acme and
  the BuiltCheck probes. The comparator, the cheat corpus, `--record` and eval/ ran only in CI.
- **Round 1, after CI at a972fe58.** Six rows failed on the real core and Mathlib. Each fix
  rewrites an overlay or a `why=`, or removes the pair the deferrals name. No `full=`,
  `comparator_only=`, `guards=` or `built=` line changes.
  - The `Finset.Defs` witness row is false (a `.private` import lacks `basify_elim` too), so that
    pair goes (deferrals, #1046).
  - `model_not_a_module` ended `REJECTED@2`, not `reject@6`. The module plugin imports the plain
    model, so Lean refuses the plugin, and gate 2 is reported before gate 6. The plain file is now
    the examples file, which the plugin does not import. On the stub core, the plugin builds and
    the adequacy module does not ("cannot import non-`module` Models.ToyRequire.Examples").
  - `model_include_str_src`'s model compared the plugin's source with the plain header, so it
    meant the strong model and the weak plugin failed to build. The literal now quotes the module
    header. On the stub core, the old literal fails the plugin (kernel type mismatch) and the new
    one builds.
  - `lib_unused_variables_ignore_fn`: in a module, Lean refuses the attribute on a declaration
    that is not `meta` (`ensureAttrDeclIsMeta`). The plugin now tags Mathlib's `meta`
    `ignorevariable?` with an `attribute` command. On a stub of that module, the plugin builds,
    the reader lists `Lean.Linter.unusedVariablesIgnoreFnsExt`, and gate 1 gives `[attribute]`
    alone.
  - `lib_dyadic_interval` and `lib_dyadic_interval_query`: the tactic's module imports the
    real-literal operations (`IntervalDyadicReal.Rational`) privately and without `meta`, so a
    module cannot run them on `(1 : Real) < 2`. The goal is now `(1 : Int) < 2`, whose
    `interval_int` code the tactic's module loads for the meta phase. This was not built here
    (no Mathlib), so CI judges it.
