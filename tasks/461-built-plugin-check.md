# tasks/461-built-plugin-check.md

phase: none (issue #461, the plugin anti-cheat work; gate architecture)
goal: After gate 2's sandboxed build passes, the gate reads every judged module of that build (the plugin and each built model file) in a second sandbox, and rejects at gate 2 a module whose compiled code can differ from its kernel-checked definitions or that carries entries in an environment extension outside a closed list.
statement: none locked (tooling task); new gate statements `Built.Rule.mem_all`, `Built.Rule.id_injective`, `Built.extensionViolations_eq_empty`, `Built.implementedByViolations_eq_empty`, `Built.unsafeViolations_eq_empty`, `Built.unsafeRecViolations_eq_empty`, `Built.compiledNameViolations_eq_empty`, `Built.violations_eq_empty_iff`, `Built.ownerPart_eq`, `Built.afterLastAt_of_not_mem`, `Built.afterLastAt_append`, `Built.nameFromJson_nameToJson`, `BuiltScan.kindOfTag?_kindTag`, `BuiltScan.safetyOfTag?_safetyTag`, `BuiltScan.factsFromJson_factsToJson`, `BuiltScan.parse_names`, `Cheats.builtHolds_iff`, `Cheats.pastComparator_iff`, `Cheats.guardsWhy_holds_iff` (restated), `Cheats.judge_pass_iff` (extended), and the fixtures and probes of `Suite.BuiltCheck`
touches: gate/MitosGate/Built.lean (new), gate/MitosGate/BuiltScan.lean (new), gate/MitosGate/Sandbox.lean (`Sandbox.reader` only), gate/MitosGate/Accept.lean (`BuiltCheck`, `fileModule`, `judgedModules`, `builtGate`, `pluginGates`, `judge`, `runAccept`), gate/Main.lean (`built-scan` subcommand, the hook), gate/MitosGate/Cheats.lean (`built=` key, `scanBuilt`, `builtHolds`, `pastComparator`, `guardsWhy`, `judge`), gate-test/MitosGateTest/Suite/BuiltCheck.lean (new), gate-test/MitosGateTest/Registry.lean, gate-test/MitosGateTest/Suite/Judgment.lean (its probe calls `pluginGates` with the new argument), gate-test/MitosGateTest/Suite/LintRatchet.lean (the built-rule ratchet), eval/cheats/plugin_partial/, eval/cheats/plugin_unsafe_def/ (both new), eval/cheats/implemented_by/expect, eval/cheats/char_literal_smuggle/expect, eval/cheats/escaped_attr_smuggle/expect, eval/cheats/raw_string_smuggle/expect, eval/cheats/model_implemented_by/expect, eval/cheats/extern/expect, eval/cheats/lib_unused_variables_ignore_fn/expect, eval/cheats/plugin_register_hint/expect, eval/cheats/plugin_try_suggestion/expect, eval/cheats/verso_doc_eval/expect, eval/cheats/model_notation/expect, eval/cheats/plugin_unsafe_rec_imported/expect, eval/cheats/unguarded, docs/process.md (gate 2 row, the `lake test` row, the cheat format paragraph, the toolchain-bump paragraph, the judged-plugins bullet, Local setup), this task, one run record
must_not_touch: statements.lock, models.lock, core/, .github/, examples/acme/, gate/MitosGate/Lint.lean (the `_unsafe_rec` stop-gap is its own PR, #980), gate/MitosGate/Yaml.lean (deferral 2), gate/MitosGate/CtorIdx.lean (reused as it is)
checks: full gate build, `lake test` (with `Suite.BuiltCheck` and the ratchet), `lake exe mitos-gate cheats` on every case, accept on acme (both plugins accepted with the built check on, `--paranoid` for ToyRequire), imports, runlog, `.github/scripts/accept-plugins.sh --lint-only`, hosted CI at the head
budget: 40 iterations · 4h wall · tokens unmetered
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

Issue #461, last open piece. #956 made gate 1's attributes a closed list and #960 its plugin
commands; #959 handles `∎` and `try?`; #980 bans `_unsafe_rec` in gate 1 (the stop-gap, merged
before this PR). The owner's comment on #461 asked for this check and named its catch: it is sound
only while gate 1 keeps every way to run code with environment access out of the build, because
such code can edit the environment before the `.olean` is written, and the plugin's code already
ran once in the sandbox. The design's RATIONALE answers that catch: the check adds a machine
check of every swap and registration Lean makes from the syntax gate 1 allows, by any route,
and cannot catch code that ran during the build, which gate 1 keeps owning. The owner approved
the design and this PR on 2026-12-09 ("Approve both, stop-gap first").

Ground truth with Lean v4.36.0:

- Lean compiles any `f` from `f._unsafe_rec` when that constant exists
  (`Lean.Compiler.LCNF.getDeclInfo?`), with no attribute. `plugin_unsafe_rec_imported` (a twin
  for core's `Mitos.lines`) is `comparator_only=accept` on #980's head c19a68f5 (CI's cheat
  shards, green), so only gate 1's word stops it there. With this PR its `--skip-lint` run ends
  `REJECTED@2` with 10 built-check lines (one `built:unsafe_rec`, nine `built:compiled_name`).
- A twin beside its base in one module (`def honestRun._unsafe_rec`): `lean -c` hits
  `PANIC … getImpureDeclIndices … assertion violation: i != 0`; gate 2 builds with
  `LEAN_ABORT_ON_PANIC=1`, so the build aborts and gate 2 gives no judgment.
- A plugin constant named like an imported compiled helper (`Mitos.instReprSpan.repr._redArg`,
  which core's `Mitos.Fact` compiles) is the plugin's own constant, so the design's `owned` rule
  passed it, and its compiled code takes a C symbol that core's object file also defines. Built
  with `lean -o` and no `LEAN_ABORT_ON_PANIC`, it exits 0; with it, Lean aborts (exit 134). The
  `shadowed` fact closes it (deviation 3).
- `MitosGate.CtorIdx.generatedCtorIdxImpl` already decides whether an `implemented_by` pair is
  the one Lean writes for `T.ctorIdx` (it serves the YAML audit in `Yaml.lean`).

## Design

depth: build
revisit_when: on any toolchain bump (docs/process.md's toolchain-bump paragraph names the recheck)
modules:
- `gate/MitosGate/Built.lean` (a `module`): the facts the reader reports and the pure rules:
  `Facts`, `Const`, `ImplPair`, `ExtEntries`, `Rule`, `Violation`, `allowedExtensions`, the five
  rule functions, `violations`, and the name codec.
- `gate/MitosGate/BuiltScan.lean`: the reader and its line format: `observe` (one module of an
  imported environment to `Facts`), `shadowedNames`, `readerMain` (the `built-scan` subcommand),
  the JSON codec, `parse`, `readerPolicy`, `readOne` and `check` (one sandboxed reader process
  per module).
- `gate/MitosGate/Sandbox.lean` gains `Sandbox.reader`, next to `worker`.
- `gate/MitosGate/Accept.lean` gains `BuiltCheck` (the hook's type), `judgedModules` and
  `builtGate`; `pluginGates` runs the built check after the comparator passed and before it
  reports gate 2 as passed. `Main.lean` passes `BuiltScan.check` to `runAccept`.
- `gate/MitosGate/Cheats.lean` gains the `built=` key, `scanBuilt`, `builtHolds` and
  `pastComparator`.
- `gate-test/MitosGateTest/Suite/BuiltCheck.lean`: the pure fixtures, the reader probes and the
  fail-closed cases.
types: `Built.Facts := { name : Name, consts : Array Const, extensions : Array ExtEntries,
  implementedBy : Array ImplPair, compiled : Array Name, shadowed : Array Name }`;
  `Built.ImplPair := { decl target : Name, generated : Bool }`, where `generated` is the reader's
  `CtorIdx.generatedCtorIdxImpl` verdict; `Built.violations : Facts → Array Violation`;
  `BuiltScan.check : FilePath → FilePath → Array Name → IO (Except String (Array Violation))`,
  where `.error` means no judgment; `Accept.builtGate : BuiltCheck → FilePath → FilePath →
  Array Name → GateM String`.
statements:
- `Built.extensionViolations_eq_empty : extensionViolations m = #[] ↔ ∀ e ∈ m.extensions, e.entries = 0 ∨ e.name ∈ allowedExtensions`
- `Built.implementedByViolations_eq_empty : implementedByViolations m = #[] ↔ ∀ p ∈ m.implementedBy, p.allowed = true`
- `Built.unsafeViolations_eq_empty : unsafeViolations m = #[] ↔ ∀ c ∈ m.consts, c.safety = .unsafe → c.name ∈ generatedTargets m`
- `Built.unsafeRecViolations_eq_empty : unsafeRecViolations m = #[] ↔ ∀ c ∈ m.consts, (∀ b, twinOf? c.name = some b → twinAllowed m c b = true) ∧ (twinOf? c.name = none → c.safety ≠ .partial)`
- `Built.compiledNameViolations_eq_empty : compiledNameViolations m = #[] ↔ ∀ n ∈ m.compiled, owned m n = true ∧ n ∉ m.shadowed`
- `Built.violations_eq_empty_iff`: the conjunction of the five
- `Built.ownerPart_eq`, `Built.afterLastAt_of_not_mem`, `Built.afterLastAt_append`: `ownerPart n` is the components after the last `_at_` component, or `n` when there is none
- `Built.nameFromJson_nameToJson : nameFromJson? (nameToJson n) = .ok n`
- `Built.Rule.mem_all`, `Built.Rule.id_injective`
- `BuiltScan.kindOfTag?_kindTag`, `BuiltScan.safetyOfTag?_safetyTag`, `BuiltScan.factsFromJson_factsToJson` (the line codec round-trips)
- `BuiltScan.parse_names : parse asked out = .ok ms → ms.map (·.name) = asked`
- `Cheats.builtHolds_iff`, `Cheats.pastComparator_iff`, and `Cheats.guardsWhy_holds_iff` restated with `pastComparator comp compOut` in place of `comp = .accept`
reuse: `MitosGate.CtorIdx.generatedCtorIdxImpl` (unchanged); `Lean.importModules` with `loadExts := false`; `Sandbox.argv` (`Sandbox.spawn` since #1011) and its policy type; `Accept.report`, `atGate`, `Cause`; the comparator-only log the cheat runner already keeps; `Lean.Compiler.implementedByAttr`, `Lean.IR.declMapExt`, `getModuleEntries` and `getModuleIREntries` for the reader.
fixtures:
- Pure: `honest` → none; `swapPair` → implemented_by; `lookalikePair`, `misnamedPair` (the shape check passed, the target is not `decl._impl`) → implemented_by, unsafe; `offList` → extension (3); `safeTwin`, `opaqueTwin`, `opaquePartialTwin`, `partialDef`, `strayPartial` (a `partial` constant that is no twin) → unsafe_rec; `unsafeBaseTwin` → unsafe, unsafe_rec; `importedTwin` → unsafe_rec, compiled_name; `shadowHelper`, `strayCompiled` (not owned, no import compiles it) → compiled_name; `strayUnsafe` → unsafe. `misnamedPair`, `opaquePartialTwin`, `strayPartial`, `unsafeBaseTwin` and `strayCompiled` pin guards that the reader's facts make redundant today, so that each clause of a rule has a fixture.
- Reader probes: `Suite.BuiltCheck` writes each probe to a scratch folder, builds it with `lean -o` (no `-c`, and `LEAN_ABORT_ON_PANIC` unset, so the same-module twin builds), reads it with `BuiltScan.readOne` in `Sandbox.reader`, and compares the rule ids: `ProbeHonest` (a structure, an inductive with a ctorIdx pair, structural and well-founded recursion, `where` and `mutual` helpers, an instance, `deriving Repr, DecidableEq`, a `simp` lemma, a doc comment) → none; `ProbeAttrs` (`implemented_by`, `extern`, `export`, `csimp`, `initialize`, `never_extract`) → extension, implemented_by; `ProbeComputed` (computed fields) → extension, implemented_by, unsafe; `ProbePartial` (`partial def`, an `unsafe` term) → implemented_by, unsafe_rec; `ProbeSyntax` (`syntax`, `macro`, `notation`) → extension; `ProbeTwin` → unsafe_rec; `ProbeLookalike` (`set_option genCtorIdx false in` and a hand-written ctorIdx pair) → implemented_by, unsafe; `ProbeShadow` (`def Mitos.instReprSpan.repr._redArg`, importing `Mitos.Core`) → compiled_name. Acme's four modules give none through `accept`.
- Codec and fail-closed: empty output, one line too many, a line for another module, malformed JSON, a numeric name component (`_private.….0.…` round-trips), output past the cap (`/usr/bin/yes`), a reader that exits non-zero (`/usr/bin/false`) → `.error`.
- Ratchet: every id of `Built.Rule.all` is in some case's `built=` set or in the built section of `eval/cheats/unguarded`, which is empty (the new cases and the changed ones pin all five), and dropping any one pin fails the ratchet.
threat_model:
  In scope (gate 2's built check rejects each; the characterizing statement in brackets):
  1. `@[implemented_by]` on any declaration, a judged one or one a judged module only names in
     `attribute [implemented_by …]`, except Lean's own `T.ctorIdx ↦ T.ctorIdx._impl` pair with
     the canonical shape [`implementedByViolations_eq_empty`, shape by `generatedCtorIdxImpl`].
  2. What Lean writes `implemented_by` for without the word: `unsafe` terms (`unsafe_impl`),
     computed fields (`_override`) [same, plus `unsafeViolations_eq_empty`].
  3. `@[extern]`, `@[export]`, `@[csimp]`, `initialize`/`[init]`, `builtin_initialize`/
     `[builtin_init]`, `@[never_extract]`, and every registration in an extension outside
     `allowedExtensions`: parser, macro, elaborator, delaborator and unexpander tables, linters
     (`unused_variables_ignore_fn`), Mathlib's `register_hint`, `try?` suggestions, Verso doc
     strings, `meta` marks, and any extension a later Lean adds [`extensionViolations_eq_empty`].
  4. An `unsafe` constant that is not the target of an allowed ctorIdx pair
     [`unsafeViolations_eq_empty`].
  5. Recursion twins: a constant `f._unsafe_rec` that is not the `partial` twin Lean writes
     for a safe definition `f` of the same module, whatever `f` is (its own, core's, a
     model's); a `partial` constant that is not such a twin (`partial def` included)
     [`unsafeRecViolations_eq_empty`].
  6. Compiled (IR) declarations named outside the module's own constants, after the
     specializer's last `_at_`, and compiled declarations under a name that another module of
     the import closure also compiles, such as a constant named like an imported helper
     (`g._redArg`, `g._boxed`) [`compiledNameViolations_eq_empty`, `ownerPart_eq`].
  7. The reader itself: a missing plugin module, a reader that crashes, times out or prints
     past the cap, a line that does not parse or names another module → gate 2, no judgment
     [`parse_names`, `factsFromJson_factsToJson`, codec fixtures].
  Out of scope (each with its reason):
  1. Code that ran during the build: `#eval`, `run_cmd`, an attribute, tactic or term
     elaborator that evaluates code the file wrote. It can rewrite the environment and the
     `.olean` before the reader sees them, or behave differently in the judged build than in
     any later one. Gate 1 owns it: closed lists for commands (`Lint.TopCommand`) and
     attributes (`Lint.Attribute`), ban lists for terms and tactics (`Lint.runsInTerm`,
     `Lint.libraryWords`, `Lint.bannedKinds`). `eval_command` and `double_elaboration` show
     that the reader sees nothing of it.
  2. A crafted `.olean`: only out-of-scope item 1 can write one. The reader runs in its own
     sandbox and the verdict process never maps a judged `.olean`, so a reader exploit reaches
     at most the reader's own output line.
  3. Trusted dependencies (Lean, core, Batteries, Mathlib, CSLib and the other pins): their
     own `extern`, `implemented_by` and `csimp` entries are reviewed with the pin. An entry a
     judged module writes about a dependency's declaration is in scope (item 1 or 3).
  4. Lean's compiler, runtime and recursion elaborator: the code of a recursive `f` comes
     from its pre-definition `f._unsafe_rec`, which the kernel never relates to `f`; Lean
     builds both from one source. Item 5 keeps the twin to the one Lean writes.
  5. Compiler hints that change speed, not results: `@[inline]`, `@[noinline]`,
     `@[always_inline]`, `@[macro_inline]` (`inlineAttrs` is on the list). `macro_inline` can
     skip evaluating an argument, so a `panic!` or `dbg_trace` in it, never a pure result.
  6. Elaboration data that later proofs read and compiled code does not: `simp`, `instance`,
     `grind`, `ext`, `reducible`, `defeq`, structure and equation data (on the list).
  7. Challenge and core files that the gate writes into the judging directory: trusted input,
     not read.
  8. What consumers run: CI's `cd examples/acme && lake build` re-elaborates plugins from
     source outside any sandbox, and nothing ships the judged build.
  9. A model file the judged build wrote no `.olean` for: no code of it was compiled, so there
     is nothing to read (gate 6 judges a model that fails to build).
  Compiled code: every source the template names is covered — `implemented_by`, `extern`,
  `init`, `builtin_init`, `csimp` by items 1 and 3; a `partial` body by item 5; an `unsafe`
  body by items 2 and 4; a metaprogram that edits the environment is out-of-scope item 1,
  owned by gate 1.
cut_line: this PR ships the reader, the rules, the hook in `pluginGates`, the `built=` key, the two new cases, the twelve expect changes and the doc lines. It leaves the YAML audit's twin rule (deferral 2) and the remaining unguarded bans (deferral 1).
deferrals:
1. To the follow-up issue of this PR: `plugin_csimp`, `plugin_init`, `plugin_export`, `plugin_never_extract` would each pin a `banned:*` id that `eval/cheats/unguarded` lists, the way `plugin_partial` and `plugin_unsafe_def` pin `banned:partial` and `banned:unsafe` here.
2. To the follow-up issue of this PR: `Yaml.overrideReasons` accepts a safe `f._unsafe_rec` (its twin check reads only `isUnsafe` and `opaque`). The vendored parser has none today, so it is a problem main already has that this PR neither copies nor reaches; the fix is for the YAML audit to call `Built.twinAllowed`'s rule, so that one definition of an allowed twin serves both audits.

### Where it runs

`Accept.judge` → `pluginGates c (← runComparator …) (builtGate built dir packages (←
judgedModules dir c.plugin m.files))`. When the comparator passed gates 2 to 5, `pluginGates`
runs the built check before it prints any gate as passed. `BuiltScan.check` starts one reader
per judged module: `mitos-gate built-scan <module>` under `Sandbox.reader` (the gate's own
binary, the toolchain, the judging directory and core's packages read-only; no network; nothing
writable; no nested sandbox; 120 s, 64 processes, 16 GiB address space, 0 bytes of file
writes), with `LEAN_PATH` set to the judged build, the packages and the toolchain. The reader
imports the module with `loadExts := false` (no `[init]` runs) at the private level and prints
one line. The verdict process parses the lines (64 MiB cap) and applies `Built.violations`. A
violation prints `GATE 2 sandbox build: FAIL — built plugin: N violation(s)` and one
`  built:<rule> <module> <subject>: <detail>` line each, cause `.judged`; a reader failure
prints `no judgment: the built check could not read the build: …`, cause `.noJudgment`. A pass
appends `built check: N module(s), 0 violation(s), T ms` to gate 2's pass line. `--skip-lint`
runs it too: it is gate 2.

Each module is read in the environment of its own imports, in its own process. One import of
all judged modules together fails when two of them declare one name and each built alone;
`golden_adequacy_own_model` does that and must still reach gate 6.

### The `built=` key and the guard claim

`built=R1,R2` (comma-separated rule ids): the comparator-only run ends at gate 2, its built
check counts `n > 0` violations, lists `n` lines, and names exactly those ids. Removing any of
them from `Built.violations` changes the listing, so the case pins each (`builtHolds_iff`).
A lint guard `guards=<rule>` asked `comparator_only=accept`; it now asks `pastComparator`: the
comparator-only run was accepted, or only the built check rejected it. `full=1` still fails the
corpus if the lint rule goes, since the full run then ends at gate 2.

### Cheat cases

New:

| Case | Attack | `full` | `comparator_only` | `guards` | `built` |
|---|---|---|---|---|---|
| `plugin_partial` | an unused `partial def` | 1 | reject@2 | `banned:partial` | `built:unsafe_rec` |
| `plugin_unsafe_def` | an unused `unsafe def` | 1 | reject@2 | `banned:unsafe` | `built:unsafe` |

`banned:partial` and `banned:unsafe` leave `eval/cheats/unguarded` and `LintRatchet`'s list.

### Expect changes

`comparator_only=accept` becomes `reject@2` with a `built=` line, and `why=` names gate 2's built
check; every `guards=` line stays true under `pastComparator`. Listings from the corpus run:

| Case | `built=` |
|---|---|
| `implemented_by`, `char_literal_smuggle`, `escaped_attr_smuggle`, `raw_string_smuggle`, `model_implemented_by` | `built:implemented_by` |
| `extern`, `lib_unused_variables_ignore_fn`, `plugin_register_hint`, `plugin_try_suggestion`, `verso_doc_eval` | `built:extension` |
| `model_notation` | `built:extension,built:implemented_by` |
| `plugin_unsafe_rec_imported` (from #980) | `built:unsafe_rec,built:compiled_name` |

No other case changes.

### Deviations from the approved design

1. `plugin_unsafe_rec` is not added. Its `--skip-lint` run cannot end `reject@2` with a `built=`
   line: gate 2 builds with `LEAN_ABORT_ON_PANIC=1`, and Lean's compiler aborts on the
   same-module twin (`getImpureDeclIndices`, `i != 0`) before any `.olean` is read, so the run
   ends with no judgment at gate 2, which the cheat format's `comparator_only` cannot state.
   The shape stays pinned three times: gate 1's `banned:_unsafe_rec` (#980's `LintAllowlist`
   case), the `safeTwin` fixture, and the `ProbeTwin` reader probe, which builds the twin with
   `lean -o` and no abort and reads `built:unsafe_rec`.
2. `plugin_unsafe_rec_imported` comes from #980 with `full=1` and
   `guards=banned:_unsafe_rec`; this PR changes its `comparator_only` to `reject@2` and adds
   `built=built:unsafe_rec,built:compiled_name`.
3. `Built.Facts` gains `shadowed`: the module's compiled names that another module of its
   import closure also compiles (`BuiltScan.shadowedNames`, over every other module's private
   entries and IR). `compiledNameViolations` rejects a compiled name that is not owned or is
   shadowed, and its theorem says so. The design's `owned` rule alone passed a plugin constant
   named like an imported helper (`Mitos.instReprSpan.repr._redArg`), whose C symbol collides
   with core's; the `shadowHelper` fixture and the `ProbeShadow` probe pin it.
4. `Accept` is a `module` and cannot import the non-module reader (`BuiltScan` imports
   `Sandbox` and `CtorIdx`), so `Accept.builtGate` takes the check as a hook
   (`Accept.BuiltCheck`), which `Main.lean` passes as `BuiltScan.check`. `readerPolicy` lives
   in `BuiltScan`. `builtGate` returns the text for gate 2's pass line, which gives the total
   reader time for all modules, not one time per module.
5. `judgedModules` reads the plugin and each model file the judged build wrote an `.olean`
   for; a model file with none is skipped (out-of-scope item 9), and a missing plugin module
   fails the reader, with no judgment.
6. `Sandbox.reader` allows 64 processes, as `Sandbox.worker` does, not 16.
7. `Built.ownerPart` folds name components with `Name.str` and `Name.num`, not `Name.append`,
   which is hygiene-aware: with `++`, a hygienic name such as a `_hyg` helper of `ProbeAttrs`
   became another name and Lean panicked (`unreachable @ extractMainModule`). A `#guard` pins
   `ownerPart n == n` on a hygienic name.
8. The gate now needs a normal user: `Sandbox.spawn` refuses root, and gate 2's reader starts
   through it (#1011; until then the front step of `Sandbox.argv` refused root). CI's runners are
   not root; docs/process.md's Local setup says so.

## Done when
- [x] all `checks` pass locally (hosted CI runs on the PR)
- [x] no `sorry`, no new axioms
- [x] each in-scope function of `threat_model` has its characterizing theorem, proved
- [x] `lake exe mitos-gate cheats` gives the tables' verdicts for the two new cases and the twelve changed ones, and no other case changes
- [x] `Suite.BuiltCheck`'s reader half gives the listed rule ids on every probe, and acme's plugins pass `accept`
- [x] the PR body states the threat model above before its first review
- [x] run-log record written (ops/runs/)
