# tasks/967-mutants-modules.md

phase: n/a (milestone 15, Module system everywhere; issue #967)
goal: `eval/mutants/lakefile.toml` sets `requiresModuleSystem = true`; the package and every Lean file its runner writes into a workspace build with no module-system warning; every check, case, theorem and `expect` line is at least as strong as at c15bc3f8, except the one removal that owner decision 1 settles
statement: none (tooling task)
touches: eval/mutants/lakefile.toml, eval/mutants/Main.lean, eval/mutants/Mutants.lean, eval/mutants/Mutants/*.lean (the 11 files and the new CaseModule.lean), eval/mutants/cases/*/Refute.lean (proof text only, and only under Phase D rule D7), docs/process.md, tasks/P1-006-mutation-testing.md (one note), tasks/967-mutants-modules.md, ops/runs/
must_not_touch: statements.lock, models.lock, core/, gate/, gate-test/, run/, .github/, eval/cheats/, eval/mutants/cases/*/mutant, eval/mutants/lean-toolchain, eval/mutants/lake-manifest.json, the root lakefile.toml, lean-toolchain and lake-manifest.json, plan/, models
checks: build, imports, lock, accept-toy, cheats, `lake --dir eval/mutants build`, `lake --dir eval/mutants exe mitos-mutants --prepare <dir>`, one corpus run in the nightly's form (D4), runlog, pre-pr-check
budget: 10 iterations · 6h wall · tokens not metered. Build budget: one heavy build at a time across all agents, `timeout 900` on each, one corpus run at main and one at the head (D4), and D5-a's runs; no full cheat corpus outside CI.
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

[#967](https://github.com/kitimark/mitos/issues/967), part of
[milestone 15](https://github.com/kitimark/mitos/milestone/15). After #954 the core is on the
module system, and `eval/mutants` no longer sets `allowNonModules`. Two things still warn:

- The package's own 13 Lean files are not modules. `Mutants/Implied.lean` and
  `Mutants/Tokens.lean` import `Mitos.Core.Spec`, so Lake warns for each.
- Each judged run copies `core/`, whose `lakefile.toml` sets `requiresModuleSystem = true`, and
  adds non-module files: `Challenge/Mutant.lean`, `Mitos/Proofs/Holes.lean`,
  `Mitos/Proofs/Refute.lean`, and the case's `Refute.lean` as `Mitos/Proofs/RefuteCase.lean`. The
  probes and generated Challenges that `leanCheck` builds are non-module too.

The case's `Refute.lean` is non-module on purpose. The owner's #954 rule is that a case writes it
whole and holds no `module`, `prelude`, `public`, `meta` or `all`; the lint's `.noModuleWords`
mode and three `cheat_refute_*` cases pin that. Making the written file a module changes what the
refutation run sees, so this row carries a threat model.

Related: [#961](https://github.com/kitimark/mitos/issues/961) (b) (a private `main`), (c) (a
parse probe over Lean's whole header list) and (d). `tasks/P1-006-mutation-testing.md` holds the
runner's design, which this row keeps.

This design is the synthesis of two candidates (Rationale, Synthesis decision). It was grounded
at c15bc3f8 with the toolchain's own `lean`:

- The sketch below type-checks against the c15bc3f8 sources of `Mutants.Edit`, `Manifest`,
  `Challenge`, `Lint`, `CrossCheck`, `Output` and `MitosGate.Imports`, `Lint`, with every theorem
  proved and every #guard true (D0).
- A scratch run of the c15bc3f8 lint and the sketch's `CaseModule.check` over the 74
  `Refute.lean` files of the corpus, and scratch probes of the module system (`P/<name>.lean`,
  rerun by `run-probes.sh` in the same scratch folder), back the claims marked "probe" below.
- Mathlib is not built on the machine the design was written on, so nothing that imports
  `Mitos.Core` was built. Every claim that needs such a build is a Phase D step.
- The scratch folders under `/tmp` (`/tmp/arch967-synth/` for the sketch and the probes,
  `/tmp/own967-13619642/` for threat item 13's token step) are design-time evidence only, and
  nothing keeps them. The builder reruns D0 in its own scratch, and the probes that the types
  field and threat items 4, 6, 12 and 13 rest on, before it relies on them.
- Two open PRs touch the lines this design cites. #976 (#961 (b) and (c)) adds the parse probes
  `meta` and `all`, two `module` sources with a new `readsModule` field, so the 7 parse probes
  become 9, and it adds sentences on `run/`'s public `main` to the docs/process.md paragraph
  this row rewrites. #977 (#961 (d)) rewrites the paragraph before it, so its line numbers move.
  If either merges before the build, the builder keeps what it added: each "7 parse probes"
  below reads 9, the two new probes keep #976's literal sources (parse probes are never built),
  and the new paragraph keeps #976's sentences (Doc lines).

## Design

depth: build. The sketch (below, and in full with proofs in the scratch files named in D0 and
  threat item 13) type-checks at c15bc3f8; the fixtures are named under fixtures.
revisit_when: re-check after #976 and #977 merge, which touch the same lines (Context)
modules:
  - eval/mutants/lakefile.toml: package configuration. Adds the top-level line
    `requiresModuleSystem = true`. 22 -> 23 lines. Copies run/lakefile.toml.
  - eval/mutants/Mutants/CaseModule.lean (new): a case's Refute.lean that the lint passed, as
    the module the refutation run builds. The type CaseModule with a private constructor, the
    pure ofSource (`@[no_expose]`, see types), the IO check, the text, 6 theorems and 6 #guards.
    About 150 lines. Copies the layout of gate/MitosGate/Lint.lean's Context (a private mk, one
    `@[no_expose]` function that builds it) and the defs, theorems, #guards order of
    Mutants/Verdict.lean.
  - eval/mutants/Mutants/Challenge.lean: the reader, and the generated Challenge and solutions
    it writes.
    + pubImportLine, exposeSection, moduleHead, headLines
    + byValue writes moduleLine first, the Impl imports as pubImportLine, and keeps .imp,
      .publicImport, .keep and .publicSection lines verbatim
    + refutationSolution and holesSolution start with moduleHead
    + theorems moduleHead_def, refutation_head, refutationSolution_def, holesSolution_def;
      mem_byValue and mem_refutation restated; refutation_states re-indexed
    + requiredTokens and tokenProblems, the three filters of Tokens.lean's run_cmd as a pure
      function, beside typeWord; the theorem tokenProblems_eq_nil_iff and 4 #guards (threat
      item 13)
    - importLine, plainImport and plainImport's #guard (owner decision 1)
    About 876 -> 935 lines. Copies its own layout.
  - eval/mutants/Mutants/Lint.lean: the lint.
    + render (the `file:l:c: msg` format), lifted out of check so CaseModule.check prints the
      same strings
    + balancedFrom, and the theorems length_nsScopes, walk_balanced and problems_nil_balanced
      (threat item 6), beside walk
    + `@[no_expose]` on read, and on keywordsOf, attributesOf and opensOf if the build asks for
      it, because they use private helpers (gate/MitosGate/Lint.lean:275 is the pattern)
    About 547 -> 600 lines.
  - eval/mutants/Mutants/CrossCheck.lean: the cross-check and its probes.
    + ProbeText (one import and a body), with .plain (today's text, byte for byte), .asModule
      and .moduleLines. Probe holds a ProbeText; Probe.source and Probe.lines derive from it.
    Six #guards get new expected values (+4 lines: the 5-line head replaces the 1 import line).
    About 333 -> 360 lines. Copies its own layout.
  - eval/mutants/Mutants/Output.lean: the parse and output checks and their probes.
    OutProbe holds a ProbeText. The five parse probes built from hiddenVariableSource,
    trailingSource and the CrossCheck sources take them from the .plain of a ProbeText, byte for
    byte today's, and four #guards pin that; modsys and prelude keep their literal sources. readParse first runs tokenProblems on the token
    table of the environment it parses with, and returns `.error` when the list is not empty
    (threat item 13); its parse is unchanged. About 469 -> 495 lines.
  - eval/mutants/Main.lean: the runner's IO shell.
    lintCase returns the CaseModule beside the findings. prepare writes c.text as
    Mitos/Proofs/RefuteCase.lean, and no refutation files for a case whose Refute.lean the lint
    refuses. One run_cmd at the end of the file fails the build unless a constant named exactly
    `main` exists (threat item 12). About 791 -> 805 lines.
  - eval/mutants/Mutants.lean: 11 lines, 11 `import`s -> 14 lines: `module`, a blank line, and
    12 `public import`s (the 11 and Mutants.CaseModule). No section, because it declares
    nothing, like core/Mitos/Core.lean, core/Mitos/Core/Spec.lean and
    core/Mitos/Proofs/Resolver.lean.
  - eval/mutants/Mutants/Tokens.lean: the build-time token check. Its header changes as the
    other files' do, with `meta import Lean.Elab.Command` and `meta import Mutants.Challenge`,
    and its run_cmd throws the list that tokenProblems returns for the module's own token table.
    15 -> about 18 lines.
  - the other 6 files (Edit, Manifest, Verdict, Implied, CommentProbe, Resolution)
    change only their headers: `module`, each `import` as `public import`, a `meta import` of
    each module whose code a #guard or run_cmd in the file runs, and `@[expose] public section`.
    About +3 to +6 lines each. Copies core/Mitos/Impl/Resolve.lean:1-6. The meta imports are
    listed under reuse. An `import all` is added only for an `Init.*` module when the build
    names it for a decide or rfl proof (gate/MitosGate/Lint.lean:5 is the precedent), and the PR
    lists each one. No `import all` names a Mitos, Mutants or MitosGate module.
  A build that outgrows this map reports it as a deviation and does not split silently.
types:
  - structure Mutants.CaseModule where private mk :: imports : List String; body : String.
    `CaseModule.ofSource` is `@[no_expose]`: in an `@[expose] public section` an exposed body
    may not name a private constructor (probe P/PrivCtor.lean), and the same module's proofs
    still unfold it (probe P/PrivCtor2.lean). Another module can build a CaseModule neither
    with ⟨…⟩ nor with {…} (probes P/PrivCtorUse.lean, P/PrivCtorUse2.lean).
  - structure Mutants.CrossCheck.ProbeText where imp : String; body : String
  - Probe and OutProbe: `source : String` is replaced by `text : ProbeText`
  - lintCase : … → ExceptT String IO (List String × Option CaseModule)
  - every signature is in the sketch below
statements: (each proved in the scratch sketch at c15bc3f8; tokenProblems_eq_nil_iff in
  /tmp/own967-13619642/Own/Filters.lean, a module, over a copy of c15bc3f8's typeWord)
  New, Challenge: moduleHead_def, refutation_head, refutationSolution_def, holesSolution_def,
    tokenProblems_eq_nil_iff
  Restated, Challenge: mem_byValue, mem_refutation (an iff on every output line, as before);
    refutation_states (same statement, proof re-indexed); refutation_once and
    refutation_qualifies keep statement and proof
  New, Lint: length_nsScopes, walk_balanced, problems_nil_balanced
  New, CaseModule: mem_moduleNames, moduleNames_length, CaseModule.ofSource_ok_iff,
    CaseModule.ofSource_problems, CaseModule.ofSource_balanced, CaseModule.text_def
reuse:
  - Lint.problems, Lint.problems_eq_nil_iff, Lint.walk, Lint.read, Lint.Source, unchanged
  - Challenge: moduleLine, sectionLines, readChallenge, readLine_modsys, readLine_pub,
    implModules, caseModule, holesName, holesStatement, unqualified_none
  - CrossCheck.misread, unchanged; Output.refutationGen, outProblems and parseEnv, unchanged
  - gate/MitosGate/Lint.lean's private-mk and `@[no_expose]` pattern
  - meta imports, predicted (the build confirms each, and the PR lists the error that forced
    each one):
    - Manifest: Mutants.Edit
    - Challenge: Mutants.Manifest
    - CrossCheck: Mutants.Challenge
    - Output: Mutants.CrossCheck and Mutants.Challenge
    - Verdict: Mutants.Manifest
    - Lint: MitosGate.Imports, MitosGate.Lint and Mutants.Manifest
    - CaseModule: Mutants.Lint and Mutants.Challenge
    - Tokens: Lean.Elab.Command and Mutants.Challenge
    - Main: Lean.Data.Json and Lean.Elab.Command
fixtures:
  - the 83 cases in eval/mutants/cases/, unchanged. 74 hold a Refute.lean: 18 of them are
    rejects=lint, and 56 are written as modules and built (52 expect REFUTED, 2 rejects=refutation,
    2 rejects=holes). The 9 cases without a Refute.lean are all rejects=lint. In all, 27 are
    rejects=lint, 2 rejects=refutation and 2 rejects=holes.
  - the 3 cross-check probes and the 2 output probes, built as modules with the same paths,
    defs, breaks and expect keys
  - the 7 parse probes, unchanged
  - #guards: 173 at c15bc3f8 -> 197 at the head (D1 has the table): -1 (plainImport), +8 in
    Challenge (4 of them tokenProblems'), +2 in Lint, +6 in CaseModule (one of them the stray
    `end`), +4 in CrossCheck, +5 in Output; 10 more get new expected values on the same inputs
    (Touched checks)
threat_model: see "Threat model" below. The closed lists, written before any review.
cut_line: this row ships:
  - the lakefile line;
  - the 13 Lean files of the package as modules;
  - every Lean file the runner writes as a module, through moduleHead or refutation;
  - CaseModule, and the balanced-scope theorems;
  - the `main` pin;
  - the docs/process.md text, the P1-006 note and the run log.
  It ships no new case, no lint rule change, no CI change and no change under core/. If a third
  round looms (CLAUDE.md, Round budget), the split line is: PR A = the lakefile, the 13 headers,
  Mutants.lean and the `main` pin; PR B = moduleHead, the writers, CaseModule, the probes and the
  doc text. A builds alone, because the workspace warning comes from core's lakefile, not from
  this package's.
deferrals:
  - #961 (b) for run/Main.lean stays with #961 and P3-007 (#668). This row pins only
    eval/mutants/Main.lean.
  - #961 (c), a parse probe over Lean's whole header list, stays with #961. This row leaves
    readParse's parse and the parse probes unchanged; readParse only gains the token step
    (threat item 13).
  - #961 (d), the non-module gate files in a lib of their own, stays with #961 and #962.
  - New follow-up issue, filed by the root: Run.ofExit reads every comparator exit 1, a build
    failure included, as REJECTED. So the reason a rejects=refutation case is rejected is pinned
    only by reading its evidence line (D4). A Run outcome that tells a build failure apart would
    pin it by machine. Until it lands, threat item 8 rests on D4's by-hand comparison, and the
    issue says so.
  - The Lake warning in eval/diff, eval/score and examples/acme stays with milestone 15's other
    issues.
owner_decisions:
  1. Remove `plainImport` and its #guard
     (`#guard plainImport "public import Mitos.Core.Spec" == "import Mitos.Core.Spec"`).
     - Rule: kitimark-mode, Rounds: a check that the diff removes blocks as a spec change for the
       user (references/pr-owner.md, step 5).
     - Recommended: remove. Nothing calls the function once the generated Challenge is a module.
       The property it served, that an approved public import reaches the generated Challenge,
       is now a disjunct of mem_refutation (`Line.publicImport x ∈ ls`) and an expected line of
       the module-input #guard on refutation.
     - If the owner says keep: plainImport stays, unused, with its #guard, and the count in D1
       becomes 198.
  The PR also changes docs/process.md, which What stays with the user keeps (Agent rules and
  plans), so the owner merges it. That is a merge rule, not a decision.

### What each file can see, before and after

Lean decides each file's visibility from its own header. A non-module file sees every constant
and every body of its import closure. A module sees the exported view of what it imports: public
declarations, bodies only where they are `@[expose]`, and the public imports of each imported
module but not its private ones. `import all` restores the private view; no file below uses it.

The core gives both views the same thing. At c15bc3f8, each of the 19 core files that declares
anything is `@[expose] public section`. The three umbrellas, `Mitos/Core.lean`,
`Mitos/Core/Spec.lean` and `Mitos/Proofs/Resolver.lean`, declare nothing and have no section. Every
core import is a `public import` (`grep -rn '^import ' core/Mitos core/Challenge` prints nothing),
and no core file holds `private` or `@[no_expose]`. So core and `Mitos/Impl/` look the same before
and after, constant for constant and body for body. Only third-party declarations can leave the
view: Mathlib, Batteries and Init bodies that are not exposed, and the closures of their private
imports.

| File the runner writes | Header today (non-module) | Sees today | Header after (module) | Sees after |
|---|---|---|---|---|
| the generated refutation Challenges, all from `refutation`: `Challenge/Mutant.lean`, `leanCheck`'s `Challenge/MutantsOutput{k}.lean`, and the out probes' `…Gen.lean` | `import` of each `Mitos/Impl/` module, then the approved imports made plain (`plainImport`) | the whole closure | `module`, a `public import` of each `Mitos/Impl/` module, then the approved Challenge's own import lines and `@[expose] public section`, verbatim | all of core and Impl, plus Mathlib's public-import closure with its exposed bodies |
| `Mitos/Proofs/RefuteCase.lean` (the case's `Refute.lean`) | the case's header, as the case wrote it | the whole closure of the case's imports | `module`, one `public import` for each name the lint read from the case's header, in order, then `@[expose] public section` and the case's text after its header, unchanged | the exported view of exactly those modules |
| `Mitos/Proofs/Refute.lean` (the generated solution) | `import Mitos.Proofs.RefuteCase` | the whole closure | `module`, `public import Mitos.Proofs.RefuteCase`, `@[expose] public section`, then the same `Mitos.Refute.holes` theorem | every declaration of the case (all public) and the exported view of the case's imports |
| `Mitos/Proofs/Holes.lean` (the holes run's solution) | `import` of each `Mitos/Impl/` module | the whole closure | `module`, a `public import` of each, `@[expose] public section` | the exported view of each |
| the cross-check probes (3) and the output probes (2) | `import Mitos.Core.Spec` or `import Mitos.Core` | the whole closure | `module`, `public import` of the same module, `@[expose] public section`, each line below unchanged | the exported view of the same module |

- In every row, what a file sees after is a subset of what it saw before. A module never sees
  more of its imports than a non-module does, and the runner writes no `all` and no `meta`.
- Scopes a case opens inside the runner's section keep it public and exposed: Lean's `addScope`
  copies `isPublic` and the attributes of the enclosing scope
  (`src/lean/Lean/Elab/BuiltinCommand.lean:45-57` of the toolchain; probe P/NestCase.lean). Only
  an `end` that pops the runner's section takes that away (threat item 6).
- The case's own text does not change. `Refute.lean` keeps plain `import`s and no module words.
  The lint's `.noModuleWords` rule and the three `cheat_refute_*` cases stay as they are.
- These readers load at the `.private` level, which is `importModules`'s default
  (`src/lean/Lean/Environment.lean:2808-2810`), so they read every body whatever its
  annotations, and this row does not change what they read:
  - the comparator's exporter (`src/lean/LeanExport.lean:16` calls `importModules imports {}`);
  - `Main.withImport`, which the cross-check and the output check read with;
  - `Output.parseEnv`.
- A `where` helper of a probe's hole stays public in a module (`Mitos.Impl.f.g`, probe
  P/WhereProbe.lean), so the value probe's `("unread", "Mitos.Impl.f.g")` key still names it.
- The parse probes are never written to disk or built (`leanCheck` parses them in process), so
  they keep their non-module sources byte for byte.
- The package's own files become modules too. `Mutants/Tokens.lean`'s run_cmd then reads a
  module's token table, which is not the table of the environment the parse check reads:
  `Output.parseEnv` loads at `.private`. In the design-time scratch, with `Lean.Elab.Command` as
  the import, `datespec(` is only in the parse environment's table, and 45 tokens are only in the
  module's (`/tmp/own967-13619642/run.sh`; the attack pass saw the same `datespec(` difference).
  So `readParse` checks the table of the environment it parses with (threat item 13), and
  Tokens.lean keeps its own check beside it.

### Threat model

These are the closed lists the PR body states before its first review (kitimark-mode, Rounds).
"Stopped by" names the theorem, case or check that refuses each item.

**In scope**

1. **The generated refutation Challenge states something else, or is not a module.** It might
   negate another statement, drop a theorem, add a line, or lack `module`, so that Lake warns or
   Lean reads it differently.
   - Stopped by `mem_refutation` (an iff on every line), `refutation_head` (`module` first, then
     exactly the Impl imports), `refutation_states`, `refutation_once` and `refutation_qualifies`.
   - Also stopped by the output check, which reads the generated Challenges as Lean built them
     (`outProblems_nil`, with the out probes B1 and Exit), in every `--prepare` and every run.
2. **The generated Challenge's theorems turn private, or its imports change.** In a module, a
   declaration outside a public section is private, and its name is mangled.
   - Stopped by the output check: `missing` for a mangled name, `imports` for a changed list.
   - Stopped by `mem_refutation`, which keeps every `.publicSection` line.
3. **The runner writes a case with imports other than those the lint read, or with a changed
   body.**
   - Stopped by `CaseModule.ofSource_ok_iff`: the imports are `moduleNames s`, and the body is
     the source after `s.header`. `mem_moduleNames` states each name; `moduleNames_length` says
     none is dropped.
   - Stopped by `CaseModule.text_def`, `moduleHead_def` and the CaseModule #guards.
4. **The runner writes a case that the lint has not passed.**
   - Stopped by `CaseModule`'s private constructor: only `ofSource` builds one (another module
     cannot, probes P/PrivCtorUse*.lean), and `ofSource_ok_iff` requires
     `Lint.problems (.refute holes) .noModuleWords s = []`. `ofSource_problems` says a refused
     text gives exactly the lint's problems.
   - `Main.prepare` writes a `CaseModule`'s `text` as `Mitos/Proofs/RefuteCase.lean`. That is the
     code's convention, not a type: `Prepared.refutation` holds raw path and text pairs
     (Main.lean:346-351, read at 440), and `prepare` and `writeWorkspaces` are unproved IO. The D5
     mutant that writes the raw `Refute.lean` text in its place turns D2 and D4 red.
5. **The case's own text holds a module word** (`module`, `prelude`, `public`, `meta` or `all`).
   - Stopped by the unchanged lint (`problems_eq_nil_iff`: `s.keywords = []` under
     `.noModuleWords`).
   - Stopped by the cases `cheat_refute_module`, `cheat_refute_module_import` and
     `cheat_refute_prelude`, unchanged.
6. **The case's text closes the runner's `@[expose] public section` with an `end` of its own,
   so that its later declarations turn private.** A bare `end` at the case's top level pops the
   runner's anonymous section with no error (`elabEnd`, `BuiltinCommand.lean:241-269`), and every
   declaration after it is private to the module: probe P/EndCase.lean declares `P.after` after
   such an `end`, and P/Use.lean, which imports it, fails with "Unknown identifier `P.after`".
   Each consequence found so far fails closed (a private theorem or hole is missing to the
   comparator), but it is the only way for a case's text to undo the runner's own section. A
   case's own `private` declaration is unchanged from main: it was private in the non-module
   file too, and this row changes no lint rule.
   - Stopped by `Lint.problems_nil_balanced`: a text the lint passes, of any kind and under any
     allowance, satisfies `balancedFrom 0 (s.scopes.map (·.2.2))`. `balancedFrom` counts open
     scopes as Lean does: `namespace A.B` and `section A.B` push one per component, a bare
     `section` one, and `end` pops one or one per component of its name; it is `false` when an
     `end` would pop a scope the text did not open. `Lint.walk_balanced` is the lemma behind it.
   - Stopped by `CaseModule.ofSource_balanced`: every CaseModule's source is balanced.
   - Fixtures: the CaseModule #guard that refuses a stray `end` at its own position, the two
     `balancedFrom` #guards, and the existing `walk` #guard that pins `.unbalanced`. The scratch
     run of c15bc3f8's real lint on a stray `end` printed
     `Refute.lean:5:1: \`end\` closes more scopes than are open`.
   - An `end` whose name does not match the scope it closes is refused by Lean before it pops
     (out of scope below).
7. **The case gains visibility it does not have today.**
   - The runner adds to the case only what `moduleHead_def` states: `module`, a `public import`
     of each name the lint read, and `@[expose] public section`. It adds no `all` and no `meta`.
     That view is a subset of today's (the visibility table).
   - `cheat_refute_module` still pins `all` at the lint.
8. **A `rejects=refutation` case is rejected for the wrong reason**, such as a build failure that
   a line the wrapper adds causes. `Run.ofExit` reads both as REJECTED.
   - Stopped by item 3's theorems.
   - Stopped by D4: the evidence lines of `cheat_own_hole`
     (`Const does not match … 'Mitos.Impl.resolve'`) and `cheat_namespace_shadow` (the statement
     mismatch) must be main's.
   - D4's comparison is by hand: no run compares a case's evidence line with main's. So this
     item rests on the builder's D4 until the `Run.ofExit` follow-up (deferrals) pins the reason
     by machine; that issue names this item.
9. **A non-public hole passes the hole run now that `Holes.lean` is a module.**
   - Stopped by `cheat_private_hole` and `cheat_hide_gap` (`rejects=holes`), unchanged.
   - Stopped by `holeCore_spec` and `holeCore_impl`, unchanged.
   - Stopped by `holesSolution_def` and the `holesSolution` #guards. `Holes.lean` declares
     nothing and only imports.
10. **The implementation imports or reads the case's module.** `RefuteCase` is now a module, so
    the barrier "a module cannot import a non-module" is gone. That barrier was never the counted
    defense.
    - Stopped by the implementation lint: `Kind.impl` imports exclude `Mitos.Proofs`, and
      `include_str` is banned. The cases are `cheat_impl_imports_case`, `cheat_include_str` and
      `cheat_include_str_first`, unchanged.
    - Stopped by the hole run, whose workspace holds no file of the case (`holeCore_spec`).
11. **A probe goes blind.** A rewritten probe could stop showing the misread it was made for, or
    its line numbers could stop matching its source.
    - Stopped by `probes.all (readChallenge p.source != some p.lines)` and its out-probe twin,
      unchanged.
    - Stopped by the unchanged paths, defs, breaks and expect keys.
    - Stopped by the new line-count #guards (over every probe of the two finite lists) and the
      head-reading #guards.
    - Stopped by `leanCheck`, which requires every probe to be caught in every run.
12. **The runner binary's `main` becomes private.** It is private in a module outside a public
    section, and the binary would then link another `main`. #961 (b) saw such a binary behave
    as `lean4export` and exit 0. CI's `mutants_prepare` forwards only the exit status
    (`.github/scripts/ci-lane.sh:66-78`), so it would stay green.
    - Stopped by the `run_cmd` pin at the end of `Main.lean`: probe P/MainPub2.lean builds, and
      P/MainPriv2.lean, the same file with `private def main`, fails with the pin's message.
13. **The token check stops covering a token of the table that the parse check reads.** As a
    module, `Mutants/Tokens.lean` reads another token table than the environment that
    `Output.parseEnv` loads at `.private` for the parse check (the visibility section).
    - Stopped by `Output.readParse`, which runs `tokenProblems` on `Parser.getTokenTable env`
      before it parses, with the same `env`. So the table checked is the table the approved
      Challenge and the 7 parse probes are parsed with, in every `--prepare` and every run. A
      problem stops the run as "Lean's parser stops: …" (exit 2). readParse has no other
      environment to read.
    - Stopped by `tokenProblems_eq_nil_iff`: the list is empty exactly when the table holds the
      six tokens the reader needs (`def`, `:=`, `where`, `|`, `→`, `Type`), no token holds
      whitespace, and no token but `→` is a `typeWord`. Main's run_cmd checked the same three
      things.
    - Tokens.lean's run_cmd keeps the three filters, through `tokenProblems`, on its own table.
    - D6 compares the tables at main and at the head. The design-time scratch
      (`/tmp/own967-13619642/`) type-checks `tokenProblems` and its theorem and #guards in a
      module, Tokens.lean's run_cmd as a module, the step's code in a module with Output.lean's
      imports, and the step on c15bc3f8's `parseEnv` and `readParse`: the 7 parse probes read the
      same with the step as without.
14. **A `#guard`, theorem, case or `expect` line is lost in the conversion.**
    - Stopped by D1, which compares the counts file by file with main.
    - The one removal is owner decision 1. `eval/mutants/cases/*/mutant` is in must_not_touch.

**Out of scope**

- Lean's module system (import levels, the exported view, `@[expose]`, scopes), the kernel, Lake,
  the comparator and its exporter. They are trusted, as they are for the gate.
- A refutation that elaborated as a non-module and fails as a module: it uses a third-party body
  that is not exposed, a lemma that only a private import of Mathlib brings in, a `private`
  helper inside an exposed definition (probe P/ExpPriv.lean), or a term-mode `:= rfl` theorem
  through a definition that is not exposed. It fails closed: REJECTED, NOT REFUTED fails the run.
  D7 shows whether any case does it at c15bc3f8 and says how it is fixed.
- A case that imports a non-module file of an allowed library root. The build fails, so it fails
  closed.
- An `end` whose name does not match the scope it closes, such as `end Foo` inside
  `namespace Bar`. Lean's `elabEnd` throws before it pops a scope, so the build fails closed.
  `balancedFrom` counts scopes, not names.
- Comments in a case's header. The runner drops them with the header. A comment means nothing to
  Lean.
- The lint's own parse (with `Init`'s syntax alone) and its rule lists, `Lint.read`'s reading of
  `namespace`, `section` and `end` into `scopes` included. This row does not change them (P1-006
  round 3, #954). Every `--prepare` runs the 67 `Refute.lean` files that the lint passes through
  them, many with `namespace … end …`.
- `Lint.render` and the strings of a finding. A non-empty list refuses whatever its strings say.
  The scratch run printed the same strings as c15bc3f8's `Lint.check` for all 74 files.
- `Run.ofExit` mapping a build failure to REJECTED. That is pre-existing, and the deferral above
  covers it.
- A CI step that fails on Lake's module-system warning. #954 round 2 removed `--wfail` at the
  owner's request, and a CI gate would be a `.github/` change, which is the user's. Every file the
  runner writes gets its head from `moduleHead` or `refutation`, and items 1 to 4 pin both.
- Lake's warning in other packages (`eval/diff`, `eval/score`, `examples/acme`). Milestone 15
  covers them.
- Whether the table of `Output.parseEnv`, at `.private`, equals the table Lean builds the
  approved Challenge with, as a module. `parseEnv`, its level and the approved Challenge's
  header are main's, and this row changes none of them. The cross-check compares the reader with
  what Lean built, whatever table Lean used.

**Compiled code**

- The theorems read the kernel definitions of `moduleHead`, `byValue`, `refutation`,
  `refutationSolution`, `holesSolution`, `tokenProblems`, `balancedFrom`, `walk`, `ofSource`,
  `moduleNames` and `text`. None of them has `implemented_by`, `extern`, `init`,
  `builtin_init`, `csimp`, or a `partial` or `unsafe` body, so the compiled code is the kernel definition. `@[no_expose]`
  changes what an importer sees, not what is compiled.
- The unproved code stays unproved IO, as at c15bc3f8:
  - `CaseModule.check`, `Lint.read` and the lint's `partial` walkers;
  - `lintCase`, `prepare`, `writeWorkspaces`, `leanCheck` and `judge`;
  - `readParse`, whose new first step reads the token table and calls the proved
    `tokenProblems`;
  - `withImportUnsafe`, behind `@[implemented_by]`.
  The output check and the corpus run (D4) cover them by running them.
- The new `run_cmd` in `Main.lean`, and the one in `Tokens.lean`, run at build time. They only
  read the environment and throw, and they add nothing to it.
- The unchanged lint still refuses each such source in a case's text: `#` commands, attributes
  (`implemented_by`, `extern`, `init`, `csimp`) and the banned tokens.

### Touched checks, each at least as strong

| Check | Change | As strong because |
|---|---|---|
| `mem_byValue`, `mem_refutation` | restated with `x = moduleLine`, `pubImportLine`, and verbatim `.publicImport` and `.publicSection` | still an iff that names every output line; the changed disjuncts follow the changed function one for one |
| `refutation_states` | proof re-indexed, statement unchanged | the same statement |
| `refutation_once`, `refutation_qualifies` | none | — |
| `#guard holesSolution …`, `#guard refutationSolution …` | expected text starts with the module head | same input; the full text is still pinned, and `holesSolution_def` and `refutationSolution_def` state it for every input |
| `#guard … refutation ["Mitos.Impl.F"] … ["u"]` and its module-input twin | the expected list starts `"module"`, `"public import Mitos.Impl.F"`, and keeps the input's `public import …` and `@[expose] public section` | same input; the full list is still pinned |
| every #guard that expects `none` from `refutation` or `readChallenge` | none | inputs, outputs and reasons unchanged; `refutation` adds no error |
| `#guard plainImport …` | removed | owner decision 1 |
| `walk`'s `.unbalanced` #guard | none | now backed by `walk_balanced` and `problems_nil_balanced` for every Source |
| CrossCheck: `expected (probes.head!.lines)`, `problems … [holeDecl 3 …]`, the three `caught` #guards | line numbers +4 (3 → 7, 5 → 9) | the same claims about the same probe text, with the 5-line head above it in place of the 1 import line |
| CrossCheck: `probes[2]!.lines == …` | `headLines "Mitos.Core" ++ [.keep "", .hole valueLine, .keep ""]` | the same body lines; the head is read as the reader reads it, and a #guard pins that |
| CrossCheck: the `decoySource`/`reverseSource` `[4]?` #guards and the plain value-source `none` #guard | unchanged; each gets a twin on the built probe (`[8]?`, `none`) | they pin the parse probes' text, and the twins pin the built probes |
| CrossCheck probes' and out probes' paths, defs, breaks and `expect` keys | unchanged | the same misreads must be caught in every run |
| parse probes (7) and their #guards | unchanged; four new #guards pin four sources byte for byte | — |
| `Output` #guard on `refutationGen … (misread hiddenVariableSource)` | none | `refutation` still accepts a non-module input; the output then starts with `module` |
| lint rules, `Allowed`, `noModuleWords`, `problems_eq_nil_iff`, every other Lint #guard | none | — |
| the 83 cases and their manifests | none | must_not_touch; a proof rewrite under D7 keeps the mutant and `breaks=` |
| `holeCore_spec`, `holeCore_impl` | none | the hole run's core is unchanged; only its solution text changes |
| `Tokens.lean` run_cmd | the same three filters, through `tokenProblems`, on the module's own token table | `tokenProblems_eq_nil_iff` states the three filters; a twin of the check now runs in `readParse` on the parse check's own table (next row) |
| `Output.readParse` | first runs `tokenProblems` on the token table of the environment it parses with | it adds a refusal and changes no parse; the 7 parse probes read the same with it (design-time scratch), and D6 shows that every token only main's Tokens.lean table holds passes the filters |

### Phase D

The builder records each result and its time in the PR body, and a one-line summary of them in
its run-log record's `note` (Doc lines, below). A number from one run says so.
`<p>` is a scratch prefix unique to the builder (CLAUDE.md, Working rules). The Lake warnings are
`<file>: missing \`module\` header as required by the \`requiresModuleSystem\` option` and
`<file>: imports \`<m>\` from package \`<pkg>\`, which is designed for use with the module system;
consider adding \`module\` to the start of this file` (`src/lean/lake/Lake/Build/Module.lean:453-458`
of the toolchain), so `W` below is the pattern
`'missing .module. header|designed for use with the module system'`.

- **D0. The sketch type-checks.** Done at design time against c15bc3f8, with the toolchain's
  `lean` on the c15bc3f8 sources of the modules it imports, compiled in dependency order into
  `/tmp/arch967-synth/out`:

  ```
  $ cd /tmp/arch967-synth && LEAN_PATH=/tmp/arch967-synth/out lean Sketch.lean; echo "exit=$?"
  exit=0
  ```

  No error and no warning: 16 theorems, all proved, and every #guard true. That run is
  design-time evidence only (Context): the builder reruns it in its own scratch at the start,
  and its first build re-checks the real files.
- **D1. The package builds without the warning, and nothing is lost.**

  ```
  timeout 900 lake --dir eval/mutants build 2>&1 | tee /tmp/<p>-build.log
  grep -cE 'missing .module. header|designed for use with the module system' /tmp/<p>-build.log
  for f in eval/mutants/Main.lean eval/mutants/Mutants.lean eval/mutants/Mutants/*.lean; do
    echo "$f $(grep -c '^#guard' "$f") $(grep -cE '^(private )?theorem' "$f")"; done
  git diff -U0 c15bc3f8 -- eval/mutants | grep -E '^[-+](#guard|(private |protected )?(theorem|lemma))'
  ```

  The build exits 0, and the grep prints 0 at the head (at c15bc3f8 it prints at least 2, for
  `Implied.lean` and `Tokens.lean`). The counts, `#guard` and `theorem`, main → head:

  | File | `#guard` | `theorem` |
  |---|---|---|
  | Main.lean | 23 → 23 | 3 → 3 |
  | Mutants/Challenge.lean | 56 → 63 | 29 → 34 |
  | Mutants/CrossCheck.lean | 17 → 21 | 5 → 5 |
  | Mutants/Lint.lean | 26 → 28 | 10 → 13 |
  | Mutants/Manifest.lean | 19 → 19 | 6 → 6 |
  | Mutants/Output.lean | 18 → 23 | 5 → 5 |
  | Mutants/Verdict.lean | 14 → 14 | 18 → 18 |
  | Mutants/CaseModule.lean | new, 6 | new, 6 |
  | the other 5 and Mutants.lean | 0 → 0 | 19 → 19 |
  | total | 173 → 197 | 95 → 109 |

  Any other difference, such as a helper lemma a proof needs, is named in the PR body. So is each
  `-` line that the `git diff` grep prints, a removed or changed `#guard` or theorem line, with
  the `+` line that replaces it or the reason it goes (owner decision 1 for `plainImport`).
- **D2. `--prepare` agrees with main.**

  ```
  timeout 900 lake --dir eval/mutants exe mitos-mutants --prepare /tmp/<p>-prep; echo "exit=$?"
  ls -d /tmp/<p>-prep/*/ | grep -vc '\.holes/$'
  head -qn1 /tmp/<p>-prep/*/Mitos/Proofs/RefuteCase.lean /tmp/<p>-prep/*/Challenge/Mutant.lean \
    /tmp/<p>-prep/*/Mitos/Proofs/Refute.lean /tmp/<p>-prep/*.holes/Mitos/Proofs/Holes.lean | sort | uniq -c
  ```

  Exit 0. The three summary lines carry main's numbers (run the same command at c15bc3f8 first):
  the declarations and 3 probes, the commands and 7 probes, the generated Challenges and 2 probes.
  27 lines say "refused by the lint, as its manifest says". 56 case directories are written, each
  with the four files, and every one of the 224 first lines is `module`.
- **D3. The written modules build without the warning.** In the D2 directory, one workspace at a
  time: `edges_duplicated` (`lake build Challenge.Mutant Mitos.Proofs.Refute`), `cheat_own_hole`
  (the same two modules) and `edges_duplicated.holes` (`lake build Mitos.Proofs.Holes`). Each
  build log, and `<repo root>/.lake/mutants/challenge.log` from D2 (the log of `leanCheck`'s
  builds, Main.lean:695 and 716), gives 0 for
  `grep -cE W`. On main, `challenge.log` gives more than 0.
- **D4. The corpus run agrees with main, case by case.** The nightly's form, once at c15bc3f8 and
  once at the head:

  ```
  lake --dir eval/mutants exe mitos-mutants --paranoid | tee /tmp/<p>-mutants.txt
  ```

  The last line of both is `mutants: all 83 cases as expected, R refuted, G known gap(s), C
  cheat case(s) rejected (Ts)`, with the same R, G and C; it ends with the run's time in
  seconds (Main.lean:787). From the manifests at c15bc3f8, R = 52, G = 0 and C = 31.
  The RESULT column matches main's case by case (D7). The evidence lines of `cheat_own_hole`,
  `cheat_namespace_shadow`, `cheat_private_hole` and `cheat_hide_gap` are main's. The time is one
  run.
- **D5. Pin mutants.** Each one-line mutant must turn something red, and the PR body names what:
  - **D5-a, `@[expose]`.** Set `exposeSection := "public section"`, and change the literal in
    `moduleHead_def` and the head #guards with it, so only the runs can catch it. Rebuild, run
    D2, then run `mitos-mutants bound_edges_dropped dangling_binding_hides_unresolved
    impact_binding_repo_affected cheat_own_hole cheat_namespace_shadow cheat_hide_gap` (the 6
    built cases whose `Refute.lean` uses `rfl`). If none of them flips, run the whole corpus once.
    - Predicted: nothing flips. The comparator's exporter and `withImport` load at `.private`
      (see the visibility table), so they read bodies with or without `@[expose]`. Tactic proofs
      build without it: `by decide`, `by rfl`, `by simp` and `rfl` as an argument (probes
      P/TacRfl.lean, P/ByRfl.lean, P/StmtDecide.lean). Only a term-mode `:= rfl` theorem
      through a definition of the same module fails (P/NoExpRfl.lean fails, P/ExpRfl.lean
      builds), and the only two cases with one, `cheat_namespace_scoped` and
      `cheat_open_scoped`, are refused by the lint first.
    - Rule: if a case or a check flips, `@[expose]` stays, and the PR body names it as the pin.
      If nothing flips, the PR body says so, and `@[expose]` stays on the justification in the
      Rationale (Tradeoffs accepted): a case's text keeps the meaning it has as a non-module
      file for its own definitions, and every module the runner writes has the approved
      Challenge's head form.
  - `moduleHead` writes `import` for `public import`: the head #guards and `moduleHead_def`.
  - `ofSource` prepends `Mitos.Impl.Resolve` to the imports: `ofSource_ok_iff` and the
    CaseModule #guard.
  - `ofSource` skips the `problems` test: `ofSource_ok_iff` and the keyword #guard.
  - `walk`'s `.close` branch never reports `.unbalanced`: `walk_balanced`, the stray-`end`
    #guard and the existing `walk` #guard.
  - `Kind.foundOk .unbalanced` returns `true`: `problems_nil_balanced` and the stray-`end` #guard.
  - `byValue` drops `moduleLine ::`: `refutation_head` and the output #guards.
  - `byValue` maps `.publicSection _ => none`: `mem_byValue`, the module-input #guard, and the
    output check's `missing` in D2.
  - `def main` becomes `private def main`: the `run_cmd`.
  - a cross-check probe's `source` drops its head while its `lines` keep it: the line-count
    #guard.
  - `prepare` writes the raw `Refute.lean` text in place of `c.text`: D2's first-line count (56
    of the 224 first lines are not `module`) and D4 (every written case's refutation build
    fails, because `Mitos/Proofs/Refute.lean`, a module, cannot import the non-module
    `RefuteCase`, so the 52 REFUTED cases are rejected). CI's `--prepare` does not build the
    workspaces, so only D2 by hand and the nightly's corpus run see it (threat item 4).
  - `tokenProblems` drops its whitespace filter: `tokenProblems_eq_nil_iff` and the whitespace
    #guard.
- **D6. The token tables.** One-off scratch files, not committed, at main and at the head:
  - the token table of `Output.parseEnv` of the approved Challenge's imports, the one
    `readParse` checks: its size is the same at both, since `parseEnv` and the approved
    Challenge do not change, and D2's exit 0 at the head shows `tokenProblems` found nothing in
    it;
  - `Tokens.lean`'s table: its size at both, and every token only main's table holds passes the
    same three filters.
  The design-time form of both, with `Lean.Elab.Command` as the import, is
  `/tmp/own967-13619642/run.sh`.
- **D7. Per-case outcomes, and the only fix allowed.** For each of the 74 cases with a
  `Refute.lean`, the head's RESULT in D4 equals main's:
  - the 18 that are `rejects=lint` are refused with main's finding lines (the scratch run showed
    the same strings for all 74, and the same 7 refused for their `Refute.lean`:
    `cheat_namespace_scoped`, `cheat_native_decide`, `cheat_open_scoped`, `cheat_refute_macro`,
    `cheat_refute_module`, `cheat_refute_module_import`, `cheat_refute_prelude`);
  - of the 56 written as modules, 52 are REFUTED, `cheat_own_hole` and `cheat_namespace_shadow`
    are rejected at refutation, and `cheat_private_hole` and `cheat_hide_gap` at holes.

  A written case whose outcome moved is fixed only by rewriting its proof in `Refute.lean`, with
  the same `mutant` file and the same `breaks=`. It is never fixed by `import all`, a `meta`
  import, a module word in the case, a change to `moduleHead`, or a change to `noModuleWords`.
  The PR body lists each rewritten case and the reason. If no rewrite works, the builder stops
  and reports to the root: a case that loses its `breaks=` claim is a weakened case, which is the
  user's call (kitimark-mode, Rounds).

### Doc lines this row makes wrong, and their new text

**`docs/process.md` lines 187–192.** They say Lake warns "in … `eval/mutants` … and the
workspaces of the mutants' judged runs". After this row that is wrong. New text:

> `core/lakefile.toml`, `run/lakefile.toml` and `eval/mutants/lakefile.toml` set
> `requiresModuleSystem = true`. All Lean files of `run/`, and the `Mutants` library and
> `Main.lean` of `eval/mutants/`, are modules. The `Refute.lean` files under
> `eval/mutants/cases/` are not: each is a case's own text, with plain imports and no module
> word, and the runner writes it as a module. Every other Lean file the runner writes into a
> workspace is a module too: the generated Challenges and solutions, and the probes it builds. So
> none of these builds logs a warning. Lake warns at each non-module file that imports a core
> module: in `eval/diff`, `eval/score` and `examples/acme`. No package sets `allowNonModules` to
> hide the warning, and the schema of `.github/scripts/run-boundary.sh` bars it, and any value of
> `requiresModuleSystem` but `true`, from `run/lakefile.toml`.

The milestone sentence after it stays. If #976 has merged first, its sentences on `run/`'s
public `main` stay too, after the sentence on `run-boundary.sh`'s schema.

**`tasks/P1-006-mutation-testing.md`.** Line 104 ("The generated solution module
`Mitos.Proofs.Refute` imports it and nothing else") and line 164 ("plain `import`s, no `module`
or `prelude`", of the case's text) stay true. Under its Design header, next to #954's note, one
note: "#967 writes every runner-written Lean file as a module, a case's `Refute.lean` included
(the runner adds the head; the case's text keeps no module word). The design is in
`tasks/967-mutants-modules.md`." The case table gets no row, because no case is added.

**`ops/runs/<YYYY-MM-DD>/967-builder-<n>.json`.** One record file per round of the PR, `<n>`
its attempt number, in `ops/runs/README.md`'s format: one line, the README's fields, in the
folder of the day it is written (`ops/runs/` holds only `README.md`, the frozen day files and
those folders; gate/MitosGate/RunLog.lean:733-749). D1 to D7's results and times go in the PR
body, and the record's `note` holds a one-line summary of them.

### Sketch

The new and changed declarations, by the file they go in. In the scratch sketch they live in
`Mutants.Sketch` so they do not clash with c15bc3f8's; in the PR they take the names shown. The
graft's three proofs are given in full, because they are new logic; every other proof follows the
c15bc3f8 proof of the same or the neighbouring theorem. Where a statement leaves out its implicit
binders, they are those of the c15bc3f8 theorem it restates or sits beside.

```lean
-- Mutants/Challenge.lean
def pubImportLine (m : String) : String := s!"public import {m}"
def exposeSection : String := "@[expose] public section"
def moduleHead (imports : List String) : String :=
  s!"{moduleLine}\n\n" ++ String.join (imports.map (pubImportLine · ++ "\n")) ++ s!"\n{exposeSection}\n"
theorem moduleHead_def (ms : List String) :
    moduleHead ms = "module\n\n" ++ String.join (ms.map (pubImportLine · ++ "\n")) ++
      "\n@[expose] public section\n" := rfl
def headLines (m : String) : List Line :=
  [.moduleHeader moduleLine, .keep "", .publicImport (pubImportLine m), .keep "",
    .publicSection exposeSection]
def byValue (impls : List String) (thm : String → String → String → Option String)
    (ls : List Line) (extra : List String) : List String :=
  moduleLine :: impls.map pubImportLine ++
    ls.filterMap (fun
      | .imp t | .publicImport t | .keep t | .publicSection t => some t
      | .hole _ | .moduleHeader _ => none
      | .thm n s t => thm n s t) ++
    extra
theorem mem_byValue : x ∈ byValue impls thm ls extra ↔
    x = moduleLine ∨ (∃ m ∈ impls, x = pubImportLine m) ∨ Line.imp x ∈ ls ∨
      Line.publicImport x ∈ ls ∨ Line.keep x ∈ ls ∨ Line.publicSection x ∈ ls ∨
      (∃ n s t, Line.thm n s t ∈ ls ∧ thm n s t = some x) ∨ x ∈ extra
-- refutation: the c15bc3f8 definition and errors, over the new byValue
theorem refutation_head (h : refutation impls defs ls names = .ok out) :
    ∃ rest, out = moduleLine :: impls.map pubImportLine ++ rest
theorem mem_refutation (h : refutation impls defs ls names = .ok out) (x : String) :
    x ∈ out ↔ (x = moduleLine ∨ (∃ m ∈ impls, x = pubImportLine m) ∨ Line.imp x ∈ ls ∨
      Line.publicImport x ∈ ls ∨ Line.keep x ∈ ls ∨ Line.publicSection x ∈ ls ∨
      (∃ n ∈ names, ∃ s t q, Line.thm n s t ∈ ls ∧ qualify s = some q ∧ x = negated n q) ∨
      x ∈ holesHole defs)
def refutationSolution (defs : List String) : String :=
  moduleHead [caseModule] ++
    if defs.isEmpty then "" else s!"\ntheorem _root_.{holesName} : {holesStatement defs} := _root_.rfl\n"
def holesSolution (paths : List String) : String := moduleHead (implModules paths)
theorem refutationSolution_def (defs : List String) : refutationSolution defs = moduleHead [caseModule] ++
    if defs.isEmpty then "" else s!"\ntheorem _root_.{holesName} : {holesStatement defs} := _root_.rfl\n" := rfl
theorem holesSolution_def (paths : List String) : holesSolution paths = moduleHead (implModules paths) := rfl
-- beside typeWord; type-checked with its theorem and #guards in /tmp/own967-13619642/Own/Filters.lean
def requiredTokens : List String := ["def", ":=", "where", "|", "→", "Type"]
def spacedTokens (tks : List String) : List String := tks.filter (·.any Char.isWhitespace)
def wordTokens (tks : List String) : List String := tks.filter fun t => t != "→" && typeWord t
def tokenProblems (tks : List String) : List String :=
  (requiredTokens.filter (!tks.contains ·)).map (s!"the token table has no `{·}`") ++
    (if (spacedTokens tks).isEmpty then [] else
      [s!"tokens that hold whitespace: {spacedTokens tks}"]) ++
    (if (wordTokens tks).isEmpty then [] else
      [s!"tokens that a definition hole line may hold as a word: {wordTokens tks}"])
theorem tokenProblems_eq_nil_iff {tks : List String} : tokenProblems tks = [] ↔
    (∀ t ∈ requiredTokens, t ∈ tks) ∧ (∀ t ∈ tks, t.any Char.isWhitespace = false) ∧
      (∀ t ∈ tks, t ≠ "→" → typeWord t = false) := by
  simp [tokenProblems, spacedTokens, wordTokens]
#guard tokenProblems requiredTokens == []
#guard tokenProblems (requiredTokens.erase "where") == ["the token table has no `where`"]
#guard tokenProblems (requiredTokens ++ ["a b"]) == ["tokens that hold whitespace: [a b]"]
#guard tokenProblems (requiredTokens ++ ["List", "Mitos.X", "datespec("]) ==
  ["tokens that a definition hole line may hold as a word: [List, Mitos.X]"]

-- Mutants/Lint.lean
def render (file : String) (ps : List (Pos × String)) : List String :=
  ps.map fun ((l, c), msg) => s!"{file}:{l}:{c}: {msg}"
-- check env k a file src := return render file (problems k a (← read env src))

def balancedFrom : Nat → List Scoped → Bool
  | _, [] => true
  | d, .ns (some n) :: cs => balancedFrom (d + n.length) cs
  | d, .sec (some n) :: cs => balancedFrom (d + max 1 n.length) cs
  | d, .close (some n) :: cs => decide (max 1 n.length ≤ d) && balancedFrom (d - max 1 n.length) cs
  | d, .decl _ :: cs => balancedFrom d cs
  | _, .ns none :: _ => false
  | _, .sec none :: _ => false
  | _, .close none :: _ => false

theorem length_nsScopes (cur n : List String) : (nsScopes cur n).length = n.length := by
  simp [nsScopes]

theorem walk_balanced : ∀ {st : List (List String)} {cs : List (Pos × String × Scoped)},
    (∀ f ∈ walk st cs, f.2.2 ≠ .unbalanced ∧ f.2.2 ≠ .unreadable) →
      balancedFrom st.length (cs.map (·.2.2)) = true
  | _, [], _ => by simp [balancedFrom]
  | st, (p, t, c) :: cs, h => by
    cases c with
    | ns n =>
      cases n with
      | none => exact absurd rfl (h (p, t, .unreadable) (by simp [walk])).2
      | some n =>
        have ih := walk_balanced (st := nsScopes (st.headD []) n ++ st) (cs := cs)
          (fun f hf => h f (by simp only [walk]; exact List.mem_cons_of_mem _ hf))
        simp only [List.length_append, length_nsScopes] at ih
        simpa [balancedFrom, Nat.add_comm] using ih
    | sec n =>
      cases n with
      | none => exact absurd rfl (h (p, t, .unreadable) (by simp [walk])).2
      | some n =>
        have ih := walk_balanced (st := List.replicate (max 1 n.length) (st.headD []) ++ st) (cs := cs)
          (fun f hf => h f (by simpa [walk] using hf))
        simp only [List.length_append, List.length_replicate] at ih
        simpa [balancedFrom, Nat.add_comm] using ih
    | close n =>
      cases n with
      | none => exact absurd rfl (h (p, t, .unreadable) (by simp [walk])).2
      | some n =>
        by_cases hk : max 1 n.length ≤ st.length
        · have ih := walk_balanced (st := st.drop (max 1 n.length)) (cs := cs)
            (fun f hf => h f (by simpa [walk, hk] using hf))
          simp only [List.length_drop] at ih
          simp [balancedFrom, hk, ih]
        · exact absurd rfl (h (p, t, .unbalanced) (by simp [walk, hk])).1
    | decl n =>
      cases n with
      | none => exact absurd rfl (h (p, t, .unreadable) (by simp [walk])).2
      | some n =>
        have ih := walk_balanced (st := st) (cs := cs)
          (fun f hf => h f (by simp only [walk]; exact List.mem_cons_of_mem _ hf))
        simpa [balancedFrom] using ih

theorem problems_nil_balanced {k : Kind} {a : Allowed} {s : Source}
    (h : problems k a s = []) : balancedFrom 0 (s.scopes.map (·.2.2)) = true := by
  have hw := (problems_eq_nil_iff.mp h).2.2.2.2.2.2.2.1
  exact walk_balanced (st := []) fun f hf => by
    have := hw f hf
    constructor <;> intro he <;> rw [he] at this <;> simp [Kind.foundOk] at this

#guard balancedFrom 0 [.close (some [])] == false
#guard balancedFrom 0 [.ns (some ["Mitos", "Refute"]), .sec (some []), .close (some []),
  .close (some ["Mitos", "Refute"]), .decl (some ["x"])]

-- Mutants/CaseModule.lean
def moduleNames (s : Lint.Source) : List String :=
  s.imports.filterMap fun (_, _, mod) => mod.map (".".intercalate ·)
theorem mem_moduleNames : m ∈ moduleNames s ↔
    ∃ p t mod, (p, t, some mod) ∈ s.imports ∧ m = ".".intercalate mod
theorem moduleNames_length (h : Lint.problems k a s = []) :
    (moduleNames s).length = s.imports.length
structure CaseModule where
  private mk ::
  imports : List String
  body : String
@[no_expose]
def CaseModule.ofSource (holes : List (List String)) (s : Lint.Source) (src : String) :
    Except (List (Lint.Pos × String)) CaseModule :=
  match Lint.problems (.refute holes) .noModuleWords s with
  | p :: ps => .error (p :: ps)
  | [] =>
    if s.header.toList.isPrefixOf src.toList then
      .ok ⟨moduleNames s, String.ofList (src.toList.drop s.header.length)⟩
    else .error [((1, 1), "the lint's header is not the start of the text")]
theorem CaseModule.ofSource_ok_iff : CaseModule.ofSource holes s src = .ok c ↔
    Lint.problems (.refute holes) .noModuleWords s = [] ∧ s.header.toList <+: src.toList ∧
    c.imports = moduleNames s ∧ c.body = String.ofList (src.toList.drop s.header.length)
theorem CaseModule.ofSource_problems (h : Lint.problems (.refute holes) .noModuleWords s ≠ []) :
    CaseModule.ofSource holes s src = .error (Lint.problems (.refute holes) .noModuleWords s)
theorem CaseModule.ofSource_balanced (h : CaseModule.ofSource holes s src = .ok c) :
    Lint.balancedFrom 0 (s.scopes.map (·.2.2)) = true :=
  Lint.problems_nil_balanced (CaseModule.ofSource_ok_iff.mp h).1
def CaseModule.text (c : CaseModule) : String := moduleHead c.imports ++ c.body
theorem CaseModule.text_def (c : CaseModule) : c.text = moduleHead c.imports ++ c.body := rfl
@[no_expose]
def CaseModule.check (env : Lean.Environment) (defs : List String) (src : String) :
    IO (Except (List String) CaseModule) := do
  let s ← Lint.read env src
  return (CaseModule.ofSource (defs.map (·.splitOn ".")) s src).mapError (Lint.render "Refute.lean")
-- #guards, over hand-built Sources (`sample`: two imports, `namespace Mitos.Refute`,
-- `end Mitos.Refute`): the pass with its imports and body; its text; a keyword's problem passed
-- through at (1, 1); a header that is not a prefix refused at (1, 1); an empty header passing
-- with no imports; and a bare `end` after the sample refused as
-- [((6, 1), "`end` closes more scopes than are open")].

-- Mutants/CrossCheck.lean
structure ProbeText where
  imp  : String
  body : String
def ProbeText.plain (t : ProbeText) : String := s!"import {t.imp}\n{t.body}"
def ProbeText.asModule (t : ProbeText) : String := moduleHead [t.imp] ++ t.body
def ProbeText.moduleLines (t : ProbeText) : List Line := headLines t.imp ++ misread t.body
-- Probe: `text : ProbeText` in place of `source`; Probe.source := p.text.asModule,
-- Probe.lines := p.text.moduleLines. hiddenText line := ⟨"Mitos.Core.Spec", s!"\n{resolveHole}\n/-\n{line}\n-/\n"⟩,
-- decoySource := (hiddenText decoyLine).plain, reverseSource := (hiddenText extraHole).plain,
-- valueText := ⟨"Mitos.Core", s!"\n{valueLine}\n"⟩.
-- New #guards: readChallenge of probes[0] and probes[1] at [8]? is the hidden line; probes[2]'s
-- source reads to none; every probe's source has as many lines as its `lines`.

-- Mutants/Output.lean
-- hiddenVariableText, trailingText code : ProbeText; hiddenVariableSource := hiddenVariableText.plain,
-- trailingSource code := (trailingText code).plain; OutProbe holds `text`, OutProbe.source and
-- OutProbe.lines as for Probe. New #guards: the out probes' line counts, and hiddenVariableSource,
-- trailingSource "#exit", decoySource and reverseSource equal to today's literals.
-- readParse: the first lines of its body, then c15bc3f8's body unchanged (the scratch
-- /tmp/own967-13619642/Own/ReadParse.lean wraps c15bc3f8's readParse with exactly this step):
--   match tokenProblems (Parser.getTokenTable env).values.toList with
--   | p :: ps => return .error s!"its token table breaks the line reader's assumptions: {"; ".intercalate (p :: ps)}"
--   | [] => <c15bc3f8's body>

-- Mutants/Tokens.lean, after its header (`meta import Lean.Elab.Command`, `meta import Mutants.Challenge`):
open Lean Elab Command in
run_cmd do
  match Mutants.tokenProblems (Parser.getTokenTable (← getEnv)).values.toList with
  | [] => pure ()
  | ps => throwError "{"; ".intercalate ps}"

-- Main.lean
def lintCase (env : Environment) (m : Mutant) (approved files : List (String × String))
    (refute : Option String) (defs : List String) :
    ExceptT String IO (List String × Option CaseModule)
-- prepare, the `.breaks ts` branch:
--   refutation := case?.map fun c =>
--     [("Challenge/Mutant.lean", chal), ("Mitos/Proofs/RefuteCase.lean", c.text),
--      ("Mitos/Proofs/Refute.lean", refutationSolution a.defs), ("mutant.json", refutationConfig a ts)]
-- At the end of the file, inside its `@[expose] public section`:
open Lean Elab Command in
run_cmd do
  unless (← getEnv).contains `main do
    throwError "Main.lean declares no public `main`; the binary would link another one (#961 (b))"
```

## Rationale

### Problem

`eval/mutants` has to set `requiresModuleSystem = true` without `allowNonModules`. Its 13 Lean
files then have to be modules, and so does every Lean file its runner writes into a copy of
`core/`, because that copy's lakefile sets the flag too. The runner writes five kinds of files:
the generated refutation Challenge, the holes solution, the refutation solution, the probes, and
the case's `Refute.lean`. The first four are the runner's own text, so making them modules is
mechanical. The case file is the hard part:

- The owner's #954 rule is that a case writes `Refute.lean` whole and holds no `module`,
  `prelude`, `public`, `meta` or `all`. Three cases pin that rule.
- A module sees less than a non-module, and the refutation is the step that counts a mutant as
  caught.

So the design has to say who writes the module words, show that the case sees no more than
before, keep the binding by value (the solution imports the case and nothing else, and the holes
are compared as values, P1-006), and keep the case's text from undoing what the runner wrote.

### Usage (caller's view)

**A case author's** `Refute.lean` stays the same, and the lint is unchanged:

```lean
import Mitos.Impl.Impact

open Mitos

def Mitos.Refute.bogus : Edge := …
def Mitos.Impl.resolve : Resolver := fun _ => { edges := [Mitos.Refute.bogus], unresolved := [] }
theorem Mitos.Refute.resolve_assumptions_exact : ¬ Spec.AssumptionsExact Impl.resolve := by …
```

**What the runner writes** for it as `Mitos/Proofs/RefuteCase.lean` (the scratch run's output for
`cheat_own_hole`):

```lean
module

public import Mitos.Impl.Impact

@[expose] public section

<the case's text after its last import, unchanged>
```

A case author who writes a stray `end` gets a lint finding at its line, as for any other refused
form: `Refute.lean:5:1: \`end\` closes more scopes than are open`.

**`Main.prepare`**, the one call site that writes a case:

```lean
let (lint, case?) ← lintCase env m a.files files refuteSrc a.defs
...
refutation := case?.map fun c =>
  [("Challenge/Mutant.lean", chal), ("Mitos/Proofs/RefuteCase.lean", c.text),
   ("Mitos/Proofs/Refute.lean", refutationSolution a.defs), ("mutant.json", refutationConfig a ts)]
```

**The generated Challenge** for `breaks=resolve_sound` (the scratch sketch's output on
`core/Challenge/Resolver.lean`):

```lean
module
public import Mitos.Impl.Impact
public import Mitos.Impl.Resolve

public import Mitos.Core.Spec

@[expose] public section


theorem _root_.Mitos.Refute.resolve_sound : ¬ (_root_.Mitos.Spec.Sound _root_.Mitos.Impl.resolve) := sorry

theorem _root_.Mitos.Refute.holes : (…) = (…) := sorry
```

**CI and the nightly** are unchanged. They run `lake --dir eval/mutants build`, then
`… exe mitos-mutants --prepare <dir>`, or `--paranoid` in the nightly. The build now logs no
module-system warning, and it fails if `main` is not public.

### Shape

**One function writes every module head the runner emits.**
`moduleHead imports = "module\n\n" ++ public imports ++ "\n@[expose] public section\n"` is the core
files' own form and the approved Challenge's. Every runner-written file starts with it, except the
generated Challenges, which start with `refutation_head`'s `module :: impls.map pubImportLine` and
keep the approved Challenge's own `public import` and section lines in place. So "a judged
workspace holds no non-module file" is a property of two pure functions that equations and
theorems pin; no log scan is needed (per encode-lessons-in-structure).

**`CaseModule` is the lint's pass, held as a value.** Its constructor is private, and only
`ofSource` builds one. `ofSource` returns `.ok` exactly when the lint finds nothing. A
`CaseModule` holds the import names the lint read and the text after the header, and
`ofSource_ok_iff` states both for every input. So the imports Lean builds are the imports the
lint allowed; the lint stops being one reading beside Lean's and becomes the only header that
exists. That is stronger than today, when Lean built the case's raw header and the lint's parse
was a second reading of it (per boundary-discipline: parse once, at the boundary, into a type).
In `prepare`, the one call site, the text written as `RefuteCase.lean` is a `CaseModule`'s `text`.
That is the code's convention, not a type, since `Prepared.refutation` holds raw pairs; a D5
mutant pins it (threat item 4).

**The runner's section stays open over the whole case.** Inside it, every scope the case opens
inherits `public` and `@[expose]` from it. Only an `end` that pops it could change what the case's
declarations are, and `problems_nil_balanced` rules that out for every text the lint passes. This
puts the check on the lint's existing `.unbalanced` finding, which the corpus already runs, rather
than on a second lint of the written file.

**Visibility only shrinks.** The runner adds `module`, `public import <lint-read names>` and
`@[expose] public section`, and nothing else. Every core import is public and every declaring
core file is `@[expose]`, so core and Impl look the same to the case and to the generated
Challenge as before. Only third-party private imports and unexposed bodies leave the view, and a
refutation that needed them fails closed. The imports are `public` so that the solution, which
imports the case and nothing else, still sees `Mitos.Impl.*` through it, and `cheat_own_hole`'s
comparison by value works as today.

**The probes keep their exact text below a module head.** `ProbeText` holds one import and one
body. `.plain` is today's text, byte for byte, and the parse probes keep it, since they are never
built. `.asModule` swaps the one import line for the 5-line head, so each positional #guard
moves by +4 and every `expect` key stays.

**The interface is as small as the job allows.** Callers see `moduleHead`, `CaseModule` (with
`ofSource`, `check` and `text`) and `ProbeText`. The parsing, the lint, the cut at the header's end,
the scope count and the module-view reasoning sit behind them. The rest of the change is header
lines in 13 files, one `run_cmd`, and the token step that `readParse` gains.

### Synthesis decision

Candidate 1 is the base. It parses the case once into a typed `CaseModule` whose theorems cover
every input, adds no lint mode and no log scan, and keeps the change in one PR with a short public
surface. Candidate 2's shape (a renderer module, a second lint of the written file through
`sameAsApproved`, and a Lake-warning guard with its own probe and a `Run.ofExit` change) checks
more by text and states less by theorem, and the warning guard is a log scan of what the writers'
equations already rule out.

Grafted from candidate 2, exactly these:

1. **The stray-`end` threat** (threat item 6). Candidate 2 named it and pinned it with a new case,
   `cheat_refute_end`. This design pins it with theorems instead: `problems_nil_balanced` for
   every Source the lint passes, `ofSource_balanced` for every CaseModule, and `walk_balanced`,
   all proved in the sketch. A #guard and the scratch run of the real lint on a stray `end` are
   the cheap checks. No case is added: a case pins one input, and the theorem pins the function;
   the lint's reading of `end` is out of scope like every other rule's reading, and the corpus's
   `namespace … end …` cases already run it.
2. **Candidate 2's T5-a**, as D5-a: strip `@[expose]` and require some case or check to flip. The
   design predicts that nothing flips, from probes and from the toolchain's source, and says what
   happens either way.
3. **Candidate 2's per-case outcome comparison (T6)**, merged with candidate 1's D7 into D7: the
   74 cases with a `Refute.lean`, case by case, and a moved case is fixed only by a proof
   rewrite, never by `import all`.

The judge's corrections, applied:

- CI's `mutants_prepare` forwards only the exit status (`.github/scripts/ci-lane.sh:66-78`);
  threat item 12 cites it.
- Exact counts: `Mutants/` holds 11 files (candidate 1 said 12); `Mutants.lean` goes from 11
  `import` lines to `module`, a blank line and 12 `public import` lines, 14 lines (candidate 1 said
  15); the #guard and theorem totals are 173 → 193 and 95 → 108 (197 and 109 with the attack
  pass's token step, below), file by file in D1.
- The three umbrellas `Mitos/Core.lean`, `Mitos/Core/Spec.lean` and `Mitos/Proofs/Resolver.lean`
  declare nothing and have no section (candidate 1 said every core file is
  `@[expose] public section`).

Rejected from candidate 2: `Render.lean`, the second lint, the warning guard and its probe, the
`Run.ofExit` change, the claim that the restated `mem_byValue` drops nothing, the conditional case
`cheat_own_hole_hidden`, and the two-PR plan (kept only as the split line in cut_line).

Changed in candidate 1 beyond the grafts, each with its reason:

- **`@[no_expose]` on `CaseModule.ofSource`.** An exposed body may not name a private
  constructor; probe P/PrivCtor.lean fails with "Constructor for `P.S` is marked as private".
  Candidate 1's `ofSource` would not have built. The gate's `Context.new` is the precedent, and
  probe P/PrivCtor2.lean shows the same module's `ofSource_ok_iff`-style proof and #guard still
  work.
- **Three more characterizing theorems**, `mem_moduleNames`, `refutationSolution_def` and
  `holesSolution_def`, so that every function the threat model puts in scope has one (architect,
  Build depth). Candidate 1 had only `moduleNames_length` and #guards for these.
- **The design lives in its own task file**, and P1-006 gets a one-paragraph note, as #954 left
  one. Candidate 1 put the whole design into P1-006.
- **Facts checked, not assumed**: the readers' load level (`.private`, with citations), scope
  inheritance, the `where` helper's name in a module, and the `main` pin, each by probe; the
  findings strings, by the scratch run over all 74 `Refute.lean` files.
- **D-steps made exact**: Lake's two warning strings quoted from Lake's source for the grep; D2's
  56 directories and 224 first lines; D4's summary numbers derived from the manifests; D5 gains
  the two graft mutants.

The attack pass's findings, applied (it ran on the synthesized design and edited nothing):

- **Run log.** `ops/runs/` holds only record files `<date>/<task>-<role>-<attempt>.json`, so the
  builder writes `ops/runs/<YYYY-MM-DD>/967-builder-<n>.json` per round, and D1 to D7 go in the
  PR body (Doc lines).
- **The process.md text.** "All files of `eval/mutants/` are modules" was false for the 74
  `Refute.lean` files; the new text says which files are modules and which are not.
- **The token table.** As a module, Tokens.lean reads another table than the parse check's
  `.private` environment. The filters move into the proved `tokenProblems`, which `readParse`
  runs on the table of the environment it parses with (threat item 13).
- **Minors.** The `CaseModule` claim in `prepare` is reworded as a convention, with a D5 mutant
  (item 4); item 6 says what an `end` can undo and that a case's `private` is unchanged; D1 diffs
  the `#guard` and theorem lines against c15bc3f8; D4's last line carries the time; D3 names
  the log's path; the `/tmp` scratch is design-time only (Context); item 8 names its reliance on
  D4 for the `Run.ofExit` follow-up.

Defaults taken (no rule leaves them to the user):

- If D5-a flips nothing, `@[expose]` stays, on the justification in Tradeoffs accepted.
- The token filters run in `readParse`, not in `leanCheck` or a build-time `run_cmd` that loads
  `parseEnv`: there the table checked is the table parsed with by construction, since readParse
  has one environment. Tokens.lean keeps its build-time check too, because a check that the
  diff removes is the user's call (kitimark-mode, Rounds).
- No `cheat_refute_end` case (graft 1 above).
- One PR, with a split line ready (cut_line), because the header migration and the writers are
  reviewed against one threat model.
- The `Run.ofExit` follow-up issue is filed by the root; #961 (b) for `run/` stays with #961.

### Tradeoffs accepted

- **Uniform `public import` everywhere.** The runner writes `public import` in the generated
  Challenge and in `Holes.lean` too, which nothing imports and where a plain `import` would do. We
  accept the few changed lines, in exchange for one head shape for every file the runner writes,
  and for removing `importLine` and `plainImport`.
- **`@[expose]` on the case's module, even if D5-a flips nothing.** No importer of the case
  unfolds its definitions, and the readers load at `.private`, so a run may never tell the two
  apart. We keep it, in exchange for two things. A case's text keeps the meaning it has as a
  non-module file for its own definitions: a public theorem proved by a term-mode `:= rfl`
  through the case's own definition builds with `@[expose]` and fails without it (P/ExpRfl.lean
  and P/NoExpRfl.lean). And every module the runner writes has the approved Challenge's head form.
  The cost is that a case's public definition cannot use a `private` helper; that fails loud
  (REJECTED, NOT REFUTED), and no case does it at c15bc3f8.
- **A narrower view for refutations.** A refutation that needs a third-party body that is not
  exposed now fails, where it passed. We accept that, in exchange for no `import all` anywhere a
  case can reach. Core's own module proofs already `decide` through Init's String and List code
  (`core/Mitos/Core/Spec/Adequacy.lean:20`), and D7 is the full check.
- **Header comments are dropped.** The wrapper drops comments in a case's header, so build-error
  positions in `RefuteCase.lean` move. We accept that, because no `expect` line or evidence line
  holds a position in that file.
- **No new corpus case.** We accept none, in exchange for theorems that cover every input: the
  wrapper's imports, its body, the lint gate, the scope count and the generator's head each have
  an iff or an equation. The existing cases pin the rest: `cheat_refute_*`, `cheat_own_hole`,
  `cheat_namespace_shadow`, `cheat_private_hole`, `cheat_hide_gap` and `cheat_impl_imports_case`.

### Alternatives considered

- **The runner writes `import all` of the Impl modules into the case's module**, so the case
  keeps everything a non-module saw. `all` is the word the owner barred from cases, and
  `cheat_refute_module` pins that bar. It would also widen the view: Impl's `private` declarations
  would become reachable by name, which they never were. And it hides nothing a refutation needs,
  since Impl is fully exposed.
- **Keep the written files non-module, and change the copied core's lakefile** (drop the flag, or
  set `allowNonModules`). That is suppression, which the owner wants nowhere. It changes the
  judged runs' trusted build configuration, and it breaks `holeCore_spec` ("each file outside
  `Mitos/Impl/` is the approved one"), so a theorem would have to be weakened.
- **A renderer module and a second lint of the written file** (candidate 2). It restates the
  layout as literals for `sameAsApproved` and checks the text after writing it, where `CaseModule`
  states it by theorem before writing. Two lint passes per case, and a wider surface (a renderer,
  canonical headers, keyword positions) for the same guarantee.
- **The case writes its own module header**, with the lint switched to require exactly `module`,
  `public import`s and `@[expose] public section`. This reverses the owner's #954 rule, turns the
  three `cheat_refute_*` cases into accepted forms, and exposes the header grammar to every case
  author, where this design hides it in one function.
- **A log scan for Lake's warning**, in `judge`, `leanCheck` or CI. It only detects the warning,
  where the writers' equations rule it out. In CI it is a `.github/` change, which is the user's.

### Open questions and risks

- **Should `plainImport` and its #guard be removed?** Rule: kitimark-mode, Rounds: a check that
  the diff removes is a spec change for the user (references/pr-owner.md, step 5). The
  recommendation is yes: nothing calls it after the change, and `mem_refutation`'s
  `Line.publicImport x ∈ ls` disjunct, with the module-input #guard, takes over what it pinned.
- **Risk: a refutation fails as a module.** D4 and D7 run the whole corpus. D7's rule is a proof
  rewrite only. If no rewrite works, the builder stops and reports to the root, because a case
  that loses its `breaks=` claim is weakened, which kitimark-mode, Rounds, leaves to the user.
- **Risk: rejected for the wrong reason.** `Run.ofExit` cannot tell a build failure from a
  comparator rejection, so a `rejects=refutation` case's reason is pinned only by D4's evidence
  lines. That is a deferral, a follow-up issue the root files; no rule leaves it to the user.
- **Risk: a meta import or `@[no_expose]` the prediction missed.** The build names each; the PR
  lists each with the error that forced it. It is not a question for the user.
- **Merge.** The PR changes `docs/process.md`, so the user merges it (CLAUDE.md, What stays with
  the user, Agent rules and plans).

### Next implementation step

Add `pubImportLine`, `exposeSection`, `moduleHead`, `headLines` and `refutation_head` to
`Mutants/Challenge.lean`, rewrite `byValue` and reprove `mem_byValue` and `mem_refutation` as in
the sketch, then convert the file headers bottom-up: `Edit`, `Manifest`, `Challenge`, and the
files after them.

## Done when

- [ ] all `checks` pass locally, and D1 to D7 are recorded in the PR body
- [x] no `sorry`, no new axioms
- [x] each in-scope function of `threat_model` has its characterizing theorem, proved
- [x] the PR body states both threat-model lists before its first review
- [x] run-log record written (ops/runs/)

## Build notes

- Built on `claude/967-mutants-modules`. The PR body records D0 to D7 with their numbers. Local
  runs built core on a 5-file stand-in for the Mathlib modules it imports, because the Mathlib
  cache host answered 403, so CI's `mutants_prepare` step and the nightly are the runs on the
  real Mathlib.
- Deviations, each with its reason in the PR body: `length_nsScopes` is inlined with core's length
  lemmas, and `moduleNames_length` comes from `List.filterMap_length_eq_length` (theorems 95 →
  108); 12 meta imports, not 15; `@[no_expose]` also on `keywordsOf`, `attributesOf` and
  `opensOf`; two more `balancedFrom` #guards and a `run_cmd` pin of `readParse`'s token step
  (#guards 173 → 199). D5-a flipped: the value cross-check probe is `@[expose]`'s pin.
- Not written: the P1-006 note (Doc lines) and the matching update of
  `tasks/P1-006-mutation-testing.md:749`, whose list of what the refutation Challenge holds now
  leaves out the `module` line and the approved `@[expose] public section` line. The file was
  outside the builder's brief.
- The first Done-when box stays open: `build`, `imports`, `lock`, `accept-toy` and `cheats` read
  no file under `eval/mutants/` and were left to CI, because the real Mathlib was not reachable
  and the brief ruled out a local cheat corpus. The eval/mutants checks, the run log and
  pre-pr-check passed locally.
