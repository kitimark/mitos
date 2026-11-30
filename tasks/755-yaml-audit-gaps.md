# YAML audit and vendor inventory (#755)

phase: gate architecture
goal: Review vendor startup text and audit compiler substitutions by the module that owns the declaration or proof.
statement: none (tooling)
touches: gate/MitosGate/Yaml.lean, gate/vendor-test.sh, gate/workflow-fixtures/cases.json, tasks/755-yaml-audit-gaps.md, ops/runs/
must_not_touch: gate/vendor/, the toolchain and lock files, core/, eval/cheats/, sandbox and CI configuration
checks: vendor-test, yaml-read-test, workflow-test, workflow-diff-test, imports, lock, lint-test, core build/check/paranoid comparator, runlog, pre-pr-check

## Design

depth: build
revisit_when: The pinned Lean compiler or vendor closure changes.
modules: The vendor shell test compares reviewed lines before building. The YAML seam owns both the typed refusal and the compiled-dependency audit. The workflow fixture driver checks parse and leaves against the same exact error.
types: Module indices and names from the imported Lean environment, source/replacement/proof names from the active compiler extension, and the scanner's structured header error.
statements: `vendorDecl_iff` characterizes module ownership. `mem_vendorCSimpSources` characterizes source selection, including a source that the parser never mentions.
reuse: The existing closure walk, compiler override checks, transitive axiom collector, workflow fixture driver and manifest comparison.
library: The gate layer uses pinned Lean/Init. The ownership proof uses `Option.any_eq_true`. The source-selection proof uses `List.mem_map` and `List.mem_filter`. The seam uses `Environment.getModuleIdxFor?`, `Environment.allImportedModuleNames`, `Compiler.CSimp.ext`, `collectAxioms` and `NameSet.ofList`. The policy functions encode Mitos's reviewed module root, allowed axioms and exact refusal text.
fixtures: Inert line fragments for local and scoped attributes, command tokens and both quantifier macros. Mock ownership and declaration metadata cover an external source, safe definition, opaque declaration, partial companion and axiom reasons. Primary tag and repeated scalar indicators have exact CLI diagnostics, including a header on line three.
threat_model: At the pinned bytes, inventory the listed textual forms across the manifest's modules, including occurrences in prose. Audit reached declarations in vendor modules and active compiler substitutions whose proof belongs to those modules. Check the existing theorem, axiom, replacement and companion conditions. Use the same ownership lookup when a public seam type or its type aliases reach a vendor declaration. Treat the compiler's module index and active substitution table as trusted metadata. The static inventory covers local and scoped spellings that need not survive import. General Lean syntax recognition, arbitrary metaprogram behavior, compile-time execution, unimported modules, later extension changes and plugin execution are outside this check.
cut_line: A changed inventory line requires review. Parser acceptance and the vendor bytes stay pinned.
deferrals: #755 retains the plugin lint/cheat-corpus question and edits to the historical task files. The owner handoff names the YAML audit, vendor inventory, their tests, this task and the run log.
owner_decisions: The owner reviews the expanded inventory and merges gate changes after independent review.

## Reconciliation with main

At `bf4ccf8`, the source inventory listed 12 startup lines. It already matched a declaration beginning with `@[scoped csimp]`. It missed the stand-alone local/scoped attribute commands and the unanchored command forms in items 1 and 4. The expanded inventory lists 31 lines, including 17 existing attribute lines and two prose lines. Items 2 and 3 used the declaration's spelling for reach and did not independently seed vendor proof entries.

For items 5–7, main already refused primary tags and repeated chomping/indentation indicators. Both repeated-indicator fixtures already asserted the upstream text. The header scanner refuses before the post-parse qualification step. This change pins the tag reason, removes the dead second check and takes the line from the scanner error.

For item 8, both quantifier macro spellings enter the vendor inventory. The plugin ban ratchet and its corpus live outside the YAML handoff. No plugin macro execution is claimed. All three supplemental guard gaps in the issue comment remained on main.

The module ownership and exported-type rules here supersede the namespace wording under “Proofs and audit” in GA-Y2-yaml-read. The scanner handles repeated indicators at this pin.

For item 9, GA-Y3's 19 modules, 20 manifest rows and nine startup lines describe its original pin. The current import closure at `37d8025` has 21 modules and 22 manifest rows. P2-011's Build section records the toolchain bump, but its initial path lists omit changes including the vendor files and provenance scripts, the seam and workflow fixtures, the scorer, and the Watch order-lemma edits. The merged PR changed 49 paths, listed by `git diff --name-only 8ae9b45 a39c9d0`. These historical files are outside the handoff.
