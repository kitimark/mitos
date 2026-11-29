# tasks/ML-C0a-library-rule-text.md

phase: 2 (Mathlib by default, tracker #595)
goal: The rule "Mathlib by default, refactor first" is written once in `docs/process.md`, the task template asks for it, and CI fails a Lean task file that leaves it out.
statement: none (rules task)
touches: docs/process.md, tasks/TEMPLATE.md, .claude/skills/architect/references/design-red-flags.md and .agents/skills/architect/references/design-red-flags.md, .claude/skills/kitimark-mode/SKILL.md and .agents/skills/kitimark-mode/SKILL.md, .agents/scripts/agents-roster.tsv (the two stamps), .claude/scripts/plan-tasks.test.sh, tasks/ML-C0a-library-rule-text.md, ops/runs/2026-11-29/ML-C0a-builder-1.json and ops/runs/2026-11-29/ML-C0a-builder-2.json
must_not_touch: statements.lock, models.lock, gate/, eval/cheats/, core/, .github/, plan/
checks: `bash .claude/scripts/plan-tasks.test.sh`, `python3 .agents/scripts/agents-skills.py check`, `python3 .agents/scripts/agents-skills.test.py`, `shellcheck -x .claude/scripts/plan-tasks.test.sh`, `.claude/scripts/sourced-bash.test.sh`
budget: 2 iterations · 1h wall · 80k tokens
escalation: hint → stronger model → revisit the rule with the owner

## Context

- The owner's ruling of 28 Nov: Mathlib by default, everywhere, gate included, and refactor
  existing Lean to the library before adding new proofs. Owner call 1 of the program is ruled yes:
  plugins and models open to the libraries, in the ML-C8 rows (#661, #703 to #707).
- The row's issue is #649. Its body holds the design this file records, written against `main` at
  `9565fa8`. ML-C0b (#650) adds one sentence to the Libraries section, and ML-C0c (#651) adds the
  bullet on pin moves.
- Owner call 7 (how "refactor first" is enforced) is open, and this row is built at its default:
  the `library:` field at plan time, a CI check that reads new and edited task files, and one
  blocking clause in kitimark-mode Rounds.

## Design

depth: build. The check and its 22 new cases run in `plan-tasks.test.sh`. 10 mutants of the check in round 1, and 6 mutants of its path lists in round 2, each fail at least one case.
revisit_when: none
modules: `docs/process.md` owns the rule: the Libraries section before "3. How to verify", the import row of the check matrix (it points to the table and stops restating it) and the `plan-tasks.test.sh` row (it names the new check). `tasks/TEMPLATE.md` owns the field, after `reuse:`. `design-red-flags.md` owns the flag "Hand-written library duplicate", before "Meaning only in prose". `kitimark-mode/SKILL.md` owns the blocking clause in Rounds, Blocking only. `plan-tasks.test.sh` owns the check (`touches_field`, `library_value`, `library_files`, `library_field`, called from `problems`) and its cases, after the layout of `growth`. The `.agents/` copies of the two skill files carry the same text, and the roster carries their new stamps.
types: none
statements: none
reuse: `design_block`'s whitespace rule, and the `fresh`, `base` and `expect` helpers of `plan-tasks.test.sh`.
library: none. This row touches no Lean file.
fixtures: 22 cases in `plan-tasks.test.sh`: a new Lean task with a filled line, not committed (passes); a new Lean task with no line, not committed (fails) and committed (fails); an empty line (fails); the template's field unfilled (fails); a Lean task from before the merge base (passes); the same task edited (fails); the same task with no `origin/main` (fails); a task that touches no Lean file (passes); `Design: n/a (<reason>)` (passes); "none applies" with a reason (passes); the field as a list under the key (passes); a touches field that wraps before the Lean file (fails); an old Lean task renamed and edited (fails); a note in a folder under `tasks/` (passes); a non-ASCII name and a name with `"`, each with no line not committed (fails), with no line committed (fails) and with a filled line (passes); a changed task path that is no file, a dangling link (fails).
cut_line: ships the rule text, the field, the flag, the clause and the presence check. It does not change the import table, and it opens no layer.
deferrals: The sentence "`lake exe mitos-gate imports --policy` prints it" goes to ML-C0b (#650), which adds the flag. The bullet on pin moves goes to ML-C0c (#651). No check decides "the library has this": that stays with the Architect and the verifier. A touches field that names Lean files only by a folder, a brace group or a glob is not read as Lean (the PR's threat model). The round-1 verdict's minor findings on the `library:` value (M1) and the fallback's dotfiles (M2) are in #719.
owner_decisions: The blocking clause is the owner's rule text (owner call 7). The check reads new and edited task files. An edited old task file must gain a `library:` line, which may say "none applies" with a reason (owner call 7).

Choices made at build time, against #649's sketch:

- The Libraries section states only what is true on `main` now. The table does not give a reason
  for each closed layer yet, and Batteries is no root of any layer yet, so the text says the
  default is open, that a closed layer carries its reason, and that the rows of #595 write the
  missing reasons or open the layer. The import closure counts of the sketch are left out: no
  recorded run gives them, and this row builds no Lean. "`import Mathlib` brings all of Mathlib"
  says the same thing without a number.
- Plugins and models stay package-free until ML-C8's rows (#704 to #707) land, through one prelude
  (#661), as owner call 1 is ruled. The sketch's "opening either is the owner's call" is gone.
- The check reads the whole `touches:` field, its first line and the indented lines that continue
  it, because 7 task files on `main` wrap that field.
- The check accepts a `library:` key whose value is on the lines under it, such as a list, because
  task files on `main` write `modules:` and `reuse:` that way. It still compares the value with
  the template's own text.
- `git diff --no-renames --diff-filter=d`, so a renamed and edited task file is read, and the
  pathspec `:(glob)tasks/*.md`, so the diff reads the same top-level files as the fallback.
- The `plan-tasks.test.sh` row of the check matrix names the new check, and the template says
  "or "none" and the reason", as the owner decision on "none applies" says.
- The `.agents/` copies of the two skill files and the roster stamps are part of this row, because
  `agents-skills.py check` fails a skill whose stamp does not match its bytes.
- Round 2 reads both git lists NUL-separated (`-z`, `sort -zu`, `read -r -d ''`). Git quotes a
  name with non-ASCII bytes or a `"`, and the quoted name named no file, so the check skipped such
  a task file and it passed. `core.quotePath=false` alone would still quote the `"`. A listed path
  that is no file is now a problem the check reports, not a skip. The diff already leaves out
  deletions, and a file staged and then removed from the tree is not listed.

## Done when
- [x] all `checks` pass locally
- [x] `plan-tasks.test.sh` prints 42 `ok` lines and exits 0
- [x] the PR body lists each open task PR whose task file the check now reads
- [x] run-log record written (ops/runs/)
