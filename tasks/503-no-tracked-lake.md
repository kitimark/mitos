# tasks/503-no-tracked-lake.md

phase: 2
goal: CI fails when git tracks a file under a directory named `.lake`, at any depth.
statement: none (tooling task)
touches: .github/scripts/no-tracked-lake.sh, .github/scripts/no-tracked-lake.test.sh, .github/workflows/ci.yml (two steps in the `checks` job), this task, one run record
must_not_touch: statements.lock, models.lock, core/, gate/, eval/cheats/, docs/process.md, plan/
checks: shellcheck on the two scripts, .github/scripts/no-tracked-lake.test.sh, .github/scripts/cheat-shard.test.sh, .github/scripts/cache-key.test.sh
budget: 5 iterations · 1h wall · tokens unmetered
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

Issue [#503](https://github.com/kitimark/mitos/issues/503), from the note on
[#380](https://github.com/kitimark/mitos/issues/380#issuecomment-6930182305).
`git add -f` can commit a file under `core/.lake/packages/<pkg>/`. On a cache hit Lake builds
that file, because it ignores untracked files in a dependency clone and a tracked file counts as
part of the clone. `core/Mitos/Core/Graph.lean` imports `Mathlib.Data.List.Nodup` on main, so the
path is open. No plan row owns this issue.

## Design

depth: build
revisit_when: none
modules:
- `.github/scripts/no-tracked-lake.sh`: the check. Reads `git ls-files -z` and exits 1 when a
  path is under a directory named `.lake`. About 40 lines. The layout follows
  `.github/scripts/vendor-provenance.sh`: a script the `checks` job runs, plus a test beside it.
- `.github/scripts/no-tracked-lake.test.sh`: the failing case. Builds a throwaway repository,
  force-adds a gitignored file under `.lake/`, and requires the check to exit non-zero and name
  that path. About 90 lines.
- `.github/workflows/ci.yml`: two steps in `checks`, after the spec-label test and before the
  Lean cache. The check needs no toolchain.
types: none
statements: none
reuse: `git ls-files`, which is what CI sees in the checkout index.
fixtures: the throwaway repository in the test. Paths it force-adds are `.lake/poison.txt`,
`core/.lake/packages/mathlib/MitosEvil.lean`, and `a/b/.lake/c/d e.txt`.
cut_line: the tracked-path check. The optional "package tree is clean at its manifest rev" check
from #503 is not this change. It asks whether a checkout matches a rev, which is a different
question from whether git tracks a path under `.lake/`.
deferrals: the package-tree cleanliness check stays on #503's optional line. The pins and the
`packagesDir`/`buildDir` gap from the verifier on #727 are [#738](https://github.com/kitimark/mitos/issues/738).
owner_decisions: none. Skipping that optional check is the root's default. Its reason is the
cut line above.

The check lives in the `checks` job of `.github/workflows/ci.yml`, which `docs/process.md` names
as the list of what CI runs on a PR. The script tests under `.github/scripts/` are the place
those checks and their proofs live. `docs/process.md` says its check table is not that full
list, so this change does not edit the table.

## Decisions

- **Index, not the worktree.** `git ls-files` lists tracked paths. An untracked file under
  `.lake/` is where Lake writes build products, and `.gitignore` already ignores that
  directory. The attack is `git add -f`, and also a symlink or gitlink named `.lake`, which
  plain `git add` stores because the ignore rule `.lake/` matches only a directory.
- **Any path component named `.lake`.** That includes a file under `.lake/`, and a regular
  file, symlink, or gitlink whose own name is `.lake`, at the root and nested. `.Lake`,
  `.lake-cache`, `not.lake`, and `.lakefile` have no such component. The test tracks those
  and requires the check to pass.
- **Any depth.** The same rule matches `.lake`, `foo/bar/.lake`, `.lake/poison.txt`,
  `core/.lake/packages/mathlib/MitosEvil.lean`, and `a/b/.lake/c/d e.txt`.
- **No package-rev check.** See the cut line. A Lake `packagesDir` or `buildDir` that points
  at a tracked folder under another name is the same kind of gap and stays out of this change.

## Done when

- [x] all `checks` pass locally
- [x] no `sorry`, no new axioms
- [x] run-log record written (ops/runs/)
