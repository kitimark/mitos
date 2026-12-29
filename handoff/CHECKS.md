# Session `checks`
Read `COMMON.md` first. Reports: `round1/checks.md`, `round1/scripts.md`, `round1/tests.md`, `round2/dl/dogfood.md`.

**Fixes first**, each with a case:
1. **First PR, alone, on `main`:** CI never compiles `cli/Mitos/Search.lean`, so a false theorem there passes. In `cli/lakefile.toml`, `needs = ["mitos", "Mitos", "Cli"]` for `mitos-cli-test`.
   Show that a planted false theorem now fails the build.
2. **False `PASSED`:** an edit of the same size in the second of the last `git add` (`treeOf` copies the index with a new time; `round1/scripts-racy.sh`), a command of two lines
   counts as a pass of each line (`keepPass`), and an ignored file or a submodule that changed (`round1/scripts-bugs.sh`).
3. **What stands in for `lake build`:** `lake lint`, `lake build A; ./tests.sh`, `… || true`, a changed lakefile that only the left-out check reads, and only the first command of a row
   counts (`round1/checks-bugs.sh`, cases 1 to 5).
4. **`checks` says `COMPLETE` while CI runs what it cannot read** (case 6 of `round1/scripts-bugs.sh`), and a script name that fits two files (`round1/tests-twonames.sh`).
5. `--before` with a base that does not exist, and in a copy that an earlier command changed. A package in a folder named `checks`. Targets that are dropped without a word
   (`@a/A`, `+Mod`). `lean-toolchain` above the package.
6. `mitos checks cli/Mitos/Search.lean` says `COMPLETE` and "only reads", while `doctor` says that no check builds it (`round2/lm/friction.md`). Say it in `checks` too.
7. Guards for the decisions that no test covers: `round1/tests-survivors.txt`, `round1/tests-guards.lean`.

**Moves:** `Show` into 4 (`round1/checks-split-show.patch`), `Scripts` into 9 (`round1/scripts-split.py`), then `Run`, `Lake` and `Facts` as in the reports.
A subfolder of `cli/Cli/` turns the suite `Skills` red (`Skills.lean:53`), so fix that first.

**Proofs** (`round2/dl/proto/`), used by the real program: `checks-Plan` (a build that is left out is covered by one that runs, the plan keeps each need, `reply_all`),
`checks-Total` (`globMatch`, `closure`, `buildOf` without `partial`), `checks-Links` (the pure half of `gather` loses nothing), `scripts-verdict` (`PASSED` only if each check ended with 0 on
these files), `tests-resolver`, and one lexer for the shell (`scripts-lexer`). Compare the YAML reader with PyYAML in a test, and add no dependency.

`mitos.toml` of this repository and `cli/skills/` are yours if a fix needs them. `.github/` belongs to the owner: propose, do not merge.
