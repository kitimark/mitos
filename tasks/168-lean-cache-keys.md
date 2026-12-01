# 168: Lean CI cache keys

phase: n/a (CI; issue #168)
goal: a pull request restores the Lean caches and never saves them, and a save happens only on a push to main, from the checks job
statement: none (tooling task)
touches: .github/actions/setup/action.yml, .github/workflows/ci.yml, .github/workflows/land.yml, .github/scripts/cache-key.test.sh, gate/MitosGate/Workflow/LandPins.lean, gate/workflow-pins-check.py, gate/cache-logs-test.sh, gate/cache-logs-mutations.py, this task, its run log
must_not_touch: statements.lock, models.lock, nightly.yml, plan/, .claude/, kitimark-mode skills, core/Mitos/, eval/cheats/
checks: cache-key.test.sh, workflow pins (CI; no local toolchain), cache-logs (CI), current-head hosted CI
budget: 8 iterations · 3h wall · tokens unmetered
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

[#168](https://github.com/kitimark/mitos/issues/168). The agreed design is the issue thread
(rounds 1–3). #378 / PR #430 already hashes every tracked `lean-toolchain` and
`lake-manifest.json`; this task keeps that list. #167 pins every Action to a SHA and is in
flight, so every new `uses:` here is `actions/cache` at `0057852bfaa89a56745cba8c7296529d2fc39830`
(`# v4.3.0`), the SHA already in land, not #167's later v6 pin. #167, rebased after #729,
moved those cache and cache/restore lines to v6.1.0 `55cc8345863c7cc4c66a329aec7e433d2d1c52a9`.

## Design

depth: the setup action, land's two restores, and the bash test that locks both
revisit_when: a new job on push to main calls the setup action, or a tracked toolchain or manifest moves
modules: the setup action owns the keys; `cache-key.test.sh` locks the hash lists, the save condition, and that only `checks` leaves `save` unset; `LandPins` locks land's two restores
types: none
statements: none
reuse: the #378 hash list and `cache-key.test.sh`'s comment-stripping fixture
library: none (the LandPins edit uses the nodes already in that file)
fixtures: the comment-only cache block inside `cache-key.test.sh`
cut_line: elan and lake keys, save only from `checks` on a push to main, land restores both and never saves
deferrals: nightly `full` with `cache: "false"`; a post-merge throwaway PR that breaks `lake build` to prove #58; the kitimark-mode cheat-log wording, which stays with #165/#166
owner_decisions: the three deferrals. spec-approved is not required: this does not touch statements.lock, models.lock, core/Mitos/Core/, core/Challenge/, or comparator.json. `.github/` and `gate/` are owner-merge.

Choices, and where they leave the Nov 11 note:

- The hash lists are #378's, not the narrower lists in the Nov 11 note. Elan hashes every tracked `lean-toolchain` outside `.lake`, plus `.github/scripts/install-elan.sh`, and has no commit suffix and no restore-keys. Lake hashes every tracked toolchain and manifest, then `-${{ github.sha }}`, and restores on the prefix that ends in `-`. A canary that rewrites a tracked toolchain misses main's lake entry.
- Save is `inputs.cache == 'true' && inputs.save == 'true' && github.event_name == 'push' && github.ref == 'refs/heads/main'`. Restore is the complement while `cache` is true. The save is `actions/cache`'s post step, so it runs after `lake build`. The same path text is on each pair.
- `save` defaults to true. Only `checks` leaves it there. `checks-eval`, `gate-tests`, and `cheat-shard` pass `save: "false"`. The issue deferred this input to #165/#166; those jobs already run on a push to main (CI-680, CI-493), so a shard's smaller `.lake` could otherwise reserve the key. Deviation, required now.
- Land does not call the setup action. The action also installs bubblewrap and can save. Land keeps two `actions/cache/restore@55cc8345863c7cc4c66a329aec7e433d2d1c52a9 # v6.1.0` steps. LandPins matches the `uses` value with the comment stripped, then the existing install scripts. `placementOk` still sees no step `if` in land.yml.
- The workflow `rm -rf .lake/cheats .lake/mutants` with `if: always()` stays immediately after the action in the four CI jobs and in nightly `full`. The action does the same `rm` with `if: always()`, so canary (no workflow `rm`) is covered and a failed cache step still deletes the logs. Duplicate `rm` is intentional.
- Nightly is not edited. `full` and canary call the action with `save` at its default; their event is `schedule` or `workflow_dispatch`, so the action restores and does not save. `diff` already passes `cache: "false"`. Setting nightly `full` to `cache: "false"` is left to that workflow's owner.
- The bubblewrap `.deb` step stays `actions/cache` (save on a miss). Its key is the pin, not a per-commit Lean key. It is now on the same SHA. The block scanner ignores that key. The action parser still refuses a `restore-keys` input on it, in any letter case, because it is not a lake step.

## Measured

One run: `checks` of push run 46299547678, head `c452243`, job 141461057961, the last combined `lean-<hash>-<sha>` save.

- Cache usage API: `active_caches_size_in_bytes` 9959162781, `active_caches_count` 9. The cap is about 10 GB. The repo is at the cap.
- Eight main-scoped `lean-<same hash>-<sha>` entries, sizes 1245692908, 1247147818, 1245525830, 1245307285, 1243843749, 1244332609, 1242946346, 1244315539. Sum 9959112084. Plus the bubblewrap entry, 50697 bytes.
- Prefix hit (not primary) of the key for `e49e025`: download 1247147818 bytes in 5.25 s. Restore wall, from the hit log at 19:12:35.779 to "Cache restored successfully" at 19:12:51.824, is 16.04 s. Extract is the other ~10.8 s. The limiter is extracting 1.25 GB. Warm `lake build` on that hit was about 1.9 s (19:12:54.359 to 19:12:56.304).
- The log cannot split that archive into elan and lake. Do not read it as a lake size under 100 MB. The split's proven win on this run is that elan has no commit suffix, so it is not re-uploaded every main commit, and that a pull request, a nightly run, and a canary never save. Eight commit archives currently fill the cap.
- This PR's own CI misses both `elan-` and `lake-`, because nothing has saved them. On `checks` of run 46301728783 (pull request, one run): the elan save step was skipped, the elan restore missed in 282 ms, the lake save step was skipped, and the lake restore missed the primary key and the prefix in 322 ms. The post step saved nothing for those keys. `lake build` on that miss ran from 19:35:54 to 19:44:27, about 8.5 min. The size after the split waits for the merge commit's push.

## Done when

- [x] `cache-key.test.sh` passes locally. PyYAML requires the cleanup step to equal `{name: "Drop restored cheat and mutant logs", if: "always()", shell: "bash", run: "rm -rf .lake/cheats .lake/mutants"}` and to sit immediately after the last of exactly two `lake-` cache steps. `uses` is matched without regard to case. Only those two step indices may carry `restore-keys`, and each of their paths must be the lake directories. Fixtures reject a commented-out step, `run: "true"`, `if: success() # if: always()`, `shell: true {0}`, `working-directory: /tmp`, the step moved above the cache steps, a `lake-` key on an elan path (a quoted key, a quoted `key` name, or a `>-` key), `Actions/Cache` with `Restore-Keys`, `actions/Cache` with the cleanup step between the lake steps, `restore-keys` on the bubblewrap step, and the quoted, spaced, explicit, and mixed-case spellings of `restore-keys` on both elan steps.
- [ ] `mitos-gate workflow pins` and `gate/cache-logs-test.sh` pass in CI (no local toolchain or `mitos-gate` binary). Round 1: the real `land.yml` matched `LandPins`. Shard 0 failed because the path mutation still searched for the old block-scalar line `            ~/.elan`. The elan path is the plain scalar `path: ~/.elan`.
- [x] run-log record written
