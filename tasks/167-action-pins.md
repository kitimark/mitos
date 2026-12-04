# 167: pin GitHub Actions to commit SHAs

phase: ci
goal: Every third-party `uses:` is a full commit SHA with its version tag in a trailing comment, `gate` refuses any other shape, and Dependabot is the only updater of those lines.
statement: none (tooling task)
touches: .github/workflows/, .github/actions/setup/action.yml, .github/dependabot.yml, .github/scripts/check-pins.sh, .github/scripts/check-pins.test.sh, .github/scripts/cheat-shard.test.sh, .github/scripts/cache-key.test.sh, gate/MitosGate/Workflow/{LandPins,ProtectionPins,AppTokenPins}.lean, gate/workflow-pins-check.py, gate/cache-logs-test.sh, gate/cache-logs-mutations.py, tasks/167-action-pins.md, tasks/168-lean-cache-keys.md, tasks/P3-001-ci-first.md, tasks/CI-680-gate-needs-checks-split.md, tasks/GA-Q3-workflow-pins.md, tasks/P1-020-land-merge-workflow.md, tasks/P2-012-ci-wiring.md, ops/runs/
must_not_touch: statements.lock, models.lock, core/, eval/cheats/, plan/, .claude/, docs/process.md
checks: check-pins.test.sh, cheat-shard.test.sh, cache-key.test.sh, shellcheck
budget: 8 iterations · 2h wall · null tokens
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

[#167](https://github.com/kitimark/mitos/issues/167). The issue body's round-0 sketch is superseded by the agreed design in the comments (the 2026-11-11 accept, then the five notes taken as written). The bounded producer pins for #336 already landed and are not this change. #168 has landed. This PR pins `uses` lines, and the nightly `resolve` step sets `pipefail` in its script where the deleted note said `shell: bash` supplied it. After #729 the cache steps live in the setup action, and this PR moves those `actions/cache` and `actions/cache/restore` lines from v4.3.0 to v6.1.0.

## Design

depth: build
revisit_when: none
modules:
- `.github/scripts/check-pins.sh` owns the line grammar, the self-test, the dependabot entry check, and tag resolution.
- `.github/scripts/check-pins.test.sh` owns the failing unpinned case and the live tag lookups.
- `.github/dependabot.yml` owns the monthly github-actions group.
- The workflow and composite files own the pinned `uses:` lines. Inputs stay as they are.
- The workflow pin expectations own the same commit SHAs the decoded `uses:` values now have. A trailing comment is not part of that value.
types: a third-party value is `owner/repo[/path]@<40 lowercase hex> # vX.Y.Z`. A local value is `./.github/actions/<name>`.
statements: none
library: none applies: the Lean edits replace action-pin string literals, and no library declares those commits
reuse: the run-log step's `BASE_REF` and `git merge-base` for the pull-request lookup. Dependabot's own comment form.
fixtures: an unpinned `@v4` tree, a short SHA, a missing comment, an uppercase SHA, a Docker ref, quotes, a missing tag, a wrong SHA with a right comment, a lightweight tag, an annotated tag, a sub-path action, a local path with one capital letter in `github` or `actions`.
cut_line: pin the lines, enforce the grammar on every `gate` run, resolve changed lines on a pull request, and add the Dependabot config. No change to permissions, cache keys, or the updater's rebase behavior.
deferrals: treating `dependabot[bot]` as one of ours in `watch-github.sh` stays an owner `.claude/` call. Nightly's dispatch on the branch is extra cover, not a merge condition. zizmor stays with its own issue.
owner_decisions: monthly rather than none. The review left that call open and the task asks for Dependabot, so the schedule is the monthly group from the agreed design, not the body's weekly auto-rebase. `rebase-strategy: disabled` keeps `rebase-prs.sh` as the only rebaser. No assignees.

The SHAs were read from each tag with the GitHub git ref API on 2026-11-29, then checked again with `git ls-remote`. Each tag object is a commit, and each action's `using` is `node24`.

| Action | Tag | Commit |
|---|---|---|
| actions/checkout | v7.0.1 | `3d3c42e5aac5ba805825da76410c181273ba90b1` |
| actions/cache and actions/cache/restore | v6.1.0 | `55cc8345863c7cc4c66a329aec7e433d2d1c52a9` |
| actions/upload-artifact | v7.0.2 | `cf430e030ddbb5b0abf93d22962f4752f3646cd9` |
| actions/download-artifact | v8.0.2 | `9000827ccba6bdab643e8b6fd33ac0654aef8333` |
| actions/create-github-app-token | v3.3.0 | `64ab729a6294000f5aa4a4bc0b73d1f32bc45510` |

## Done when

- [x] `check-pins.test.sh` passes, including the unpinned `@v4` refusal and the live tag lookups
- [x] every third-party `uses:` in `.github/workflows` and `.github/actions` is one of the commits above
- [x] `gate` runs the check immediately after checkout, with no `if`
- [x] run-log record written
