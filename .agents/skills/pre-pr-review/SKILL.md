---
name: pre-pr-review
description: "Local review of a PR's committed head and draft body before the PR opens. Runs pre-pr-check.sh, then the drift, pin and scope reviewers and Comment Sicko, fixes what the diff created, files the rest in the PR's follow-up issue, and names the review in the body. A kitimark-mode builder runs it at step 3 of PR owners carry their PR."
disable-model-invocation: true
---

# Pre-PR review

Review the draft before the PR opens, while a fix still costs no CI run, no paid bot review and no
round. Most minor findings on this repository's PRs could be seen in the PR's own diff before it
opened: doc drift, a new guard that no test pins, a leftover name, a scope list left open.

These reviews are inputs, not verdicts. No verdict line and no Provenance record event comes from
them, and the verifier at the reported head still runs (the **kitimark-mode** skill, Verdicts).

To use the **name** skill, read its `SKILL.md` (`.agents/skills/<name>/SKILL.md`) and follow it.

## Inputs

- **Head.** Every change is committed on the PR's branch, and `git status --porcelain` prints
  nothing. The reviewers read that commit, not the working tree. Push the branch, so the head
  survives a restart. A push with no PR starts no workflow.
- **Base.** `origin/main`, or the parent PR's branch for a PR in a stack.
- **Body.** The draft PR body in a file outside the worktree, written as it will be opened.
- **Task file.** The task's `tasks/` file, when the PR has one.

## Rubric

Each reviewer reads its rubric from `origin/main`, never from the head, so a PR cannot steer its
own reviewer: the `path_instructions` in `git show origin/main:.coderabbit.yaml`, and **Rounds**
in `git show origin/main:.agents/skills/kitimark-mode/SKILL.md`. Each report tags each finding
`BLOCKING` or `FOLLOW-UP` by that rubric.

## Steps

1. Run `.claude/scripts/pre-pr-check.sh --base <base> --body-file <body>`, plus
   `--task <task file>` when there is one. It reads the committed head, so commit first. Fix each
   finding it prints, commit, and run it again until it exits 0. Exit 2 is a bad call or a missing
   ref, not a finding. If you judge a finding wrong, leave it and give the reason in step 6's line.
2. Run the reviewers in parallel on the head and the body. Give each the head SHA, the base, the
   worktree path, the body file and the task file.
   - The drift reviewer, with `references/drift-reviewer.md`.
   - The pin reviewer, with `references/pin-reviewer.md`, and the build budget when the change
     needs a Lean build (the **kitimark-mode** skill, Working rules). Without a budget it builds
     nothing.
   - The scope reviewer, with `references/scope-reviewer.md`.
   - Comment Sicko, through the **no-comments** skill, with the head's diff against the base as its
     scope, in the PR's worktree. Skip it when the diff adds no comments. It edits that worktree;
     the other three read the commit, so its edits do not reach them.

   **Who runs them.** A builder that can spawn subagents spawns the four itself, with its own
   host's tool and models: spawn a subagent with your host's tool (Codex `spawn_agent`, Antigravity `invoke_subagent`, Cursor `Task`, Claude Code `Agent`); if none, run the steps one at a time. Inherit the parent model, or the host's default.
   With no subagent tool, read each reviewer file and apply its lens yourself, one at a time, and
   say so in step 6's line. A PR owner that is a subagent and cannot spawn, such as a Claude Code
   subagent, stops here instead. It returns to the root with exactly `pre-PR head ready <sha>`,
   the body file path and its worktree path. That is the only return before the PR opens (the
   **kitimark-mode** skill, PR owners carry their PR, step 3). The root spawns the three reviewers
   and runs the **no-comments** skill's steps 1 and 2. When an accepted flag needs a shape, or
   step 2 reported section banners, the root also runs that skill's architect sketch (its step 3),
   because the **architect** skill spawns. Then it resumes the same owner with SendMessage, the
   three reports, Comment Sicko's report, the flags that the root accepted and rejected, and the
   sketch. The owner restores each rejected deletion, makes the trivial fixes, implements the
   sketch (the **no-comments** step 4) and does its step 5 with no one to ask: it deletes, and
   reports each claimed constraint as open.
3. Fix every finding that the diff itself created in a file the diff touches, whatever its tag.
   Before the PR opens there is no round, so the "Blocking only" rule of **Rounds** does not apply
   yet. Fix each `BLOCKING` finding too, wherever it is, because it would hold the PR. A mutant that
   stays green gets the case that pins it, in the guard's test file. Commit the fixes.
4. Put each other finding in the PR's one `follow-up` issue (**Rounds**): a finding that `main`
   already has, one that a later plan row owns (into that row's task file or issue instead), and a
   `FOLLOW-UP` in a file the diff does not touch. Where an open issue already tracks a finding,
   link it and do not file it again. The scope reviewer lists those issues. File the issue now,
   with the topic milestone of the PR's work, the footer, and the branch in its body, and keep its
   id for your report. With nothing to file, there is no issue.
5. Run `.claude/scripts/pre-pr-check.sh` again with the same flags, and every test script that
   the fixes touched. Do not run the reviewers again.
6. Push the branch, then open the PR (the **kitimark-mode** skill, PR owners carry their PR,
   step 4). The body links the follow-up issue. Its `## Verification` has one line for this
   review:
   `local review at <short head the reviewers read>: <host>, drift <model>, pin <model>, scope <model>, Comment Sicko <model or skipped>; fixed N, filed M`.
   N counts the findings fixed in steps 1 and 3. M counts the findings in step 4, linked ones
   included.
