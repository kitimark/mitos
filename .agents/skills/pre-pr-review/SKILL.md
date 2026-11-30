---
name: pre-pr-review
description: "Local review of a PR's committed head and draft body before the PR opens. Runs pre-pr-check.sh, then the drift, pin and scope reviewers and Comment Sicko, fixes what the diff created, files the rest in the PR's follow-up issue, and fills in the body's Local review section, the self-reported evidence of the review. At each later round head, it runs the drift lens again on the delta and the body, except after a rebase with no conflict and no body edit other than the `head:` line, which needs only the body check. A kitimark-mode builder runs it at step 3 of PR owners carry their PR (`kitimark-mode/references/pr-owner.md`)."
disable-model-invocation: true
---

# Pre-PR review

Review the draft before the PR opens, while a fix still costs no CI run, no paid bot review and no
round. Most minor findings on this repository's PRs could be seen in the PR's own diff before it
opened: doc drift, a new guard that no test pins, a leftover name, a scope list left open.

These reviews are inputs, not verdicts. No verdict line and no Provenance record event comes from
them, and the verifier at the reported head still runs (the **kitimark-mode** skill, `kitimark-mode/references/verdicts.md`, Verdicts).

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
   finding it prints, commit, and run it again until it prints no finding but `review` ones. The
   `review` kind reads the body's `## Local review` section, which step 5 writes. Exit 2 is a bad
   call or a missing ref, not a finding. If you judge a finding wrong, leave it and give the reason
   in that section.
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
   say so on its lens line in the `## Local review` section. A PR owner that is a subagent and
   cannot spawn, such as a Claude Code subagent, stops here instead. It returns to the root with
   exactly `pre-PR head ready <sha>`, the body file path and its worktree path. That is the only
   return before the PR opens (the **kitimark-mode** skill, `kitimark-mode/references/pr-owner.md`, PR owners carry their PR, step 3).
   The root spawns the three reviewers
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
5. Write the body's `## Local review` section (below). Then run
   `.claude/scripts/pre-pr-check.sh` again with the same flags, and every test script that the
   fixes touched, and add each command and its result to the section. The `review` kind now
   counts too: fix each finding and run the check again until it exits 0. Do not run the
   reviewers again.
6. Push the branch, then open the PR (the **kitimark-mode** skill, `kitimark-mode/references/pr-owner.md`, PR owners carry their PR,
   step 4). The body links the follow-up issue and holds the `## Local review` section.

## The Local review section

The PR body holds one `## Local review` section, after `## Verification`. Every host, Claude
Code, Codex, Cursor or another, fills it in this form:

```markdown
## Local review

Self-reported by the builder. It is an input to a verdict, not a verdict.

- head: <short SHA of the commit the reviewers read>
- host: <host>, <the builder's model>
- drift: <model and effort>, no findings
- pin: <model and effort>
  - <mutant>: red
  - <mutant>: stayed green, pinned in <commit>
- scope: <model and effort>
  - <finding>: fixed in <commit>
  - <finding>: filed in <issue link>
- Comment Sicko: skipped, the diff adds no comments
- commands:
  - `<command>`: <result>
```

- `head:` is the commit that the reviewers read, such as the one in `pre-PR head ready <sha>`,
  not the head after the fixes. It is an ancestor of the PR's head. After a rebase, name the
  rebased copy of that commit first, then the one the reviewers read, in parentheses.
- Each lens line names the model and effort that ran the lens. A lens that did not run says
  `skipped` and the reason. A lens that the builder applied itself (step 2) says so, with the
  builder's model.
- Under a lens, one item for each finding. It ends in `fixed in <commit>`, `filed in <issue link>`,
  or `left:` and the reason, for a finding you judge wrong. A lens with no findings says
  `no findings` on its line.
- Under `pin:`, one item for each mutant it ran, with `red` or `stayed green`. A green one also
  says where it was pinned or filed.
- Under `commands:`, each command of steps 1 and 5 with its result, such as `clean at <sha>` or
  `79 ok, 0 failed`. A `pre-pr-check.sh` finding that step 1 fixed goes here, with its commit.

The section is self-reported: it says what the builder ran and saw, and nothing checks it against
the runs. It does not replace a verifier's verdict. No verdict line and no Provenance record event
comes from it, and the verifier at the reported head still runs. The `review` kind of
`pre-pr-check.sh` reads only its form: the section, a `head:` line that names an ancestor of
`HEAD`, and the four lens lines, none of whose values starts with a placeholder: `<`, `not run`,
`pending`, `tbd` or `todo`.

## Later rounds

Steps 1 to 6 run once, before the PR opens. At each later round head (a rebase, a fix round or a
conflict resolution), the PR owner runs the drift lens again before it reports that head, except
after a rebase with no conflict (see **Body check**). Run it before the push where you can, so that
its fixes share the push.

- **Input.** The delta since the head that the drift lens last read (the fix commits, and each
  file where a conflict was resolved), and the PR's current body in a file outside the worktree.
- **Body check.** Run step 1's command on the new head and that body. Its `body` kind checks only
  the links and the footer. Its `review` kind reports a `head:` line whose first SHA is no longer
  an ancestor of the head, as after a rebase (name the rebased copy first, as the section says).
  No kind checks any other SHA, a test count or a CI-state line in the body, so read those lines
  against the new head yourself. A rebase with no conflict and no body edit other than the `head:`
  line changes no content, so it needs only this check.
- **Drift reviewer.** Otherwise, run the drift reviewer as in step 2, with
  `references/drift-reviewer.md`, the head it last read and the delta. A PR owner that is a
  subagent and cannot spawn returns as in step 2, with exactly `drift head ready <sha>`, the head
  the lens last read, the body file path and its worktree path. The root spawns the drift reviewer
  and resumes the same owner with SendMessage and the report. A builder with no way to spawn and no
  root to return to applies the drift lens itself from `references/drift-reviewer.md`, as step 2
  says, and says so on the `drift:` line.
- **Fixes.** The PR is open, so **Rounds** decides which findings this round fixes and which go in
  the PR's follow-up issue. Do not run the lens again on its own fixes. Add the run to the
  `## Local review` section: an item under `drift:` with the head it read and its model, and its
  findings under that item, fixed or filed.
