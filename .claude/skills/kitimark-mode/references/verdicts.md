# kitimark mode: Verdicts

A verifier and the root read this file, and so does a PR owner or an Implementor that resolves a
conflict or merges, and an Implementor before it opens a PR, for its Outside authors bullet (the
table under the opening of `SKILL.md`). A section named without a file is in this file or in
`SKILL.md`.

The model, effort, author-claim and provenance admission rules below apply to the protected
route. For an ordinary PR, Land checks the frozen PR-local review and owner approval. The hook shows the hold reason or eligibility for the queue. Land selects the queue front from the full snapshot. A legacy verdict, outside author claim or green check cannot authorize ordinary admission.

- The root spawns a verifier at the head each PR owner reports, or at the head that follows its
  `/no-comments` pass (see `references/root.md`, Needs you means assigned to the user). The exception is a wording-only
  change from an author with a known reported model. Only an agent that did not write the code
  gives a verdict. CI, bot reviews and the root's own reading are inputs to one.
- A wording-only change alters no behavior. It edits prose, comments or typos. It edits no code,
  script, spec, lock, workflow, skill rule or hook, and no line of a plan row or a task file that
  sets a type, a statement, a rule or a cut line. The root confirms that from the diff. A
  wording-only change from an author with a known reported model needs no verdict. A green `gate`
  at its head takes the place of one in the merge rule below. Only the trusted Claude root, acting
  as a different giver from the author, can supply this classification. It does not depend on the
  root's model or effort. An author with an omitted model still needs an independent PASS.
- Every PASS that counts must stand at the head and come from a giver other than the author.
  A recognized Claude verifier from another model family supplies the other-family PASS, even
  when the author also used Claude. Opus and Sonnet are the default pairing. Fable, when the owner
  asks for it (see Roles), is also a distinct family. This Claude check does not consult effort.
  For a reported Claude author, a known, reported OpenAI GPT model with known actual effort can
  also supply that PASS at any criticality. Each recognized exact OpenAI GPT model ID is its own
  family. A different known GPT model can supply the other-family PASS for a known GPT author
  when the verifier's actual effort is known.
- A trust-infrastructure change, a spec change or the `spec-approved` label also requires a
  top-tier PASS at actual effort `xhigh` or `max`. Claude Opus qualifies even when the author is
  Opus. A GPT verifier must qualify for the other-family model rule and appear on the GPT
  top-tier list in `gate/MitosGate/ModelIdentity.lean`. The sole entry is `gpt-6.2-astra`.
  The owner merges each addition. For critical work by an Astra author, Opus supplies the
  critical witness.
- The two requirements can use the same verdict or different verdicts. On critical work by an
  Opus author, Sonnet can supply the other-family PASS and another giver's Opus can supply the
  top-tier PASS. A known GPT PASS can also pair with that Opus verdict. One qualifying Astra
  verdict supplies both for a reported Claude author or an author who used a different known
  GPT model, such as Sol. One qualifying Opus verdict supplies both for a Sonnet or GPT author.
- An author whose actual model is null may instead use provider independence. Such an author
  comes only from an outside app's claim that leaves the model out. Only an app whose row in
  `gate/MitosGate/Apps.lean` allows that may leave it out, and that row's provider is `openai` or
  `google`. Today only Codex (`openai`) has such a row, so a Cursor or Antigravity claim names its
  model (see Outside authors). The null-model author still needs a standing accepted actual
  Claude PASS from another giver and provider. Critical work and `spec-approved` still need an
  actual Opus PASS at `xhigh` or `max`. The model stays null. Same-provider, null-Claude and
  noncanonical unknown authors hold. A missing or unknown value never supplies a required fact.
- For protected PRs, snapshot and `pr-state.sh` apply these rules through the same main-built provenance decoder.
  A standing FAIL or HOLD blocks admission. Claude and Codex share the owner's account and
  self-report the runtime model and effort. Evidence of who posted does not establish either.
  Requested settings supply no missing facts.
- A verdict covers one head. A later head keeps it only when the later head only rebases, which
  means both of these hold. First, every push to the PR's branch since the verified head is a
  force-push by `mitos-pr-updater[bot]`, the first one from the verified head and each later one
  from the commit the one before it left, up to the current head. Second, the two heads have the
  same content id. An owner's push in between stops the carry even after the updater rebased it,
  because the content id binds where a hunk applies only within one merge-base (#83).
  `mitos-gate carry` decides both, and only its exit 0 carries the verdict: `gh api --paginate
  "repos/{owner}/{repo}/activity?ref=refs/heads/<branch>&direction=desc&per_page=100"
  --jq '.[] | [.timestamp, .activity_type, .actor.login, .before, .after] | @tsv' |
  lake exe mitos-gate carry origin/main <verified-head> <head>`, with the branch and the head from
  `gh api repos/{owner}/{repo}/pulls/<pr> --jq '.head.ref, .head.sha'`. The activity route lists
  plain pushes too, which the PR timeline does not. Run the tool in a checkout of `origin/main`,
  never in the head being judged, because a head that edits the tool would judge itself. One such
  checkout is a worktree kept for the tool (`git worktree add --detach <dir> origin/main`, and
  after each `git fetch origin main`, `git -C <dir> checkout --detach origin/main`). Fetch the
  branch and the verified head first (`git fetch origin <branch> <verified-head>`), because the
  tool refuses a commit the clone lacks. The content id
  (`lake exe mitos-gate content-id origin/main <head>`) covers the exact diff from the merge-base
  and where in its file each hunk applies. It includes whitespace, because Lean reads indentation.
  A day file is an ordinary file in that diff. Git config does not change it
  (`gate/MitosGate/ContentId.lean`). Ids from different builds are not comparable, and `carry`
  computes both with one build. A carried head still needs its own green `gate`, because the base
  is not the same. No PR in a stack carries a verdict, because the updater skips stacks. A stack
  needs a verifier at every head after a restack. Any other new head needs a new verifier.
- A conflict resolution is new content, not a rebase. A PR owner that resolved a conflict lists
  each resolved file in its report. The verifier at that head reads each resolution as new code
  against both sides, and confirms that every check either side added survives it. A check that
  a resolution drops is a blocking finding (see Rounds).
- A verifier does not rerun the whole cheat corpus. It reads the `cheat-logs` artifact of the
  latest `ci` run at the head SHA whose `prove` job ran. A later label run skips `prove`. The
  verifier lists the runs with `gh run list --commit <head> --workflow ci.yml --json databaseId,conclusion`,
  then downloads the artifact with `gh run download <run-id> -n cheat-logs -D <scratch folder>`,
  so the logs stay out of its worktree. It uses the artifact only when that run's
  `Cheat corpus is rejected` step passed (`gh api repos/{owner}/{repo}/actions/runs/<run-id>/jobs`),
  because a failed corpus step leaves a partial set and `gh run download -n cheat-logs` does not
  say which attempt the files came from. Only the cases in that step's table are fresh, each with
  a full and a `--skip-lint` log. The table is in the `prove` job's log (`gh api
  repos/{owner}/{repo}/actions/jobs/<job-id>/logs`). On a PR, the table lists the cases of the
  head merged into its base. Locally, the verifier runs only the cases the change adds or edits,
  and the variants it builds to test a finding, with `lake exe mitos-gate cheats <case>...`. Like
  **Blocking only**, this rule applies in the playbooks too. Where Autopilot-full step 4 says
  verifiers re-run the gates, they read the cheat corpus from these logs.
- The root writes each verdict as a verdict line in a comment on the PR: the PR's catch-up, or a
  verdict comment where no catch-up carries it. Once the PR has merged, the verdict goes in its
  merged line, in a comment on the PR too (see `references/root.md`, Catching the user up). The verdict line starts with
  `PASS`, `FAIL` or `wording-only`. Then it names who gave the verdict, the short head it covers
  and the model that wrote most of the diff. Use the form
  `PASS <verifier-model>-<effort> at <short-head>, author <author-model>` for a passing
  verdict. Report the exact runtime model ID and effort. If either is unavailable, say so.
  Join multiple verdicts with `+`. At a head that only rebases, name the new head and use
  `carried from <short-head>` in the verdict line for the verified head. The root writes the
  new head and verdict line in one comment. For protected PRs, snapshot and `pr-state.sh` read verdicts from the
  Provenance record as described below. They never take an identity or verdict from this prose.
- How the root publishes the Provenance record is in `references/provenance.md`.
- **Outside authors.** Codex, Cursor and Antigravity open their PRs through their own GitHub Apps:
  `chatgpt-codex-connector`, `cursor` and `antigravity-for-github`. GitHub names that app on the
  PR's issue route and on each issue comment, from the token, so no other agent can set it. So
  a protected outside PR's author is its app's own claim, and the gate reads it from the PR's comments
  (`gate/MitosGate/Provenance/Outside.lean`). Once the PR is open, and after each later push to
  it, the outside agent posts one new comment through its own app, on the PR's conversation and
  not in a review:

  ~~~~
  Pushed the fix for the reader.

  ~~~mitos-protocol
  {"v":1,"kind":"author","task":<this PR's number>,"head":"<the 40-hex head it pushed>","model":"<exact model id>"}
  ~~~
  ~~~~

  - `task` is the PR's number, not its issue's. `head` is the full lowercase SHA that the agent
    pushed. The object has no other key.
  - `model` is the exact id of the model that wrote most of the PR's diff at that head, not only
    the last push, because the verifier runs on another model. Codex may leave the key out, and
    a `null` model makes the claim count for nothing. Cursor and Antigravity must name it, or the
    PR holds as `claim-without-model`. A Claude model, a bare family name, a placeholder such as
    `unknown`, a mode such as `auto`, or an id with no digit holds as `claim-model-refused`.
  - The comment has exactly one `mitos-protocol` fence, of tildes as above or of backticks. No
    line outside a fence starts a list item or holds a `<`. A footer does not change who the
    author is.
  - The agent never edits the comment, because an edited claim counts for nothing. The newest
    claim by comment id decides, and a refused newest claim is not skipped for an older one. Its
    head must carry to the PR's head, as any author's head must. So a push after the claim, other
    than the updater's rebase, leaves no author until a new claim names the new head.
  - A Cursor claim's head must be the head of a push by `cursor[bot]`, or the PR holds as
    `claim-head-not-the-bots`.
  - A claim counts only from the owner's login, or from `cursor[bot]` for Cursor. A claim typed
    with no app, sent through another app, posted from any other login or written for another
    PR is ignored. With no claim the PR holds as `author-unclaimed`. A PR that no known app
    opened holds too.
- **Claude never pushes onto an outside branch.** GitHub shows the owner as the pusher of a Codex
  or Antigravity push, so the outside agent could claim a head that Claude wrote. Only the
  outside agent and the updater push to an outside PR's branch. A round, a rebase or a fix on an
  outside PR goes to its outside agent, and starting that agent stays with the user (see Outside
  the repo). Claude work on that task goes in a new PR that the `claude` app opens.
- Protected PRs retain the following merge checks at their current head. It has a passing verdict, or it is a
  wording-only change from an author with a known reported model. Its `gate` is green. No review
  comment from the user is unanswered, as the comment routes in **Forge** show. It touches
  nothing the user keeps (see What stays with the user). `pr-state.sh` reports these checks on the protected PR rows it displays. It shows a `merge-ready #N` line, with the merge command pinned to the head,
  only when the first three hold and the shared structured-provenance admission passes the checks
  above. For that, it reads every comment and review of a PR with source verdict events. But it
  counts a footer post anywhere on the PR as the answer, so the comment-route read above still
  decides.
- The PR merges with rebase and merge, pinned to that head, through
  `gh api -X PUT repos/{owner}/{repo}/pulls/<pr>/merge -f merge_method=rebase -f sha=<head>` or the GitHub
  MCP merge tool with `expectedHeadSha`. `gh pr merge` fails in these sessions (see **Forge** in
  `.claude/skills/poteto-mode/playbooks/opening-a-pr.md`). A PR owner that is still running
  merges it, as in Autopilot-full step 5. Otherwise, the root makes that one call. A PR that is
  part of a GitHub stack merges through the asynchronous endpoint instead (see `references/stacks.md`, **Stacks**).
- A failed verdict goes to a fresh PR owner with the findings. On an outside agent's PR, it goes
  to that agent.
