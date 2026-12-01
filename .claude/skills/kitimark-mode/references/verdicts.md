# kitimark mode: Verdicts

A verifier and the root read this file, and so does a PR owner or an Implementor that resolves a
conflict or merges, and an Implementor before it opens a PR, for its Outside authors bullet (the
table under the opening of `SKILL.md`). A section named without a file is in this file or in
`SKILL.md`.

- The root spawns a verifier at the head each PR owner reports, or at the head that follows its
  `/no-comments` pass (see `references/root.md`, Needs you means assigned to the user). The exception is a wording-only
  change from an author with a known reported model. Only an agent that did not write the code
  gives a verdict. CI, bot reviews and the root's own reading are inputs to one.
- A wording-only change alters no behavior. It edits prose, comments or typos. It edits no code,
  script, spec, lock, workflow, skill rule or hook, and no line of a plan row or a task file that
  sets a type, a statement, a rule or a cut line. The root confirms that from the diff. A
  wording-only change from an author with a known reported model needs no verdict. A green `gate`
  at its head takes the place of one in the merge rule below. An unknown author still needs the
  independent PASS even for a wording-only change.
- The verifier runs on the model that did not write most of the diff. A trust-critical PR also
  gets an `opus` verifier at `xhigh` or above at every head that needs a verifier, so an
  `opus`-written one gets two. Trust-critical means the PR needs `spec-approved` or touches a
  trust-infrastructure path (see What stays with the user). A verdict from the model that wrote
  most of the diff does not count as the passing verdict of the merge rule below. An
  `opus`-written trust-critical PR still needs its `opus` verdict, though. While no other model
  can verify, the PR gets no merge command, and its catch-up says to hold the merge. This applies
  to every PR. Snapshot and `pr-state.sh` use the same main-built provenance decoder. They require
  a known author, an accepted independent Claude PASS from another model family, and, for
  critical work, an independent Claude Opus PASS with actual effort `xhigh` or `max`. For an Opus
  author, these are two witnesses: a `sonnet` verifier gives the PASS from another family, and an
  `opus` verifier at `xhigh` or `max` gives the critical one. An outside GPT, Grok or Google
  review never supplies the Claude PASS. For a Sonnet author, or a known GPT or Grok author, one
  qualifying Opus review can supply both. The default verifier pairing is Opus and Sonnet, with
  no Fable. On a Fable run that the owner asked for (see Roles), Fable is its own model family
  for independence, so Fable and Opus, Sonnet or Haiku verify each other, and Fable does not
  verify Fable. A Fable PASS never supplies the critical Opus witness.
  An author whose actual model is null may instead use provider independence. Such an author
  comes only from an outside app's claim that leaves the model out. Only an app whose row in
  `gate/MitosGate/Apps.lean` allows that may leave it out, and that row's provider is `openai` or
  `google`. Today only Codex (`openai`) has such a row, so a Cursor or Antigravity claim names its
  model (see Outside authors). The null-model author still needs a standing accepted actual
  Claude PASS from another giver and provider. Critical work and `spec-approved` still need an
  actual Opus PASS at `xhigh` or `max`. The model stays null. Same-provider, null-Claude and
  noncanonical unknown authors hold. A null verifier model or unknown effort supplies no favorable
  fact.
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
  and the model that wrote most of the diff, such as `PASS opus-xhigh at 43fc333, author sonnet`.
  Each verdict is a model and an effort, such as `opus-xhigh`, and a `+` joins two of them, as in
  `PASS sonnet-xhigh +
  opus-xhigh at 43fc333, author opus`. At a head that only rebases, the comment names the new
  head, and the verdict line keeps the models, as in `PASS opus-xhigh carried from 43fc333, author
  sonnet`. The root writes the new head and the verdict line in one comment. This prose is for
  people. Neither consumer infers author identity, verdict identity or admission from it. The
  machine facts go in the Provenance record issue, as the next bullet says.
- How the root publishes the Provenance record is in `references/provenance.md`.
- **Outside authors.** Codex, Cursor and Antigravity open their PRs through their own GitHub Apps:
  `chatgpt-codex-connector`, `cursor` and `antigravity-for-github`. GitHub names that app on the
  PR's issue route and on each issue comment, from the token, so no other agent can set it. So
  an outside PR's author is its app's own claim, and the gate reads it from the PR's comments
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
- A PR merges when four things hold at its current head. It has a passing verdict, or it is a
  wording-only change from an author with a known reported model. Its `gate` is green. No review
  comment from the user is unanswered, as the comment routes in **Forge** show. It touches
  nothing the user keeps (see What stays with the user). `pr-state.sh` shows all four on each
  open PR's line. It shows a `merge-ready #N` line, with the merge command pinned to the head,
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
