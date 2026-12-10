# Agent footers and watcher visibility

goal: Codex, Cursor and Antigravity can sign their own GitHub posts, and the watcher reports their comments from outside the current session.
statement: none (repository tooling)
touches: CLAUDE.md, .claude/README.md, .claude/hooks/pr-state{,.test}.sh, .claude/hooks/check-no-session-link.sh, .claude/scripts/lib/comment-voice.jq, .claude/scripts/watch-github{,.test}.sh, .claude/scripts/watch-own.sh, .claude/scripts/pre-pr-check{,.test}.sh, .claude/scripts/open-pr.test.sh, .claude/skills/kitimark-mode/{SKILL.md,references/root.md}, .agents/skills/kitimark-mode/{SKILL.md,references/root.md}, .agents/scripts/agents-roster.tsv, tasks/502-watch/HANDOVER.md
must_not_touch: plan/, gate/, gate-test/, .github/, core/, statements.lock, models.lock
checks: watch-github.test.sh, pr-state.test.sh, pre-pr-check.test.sh, open-pr.test.sh, check-no-session-link.test.sh, gh-api-rest.test.sh, sourced-bash.test.sh, agents-skills.py check, runlog
budget: 8 iterations · 90 min wall · tokens not counted
escalation: fixture replay → GitHub REST read → split if needed

## Context

#629 is the attribution rule. #501 is the watcher event filter that hid agent posts when the
agents used the shared Claude footer. #800 and #801 described app-aware issue comments and
closed before merge. The active readers are the shell watcher and the PR status hook. GitHub's
REST issue comments identify Codex as `chatgpt-codex-connector`, Cursor as `cursor` and Antigravity
as `antigravity-for-github`. Live Cursor comments can use `cursor[bot]`.

## Design

- The attribution rule lists one exact footer per posting tool. The PR body checker accepts
  all four, checks the existing separator, and rejects extra attribution or private links.
- The hook and watcher use the same classifier on the issue-comment feeds. An explicit null
  app on the owner's account means owner speech. Valid app slugs mark agent comments under
  the owner's account. A matching bot account can also speak for a recognized outside app.
  A missing app field preserves historical suffix recognition under the owner's account.
- The watcher prints other agents' issue and PR conversation comments with their ids and app
  slugs. `watch-own.sh <state-dir> comment <id>` records an issue comment for this session.
  The watcher keeps those ids across re-arms. The status hook reads app classification
  for unanswered comments. The id journal belongs to a watcher state directory.
- In the first-poll scan and the status hook, a valid Claude or Cursor app comment can answer
  without a footer. Codex and Antigravity use their own footer or the historical Claude footer
  to answer. Recorded issue comments can answer in the watcher scan. Inline comments and
  submitted reviews use the legacy owner-account classification with the recognized footer
  lines because those routes omit app metadata.
- Scope includes typed owner text with a pasted footer, unrelated accounts and bot comments,
  unknown and malformed app metadata, and own id suppression across polls. The watcher is an
  observation tool. GitHub account authentication and merge decisions sit outside this change.

## Done when

- [x] All listed checks pass locally.
- [x] A read-only replay of the REST issue comments on #336, #504 and #505 emits one event for
  each posting app. A second poll emits zero duplicates.
- [x] A run log records the attempt.
