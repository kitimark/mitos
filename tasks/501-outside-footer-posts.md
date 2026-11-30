# Outside footer posts (#501)

touches: .claude/scripts/watch-github.sh, .claude/scripts/watch-github.test.sh, .claude/hooks/pr-state.sh, .claude/hooks/pr-state.test.sh
checks: both shell suites, REST-only and sourced-bash checks, ShellCheck, plan-tasks, runlog, pre-pr-check, and one read-only watcher poll

## Design

This implements PR 1 and PR 3a of [the #502 sequence](502-watch/PR-SEQUENCE.md). The owner handoff makes one change to the sketch. An app slug identifies the app, but only a local record identifies a post from this session. After an issue-comment write succeeds, pass the returned decimal ID to the watcher in the same state directory as the monitor:

```sh
.claude/scripts/watch-github.sh "$state_dir" record-comment "$comment_id"
```

The recorder only appends to `posted-comment-ids`. It works while a poll holds the watcher lock and before the first poll. The report joins the recorded IDs to issue-comment event keys, leaving review and state-change keys in their own namespaces. Record an ID before the poll reports it. Restarting with the same directory preserves the records.

For a GitHub issue comment, a null app identifies the owner's words even when they quote the footer. An app post gets an agent notification unless recorded. Claude and Cursor app posts answer earlier owner words, as does another app's footer post. Other apps' footerless notes neither answer nor count as owner words. With the key absent, the footer distinguishes words from replies. Review comments and reviews retain their existing footer rule. A fresh unseeded monitor still starts with outstanding owner words. A seeded monitor or a later poll also reports new agent posts.

The prompt hook projects unanswered owner words from both its paged per-PR routes and its bounded repository feed. Local records suppress notifications in the watcher only. They cannot clear a human request, supply an author or verifier, or make an ineligible PR merge-ready. Both hook paths use the same classifier and refuse malformed app identities. No Lean definitions, gate rules or dependency pins change.

## Fixtures

The shell suites drive the watcher and the prompt hook with synthetic REST responses. The watcher records one Claude footer comment and reports the same text from another Claude session. It also covers Codex with and without a footer, typed footer quotes, the absent-key fallback, and seeded replay. The hook replays the recorded and unrecorded same-app posts beside two typed replies, one with a deliberately misrecorded ID. Both typed replies still hold the merge line. It also covers a malformed app, and both sources of the unanswered column. Test fixtures stay local.
