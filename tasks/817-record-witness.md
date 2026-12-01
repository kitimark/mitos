# Witness PR comments as commit statuses

goal: Record a known app's author or verdict and the owner's typed land or hold word on the named commit.
statement: OnlyTheWitnessWrites, FactIsOnItsCommit, WitnessRoundTrip, WitnessOnlyKnownApps, WitnessFits, RowCapRefuses
touches: gate/lake-no-cache-check.py, docs/process.md, gate/Main.lean, gate/MitosGate/Ledger.lean, gate/MitosGate/Ledger/Witness.lean, gate/MitosGate/LedgerCli.lean, gate/MitosGate/Workflow/RecordPins.lean, gate/MitosGate/Workflow/AppTokenPins.lean, gate/MitosGate/Workflow/CiPins.lean, gate/MitosGate/Workflow/Pins.lean, gate/app-token-input-contract.sh, gate/app-token-input-contract.test.cjs, .github/workflows/record.yml, .github/workflows/ci.yml, .github/scripts/record-read.py, .github/scripts/record-write.sh, .github/scripts/record-write.test.sh, .github/scripts/record-fixtures.py, .github/scripts/app-token.test.sh, this file, ops/runs/
checks: lake build, imports, lock, kernel audit, workflow pins, positive Lake cache-policy inventory, isolated record fixture suite, app token input contract, core check, paranoid comparator, run log, pre-PR review

## Design

The owner granted the existing updater app commit-status write permission. The workflow uses the main-only trusted environment for its writer and checks out the triggering main commit in both jobs. The first step after checkout captures a missing app field from an unchanged REST comment, before toolchain setup. An explicit null in the creation event selects the typed-speaker path. The owner account must match. Bare land and hold words resolve against branch activity at comment time. A land word naming a SHA resolves its argument. The Lean classifier requests history only for a recognized owner word. Scheduled runs examine open PRs. Dispatch accepts a comment ID.

The read job also waits for earlier runs of this workflow to finish before releasing a plan. GitHub numbers runs consecutively. A completed successful first-attempt automatic main run has already checked its predecessors. An unread interval or a timeout fails the new run. Only first attempts can write. This orders witness jobs without replacing a pending delivery. The sweep filters exact previously witnessed rows before batching the remaining work. The writer independently counts case-insensitive contexts on complete bounded status pages immediately before posting and skips an identical witnessed comment on replay. GitHub controls visibility of API reads and accepts writes by other status producers independently.

library: Ledger uses Lean.Data.Json for canonical serialization, Init's Option.map_eq_some_iff for the commit projection, List operations on the chain, and Nat.not_lt.mpr for the bound. Witness reuses Option.any_eq_true and Apps.find?_spec for membership, Speech's timestamp, head and Markdown readers, Outside.claim? for existing authors, and Provenance.actualOk for model validation. The audit calls Lean.Util.CollectAxioms. The CLI uses SpeechCli's existing GitHub comment and activity decoders, Lean JSON, List.find? and List.mergeSort. The workflow modules compare decoded nodes with Workflow.PinNode.same and keep the existing AppTokenPins and CiPins soundness theorems. The gate's current import table permits Init, Std, Lean and MitosGate.

`record render PR APP FILE` takes a JSON protocol object and prints a checked fence. `record witness EVENT` prints one status write or JSON null. An eligible record that cannot be admitted exits nonzero. `RECORD_PUSHES` supplies activity as the existing five-column TSV for owner words. `record fold PR REPO BOT_ID FILE` consumes an offline array of REST statuses, using GitHub's status URL for the commit, and prints one pull entry with the newest witnessed author and verdicts in comment order. The caller supplies the bot's numeric ID from GitHub. Word rows have their own contexts. Land still uses its current provenance source.

The read limit is 499 open PRs, 1,999 comments per PR, 1,999 branch activity rows and 128 proposed writes per run. The sweep reports its deferred count and the next sweep can advance after those 128 rows have been written. The writer reads complete status listings of up to 9,999 rows and refuses a new row when the named context already has 900. At the same commit, context and comment URL the writer refuses a conflicting row. Within the requested PR, equal comment IDs with disagreeing fact data fail the offline fold. The ordering check reads at most ten 100-run pages per poll and waits at most 30 ten-second intervals.

## Acceptance

- [x] All six statements have a kernel-checked theorem in the audit.
- [x] The implementation has a builder run log.
- [ ] Owner validation of GitHub delivery metadata, latency, creator identity, typed words and secondary rate limits on the deployed workflow.
- [ ] Independent Opus review at xhigh and owner merge.

The writer scope and the owner decisions are recorded in [#817](https://github.com/kitimark/mitos/issues/817) and the [accepted synthesis](https://github.com/kitimark/mitos/issues/744#issuecomment-7305491188).

## Schedule repair

The cron event supplies the schedule. The reader builds its repository and numeric owner identity from GitHub's runner variables. When the event also supplies repository metadata, both sources must agree. Created comments and dispatch still require the event repository. [Schedule event](https://docs.github.com/en/actions/reference/workflows-and-actions/events-that-trigger-workflows#schedule) · [Runner variables](https://docs.github.com/en/actions/reference/workflows-and-actions/variables)

`record witness --sweep EVENT` checks posting authority before interpreting a record. For an explicitly refused record it returns the JSON string `"refused-record"`. The reader logs the PR and comment numbers and continues. An unresolved explicit owner argument can be refused individually after reading its history. Missing evidence for a historical head, unread input, failed tools and conflicting status data still fail the sweep. The direct witness command keeps its nonzero refusal. The classifier reuses Ledger's authorization predicate and Speech's activity timestamps and commit resolution. Before consulting statuses, `record check-write REPO PR ID FILE` validates returned rows against the comment coordinates with the existing Ledger decoder and Lean JSON round trip.

The independent review failed head `23ee4b3` on the scheduled event shape. The offline regression starts with a cron-only event and includes a refused record followed by an admitted one. A new independent Opus xhigh review and the owner’s deployed trial remain pending. [Prior review](https://github.com/kitimark/mitos/pull/826#issuecomment-7316721891) · [Follow-up findings](https://github.com/kitimark/mitos/issues/837)
