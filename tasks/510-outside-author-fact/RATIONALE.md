# Rationale: an outside pull request's author comes from its opener app and that app's claim

## Problem

`/land` admits a pull request only through the `mitos-provenance:v2` record in #586, and the
root types every author in it. For a Codex, Cursor or Antigravity pull request, that means a
Claude session writes the very fact that decides whether a Claude verdict is independent of the
author. It is also a hand step that blocks the pull request until the root gets to it. #505 was
refused once for that reason alone. #510 asks for a source that no Claude writes, that names the
head it covers, and that still fails closed.

These constraints shape the design:

- Every outside agent acts as the owner's login. All 246 pull requests have
  `user.login` = the owner, so the login names nobody.
- GitHub sets one identity from the token that an agent cannot choose for another agent:
  `performed_via_github_app.slug`. It is on the pull request's issue route and on each issue
  comment, and nowhere else: not on `pulls/{n}`, not on reviews, not on pushes.
- Pushes name only the owner, except Cursor's, which come from `cursor[bot]`.
- Footers are typed text. An Antigravity comment on #504 ends with the Claude Code footer.
- `PullFact`, `admitted`, `project`, `sourceGuard` and the `Land.Obs.Covered` proofs carry the
  admission theorems, and they should not move.
- Four gate pull requests that were open at design time (#630, #599, #637 and #643; #599 has
  since merged) edit `Snapshot/Obs.lean`,
  `Snapshot/Types.lean`, `SnapshotCli.lean`, `ProvenanceCli.lean`, `Speech`, `Snapshot.lean`
  and `Provenance.lean`. A design that edits fewer of them lands sooner.
- The hook has 15 s, two fetch rounds and two native calls of 1 s each.

## Usage (caller's view)

An outside agent posts one new comment through its own app after each push, and never edits
it:

````text
```mitos-protocol
{"v":1,"kind":"author","task":601,"head":"<full sha>","model":"<exact model id>"}
```
````

For that pull request, the root publishes only the verdict events, `{"number":601,"verdicts":[…]}`,
with `mitos-gate provenance render` as today. It writes no author.

The snapshot and the hook each make one call before anything else reads the record:

```lean
-- SnapshotCli.run, before Global is built
let resolved := records.map (provenanceOf owner · reads.toList)
-- ... Global.provenance := resolved.map (·.1), and a hold line names (·.2)'s reason

-- ProvenanceCli.finalValue
match Provenance.Outside.resolve ⟨owner, opener, comments, pushes⟩ entry with
| .ok f => ... Provenance.admitted (observation p paths pushes ids) f p.labels
| .error w => return value p.head true false w.name   -- e.g. "claim-without-model"
```

Onboarding a new agent is one row in `Apps.outside` plus its fixtures.

## Shape

**Data.**

- `Apps.App` is a slug, a provider, an `Account` (`owner`, or `bot login`) and a `Models`
  (`vendor`, or `harness`). It is one table with its row rules proved by `decide`.
- `Decode.PullRecord` is the decoded #586 entry, with `author : Option AuthorFact`. The wire
  allows a missing `author` key. `"author": null` stays malformed, so absence has one spelling.
- `Outside.Opener` is `app slug`, `hand`, `stranger` or `unread`.
- `Outside.Seen` is the owner, the opener, the issue comments and the branch pushes.
- `Outside.Why` names each hold, and `Why.name` is the string the hook prints.

**Flow.** `resolve : Seen → PullRecord → Except Why PullFact` returns the same `PullFact` as
today, so `authorOf`, `admitted` and `project` run unchanged downstream. That includes the
check that the author's head carries to the current head. The opener partitions the work:

- the `claude` app takes the record, whose provider must be `claude`;
- an outside app takes its own newest claim, and the record must be silent;
- anything else holds.

Each partition has one source, so there are not two ways to state an author (red flag: two
ways to do one task).

**What the types encode.**

- A vendor row's provider is canonical (`Apps.vendorIsCanonical`).
- A harness row's author always has a model (`harnessNamesItsModel`).
- A bot row's head was pushed by the bot (`botHeadWasPushedByTheBot`).
- A `claude` author comes only from the `claude` app (`claudeOnlyFromTheClaudeApp`).
- Every non-Claude author is exactly one unedited comment's claim, posted through the opener app
  (`outsideAuthorIsAClaim`).

Validation lives at the boundary, per boundary-discipline. `openerOf` turns the issue route
into an `Opener`, `claim?` turns a comment into a `Claim`, and nothing downstream sees JSON.

**Interface depth.** Callers see one function, one input structure and one reason type. Hidden
behind it:

- the app table and the account and model rules;
- the fence grammar, which reuses Speech's reader;
- the edit and slug guards, newest-claim selection and the witness;
- the record and claim exclusivity.

The public surface is no larger than the two CLIs need. `Global`, `Obs`, `Types` and `Speech`
do not change.

**What it deliberately does not do.**

- It writes nothing to #586.
- It reads no run log and no pull request body.
- It does not derive `Speech.apps` (that is deferred).
- It does not check who pushed a head through the owner's account, because GitHub does not say.

## Synthesis decision

Two candidates were judged:

- **Candidate A** derives the author from the opener app and the app's own claim comment, and
  changes `Reads`, `Obs` and `Speech`.
- **Candidate B** derives the provider from the opener app and the model from the run log, at the
  current head. It resolves before `Global`.

I built both against main at 357b41f:

- A type-checks with 11 `sorry` and does not build the two CLIs.
- B type-checks with no `sorry`, but its CLI glue is pseudocode.

Screening against the design red flags:

- A: an internal `Refusal` type that the callers discard (shallow), `Reads.opener` and `Obs`
  edits (information leakage into hot files), and `claimsDisagree` and `heads` (two ways to treat
  head movement, when `authorOf` already does).
- B: the run log as a source (split ownership, because any pusher writes it), and a stored author
  that "may agree" with the derived one (two ways to do one task).

Interface depth:

- **A** exposes resolution through `Obs` and `Reads`, so every snapshot reader sees the opener and
  claims. It also exposes a second refusal type next to `Why`, and needs `resolve` to take the
  observation for its own carry call.
- **B** exposes one call before `Global`, which is deeper: callers learn one function and one reason
  type. But behind that call it hides the wrong source.

The synthesis keeps B's one call and puts A's source behind it.

**Base: B's boundary.** `resolve` runs before `Global`, returns today's `PullFact`, and leaves
`PullFact`, `Obs`, `Types` and `Speech` untouched. This is the smaller surface. It overlaps #630, #599, #637 and #643 only in the two CLIs and
`Snapshot.lean`'s audit list.

**Source: A's.** The opener app, plus the app's own unedited single-fence claim. The claim binds
the head and the model, Cursor's head needs a `cursor[bot]` push, a record beside claims holds,
and a `claude` record on a `claude` pull request must have provider `claude`. A's source is
taken whole. It is what deletes the hand step while keeping the fact out of any other agent's
reach.

**Grafted from B:**

- the `vendor` or `harness` model rule;
- the `stranger` opener;
- the `number` guard and "a missing key is unread, never a hand" in `openerOf`;
- the digit rule, which refuses `auto` and `cursor`;
- a slug-agreement fixture, `speechAppsAreKnown`, instead of deriving `Speech.apps`.

**Simplified from A:** the newest claim decides, with no `standing` filter, no `heads`, no
`claimsDisagree` and no carry call inside `resolve`. The existing `authorOf` carry check and the
existing content-id code already handle a moving head. That removes a second head rule.

**Rejected from B:**

- **The current head.** A Claude push onto a Codex branch would be admitted as Codex work. That
  regresses from the hand record and fails #510's "moving heads".
- **The run log as the source.** Any pusher writes it, a Claude push included, and the files
  route truncates patches.
- **Antigravity as a vendor that ignores claims.** Antigravity can run Claude models, so `google`
  with no model would let a Claude-written pull request pass provider independence.
- **A stored author that "may agree".** It keeps the hand step alive.
- **`app = none` falling back to the record.** A hand-opened pull request has no identity to
  check.

**Rejected from A:**

- **Deriving `Speech.apps` now.** It changes Cursor's speech provider to `cursor` and
  how app comments answer, and it edits #637's files. It moves to a follow-up.
- **The `Reads.opener` and `Obs` changes,** not needed once resolution happens before `Global`.
- **`claimsDisagree` and `heads`,** as above.
- **The `Refusal` type,** which the callers discard anyway.

**Attacks, checked against the sketch.**

| Attack | Result | Pinned by |
|---|---|---|
| A typed claim (owner token, no app) | ignored, so `author-unclaimed` | `typedClaimIsIgnored` |
| A claim through the `claude` app, or another outside app, on a Codex pull request | ignored | `claudeAppCannotClaimACodexPull`, `anotherAppsClaimIsIgnored`, `otherAppsCannotClaim` |
| A claim through the right app from another login | ignored | `anotherLoginThroughTheAppIsIgnored` |
| An edited claim | ignored | `editedClaimIsIgnored`, `editsCannotClaim` |
| A claim for another pull request, a land record, two fences, a list item beside the fence | ignored | `claimForAnotherPullIsIgnored`, `landRecordIsNotAClaim`, `twoFencesAreRefused`, `aListItemBesideTheFenceIsRefused` |
| A Claude footer on an outside claim | no effect on identity | `theFooterIsNotIdentity` |
| A Claude push onto a Codex or Antigravity branch | the claim's head no longer carries, so it holds | `aPushAfterTheClaimLeavesNoAuthor` |
| The same, then the outside agent claims the new head | **succeeds**: GitHub records the owner as the pusher | rule only (PR 2); see residue 1 |
| A Claude push onto a Cursor branch, then a Cursor claim of it | `claim-head-not-the-bots` | `cursorClaimAtAPushByTheOwnerAccountHolds`, `botHeadWasPushedByTheBot` |
| An older favorable claim after a newer one | the newest decides | `anOlderClaimDoesNotOutliveANewerOne`, `aNewerRefusedClaimIsNotSkipped` |
| Cursor or Antigravity running a Claude model, honestly reported | `claim-model-refused` | `claudeFamilyClaimIsRefused`, `outsideModelIsNeverClaude` |
| The same agent leaving the model out | `claim-without-model` | `cursorClaimWithoutAModelHolds`, `antigravityClaimWithoutAModelHolds`, `harnessNamesItsModel` |
| The same, reporting a non-Claude id | **succeeds** | owner setting; see residue 2 |
| An alias, placeholder or mode as the model (a bare family name, `unknown`, `auto`, `cursor`) | `claim-model-refused` | `aliasPlaceholderAndModeClaimsAreRefused` |
| A lying run log | no effect: the run log is not an input | by construction |
| The root hand-writes an author for an outside pull request | `record-beside-claims` | `recordBesideClaimsHolds` |
| The root records an outside author on a `claude` pull request | `record-not-claude` | `claudePullWithAnOutsideRecordHolds` |
| A hand-opened, other-login or unknown-app pull request | holds | `handOpenerHolds`, `strangerOpenerHolds`, `unknownAppHolds`, `withoutAnAppNothingIsAnAuthor` |
| The opener read fails, or has the wrong `number` | `opener-unread` | `unreadOpenerHolds`; the `number` and missing-key cases of `openerOf` are native tests in the build PR |
| An author-less entry published while main cannot decode one | the renderer from main refuses it; hand-made bytes make every pull request hold | deployment order; see residue 6 |
| Old `pr-state.sh` with the new main tool | every candidate holds `opener-unread` in that session only | deployment order; see residue 7 |
| The hook's 15 s budget | one more parallel read per candidate in round 2; still `12 < 15` s; an overrun gives `native-timeout` | budget line unchanged; the build measures it |

**Checks I ran on the synthesis.**

- **Build.** The full closure built with plain `lean` v4.35.0 against main 357b41f: `Snapshot`
  and its axiom audit, `SnapshotCli`, `ProvenanceCli` and `ProvenanceProviderTest`. There is no
  `sorry` and no `admit`. `OutsideFixtures` took 106 s (one run).
- **Mutants, statement layer.** Seven mutants were applied to the full sketch: `edit`, `slug`,
  `witness`, `harness`, `beside`, `task` and `digit`. All seven are killed. Five are killed by
  `Outside.lean`'s own theorems, `task` only by the fixture `claimForAnotherPullIsIgnored`, and
  `digit` by `ModelIdentity`'s theorem and its kernel fixture.
- **Mutants, fixture layer.** `Outside.lean`'s statements were removed first, so only fixtures
  can kill a mutant. A control with no mutant built (103 s). Eleven mutants were run, and all 11
  are killed, each by a failed kernel check at a named fixture: `edit`, `slug`, `login`,
  `witness`, `harness`, `beside`, `task`, `outsideModel`, the `claude` record provider, `newest`
  and `nested`. The [task file](../510-outside-author-fact.md)'s Cheat cases table names the
  fixture that kills each one. Every
  figure is from one run, and the builds ran one at a time. Three builds in parallel ran out of
  memory.
- **REST.** I re-read #559, #505, #504, #534 and #535, and the issue route of all 246 pull
  requests.

## Tradeoffs accepted

- We accept one claim comment per push in exchange for a fact that no other agent can write.
  Each claim starts the `land.yml` and `land-protection.yml` runs that every owner-login comment
  starts.
- We accept that Antigravity must name a model, stricter than the #470 and #504 records, in
  exchange for refusing a Claude-written pull request that would otherwise pass as `google` with
  no model.
- We accept that a hand-opened pull request holds, even one a local session opened with the
  owner's token, in exchange for never trusting a token that no app names. There are none today.
- We accept a second app list (`Speech.apps`) for now, pinned by `speechAppsAreKnown`, in
  exchange for not touching Speech while #637 is open.
- We accept that the fixtures live in their own file, as `Provenance/Fixtures.lean` does. They
  need `Provenance.admitted` and the #488 fixture, and their 106 s kernel check would otherwise
  sit on every CLI build.
- We accept the slug, not the numeric app id, as the identity for now. Both are on the route,
  and the id is a follow-up.

## Alternatives considered

- **A workflow that writes the author into #586 on each push.** It keeps one source, the record.
  But it needs a new writer with issue-write rights, in `.github/`. It still needs the same claim
  to learn the model, and it exposes a second writer of #586 to every reader (split ownership).
  It lost on depth: it adds a writer and hides nothing that `resolve` does not.
- **Provider from the opener app, head from the current head, no claim** (candidate B's head
  rule). It has the smallest surface, but it cannot tell an outside push from a Claude push
  through the owner's account, so it attributes Claude work to the outside agent.
- **A PR-body marker.** Anyone with the owner's token can edit the body, and the pulls route names
  no app. So it names nobody.

## Open questions and risks

Surviving residues, each failing closed or bounded as stated:

1. Can Codex or Antigravity claim a head that someone else pushed through the owner's account?
   Yes. GitHub records the owner as that pusher. Only PR 2's rule ("Claude never pushes onto an
   outside branch; a takeover is a new `claude` pull request") stops it. Cursor is covered by the
   witness, except that a later `cursor[bot]` push on top of a Claude commit is witnessed and
   carries, so only PR 2's rule covers that case.
2. Will a harness that runs a Claude model report a non-Claude id? The code cannot tell. The owner
   can pin the model settings ([OWNER-CALLS.md](OWNER-CALLS.md), call 3). Admission still needs a
   Claude PASS, so a review still happens. But its independence from the real author is then not
   guaranteed. A Claude model under a vendor-prefixed id, such as one that starts with
   `anthropic.` or with another prefix before `claude`, is not refused either. The refusal is the
   family key plus a lowercase prefix test, and such an id passes both. Today's hand-record path
   has the same gap. `outsideModelIsNotClaude` states only that an outside model has no Claude key.
3. Who can make the app post or push? Anyone who can trigger `cursor[bot]` makes claims as
   Cursor. That identity is true, but the content follows the trigger. This is the owner's setting.
4. Could a slug be reused by another app? Slugs are unique on GitHub. Pinning the numeric id is a
   follow-up.
5. Any holder of the owner's token can delete or edit a comment. Deleting or editing the newest
   claim can revive an older claim by the same app at the same head, because an edited claim is
   ignored. The older claim's head must still carry, so this rolls back to a claim the app really
   made.
6. Hand-formatted author-less bytes published before PR 1 would make every pull request hold. The
   renderer from main refuses them, and the rules forbid hand-formatting.
7. A session whose checkout predates PR 1 holds every candidate in its hook until it refreshes.
   `/land` and the snapshot are not affected.
8. Is 1 s enough for the native hook call that now parses outside threads? The build measures it.
   An overrun holds.
9. The kernel fixtures add about 106 s to the gate build (one run).

## Next implementation step

Start PR 1 from main by copying [`sketch/`](sketch/) into `gate/`. Its `SnapshotCli.lean` and
`Snapshot.lean` already carry #599's changes, merged with this design's hunks
([`sketch/CHECK.md`](sketch/CHECK.md), "Main moved: #599"), so copy them like the rest, after a
check that main's two files have not changed since ed7567d. If they have, apply the design's hunks
to main's copies instead. Then resolve the reshape flags in the task file, add the two fetch lines
and the native controls, migrate `provenance-provider-mutants.py` and `provenance-transport-test.sh`
(the task file's Decoder consumers), and run the check matrix.
