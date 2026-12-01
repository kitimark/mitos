# tasks/510-outside-author-fact.md

phase: none (topic milestone Provenance and verdicts)
goal: A pull request that an outside agent's GitHub App opened gets its author fact from that app's own claim comment, so the root writes no author for it, and the fact stays bound to an identity that no other agent can set.
statement: none locked (tooling task); new gate theorems `Apps.outsideIsSound`, `Apps.slugsDistinct`, `Apps.vendorIsCanonical`, `ModelIdentity.outsideModelIsNotClaude`, `ModelIdentity.outsideModelDiffersFromEveryClaudeJudge`, `Provenance.Outside.providerIsTheOpener`, `Provenance.Outside.claudeOnlyFromTheClaudeApp`, `Provenance.Outside.outsideAuthorIsAClaim`, `Provenance.Outside.outsideModelIsNeverClaude`, `Provenance.Outside.harnessNamesItsModel`, `Provenance.Outside.botHeadWasPushedByTheBot`, `Provenance.Outside.recordBesideClaimsHolds`, `Provenance.Outside.withoutAnAppNothingIsAnAuthor`, `Provenance.Outside.otherAppsCannotClaim`, `Provenance.Outside.editsCannotClaim`, `Apps.omittedModelIsAnAbsentAuthor`, `Provenance.Outside.modelessOutsideAuthorIsAbsent`, `Provenance.Outside.reasonsFitTheHook`, and the kernel fixtures in `Provenance.Fixture.Outside`
touches: PR 1: gate/MitosGate/Apps.lean (new), gate/MitosGate/Provenance/Outside.lean (new), gate/MitosGate/Provenance/OutsideFixtures.lean (new), gate/MitosGate/ModelIdentity.lean, gate/MitosGate/Provenance/Decode.lean, gate/MitosGate/Provenance/Fixtures.lean, gate/MitosGate/SnapshotCli.lean, gate/MitosGate/ProvenanceCli.lean, gate/MitosGate/Snapshot.lean (import and axiom audit list only), gate/ProvenanceProviderTest.lean, gate/snapshot-fetch.sh, gate/snapshot-test.sh, gate/provenance-transport-test.sh, gate/provenance-provider-mutants.py, .claude/hooks/pr-state.sh (one fetch line), .claude/hooks/pr-state.test.sh, this task, one run record. PR 2: .claude/skills/kitimark-mode/SKILL.md, .agents/skills/kitimark-mode/SKILL.md (its rewrite, edited by hand), .agents/scripts/agents-roster.tsv (the rewrite's stamp), docs/process.md, this task, one run record
must_not_touch: statements.lock, models.lock, core/, eval/cheats/, .github/, gate/MitosGate/Provenance.lean, gate/MitosGate/Snapshot/Obs.lean, gate/MitosGate/Snapshot/Types.lean, gate/MitosGate/Speech.lean, gate/MitosGate/Speech/Comment.lean, gate/MitosGate/Land.lean, the source schema and its version, the record version, archived records, the #586 record bytes
checks: full gate build with the axiom audit, provenance transport, provenance legacy and snapshot tests, provenance hook test, provider test and its mutants, pr-state test, Land, Speech, Shadow, carry, imports, lock, runlog, agents-skills (PR 2), `cd core && lake check`, `lake comparator --paranoid`, hosted CI at the head
budget: PR 1 60 iterations · 4h wall · tokens unmetered; PR 2 20 iterations · 1h wall
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

Issue #510, part of #179. Today `/land` admits a pull request only when the root has written
its author into the Provenance record issue (#586), as `mitos-provenance:v2`. The record holds
ten outside authors, all merged: Codex #336, #484, #488, #491, #494, #496 and #499 (`openai`,
no model), Antigravity #470 and #504 (`google`, no model), and Cursor #505 (`cursor`,
with its reported model). #505 was refused once only because nobody had written its entry.

What GitHub gives, read over REST for this design:

| Route | App field | Notes |
|---|---|---|
| `GET issues/{n}` and the issues list | `performed_via_github_app.slug` names the app whose token opened the pull request | All 246 pull requests have `user.login` = the owner. Openers: `claude` 162, `cursor` 43, `chatgpt-codex-connector` 37, `antigravity-for-github` 4, no app 0. |
| `GET issues/{n}/comments` | `performed_via_github_app.slug` on each comment; `updated_at` moves on an edit | Reactions do not move `updated_at` (two comments checked: reacted 3 s later, `updated_at` = `created_at`). |
| `GET pulls/{n}`, review comments, reviews | none | Cannot name an app. |
| `GET activity?ref=...` | none; `actor.login` is the pusher | Codex and Antigravity push as the owner. Cursor pushes as `cursor[bot]`. |

Real shapes:

- #559 (Codex): pushes by the owner, then updater force pushes. Comments through
  `chatgpt-codex-connector` and through `claude`. No Codex comment after the last push.
- #505 and #534 (Cursor): every push by `cursor[bot]` (plus updater force pushes on #534).
  Comments by `cursor[bot]` through `cursor`.
- #504 (Antigravity): pushes by the owner. Its comments already say "Ready ... at `<head>`".
  It edited one of its own comments.
- #535 (Antigravity): no comment through `antigravity-for-github` at all.

On 2026-11-30 six outside pull requests are open: #721, #729, #730 and #735 through the Cursor
app, and #736 and #737 through the Codex app. Every other outside pull request is merged or
closed. After PR 1 merges, #721 and #729 hold as `record-beside-claims`, because they have authors
in the live provenance record and the apps will post claims for them. They stay held until those
record authors are dropped and the apps post claims (PR 2 brings the rules).

Two designs were compared (see
[`510-outside-author-fact/RATIONALE.md`](510-outside-author-fact/RATIONALE.md)). This file is the
synthesis.

## Design

depth: build. The sketch under [`510-outside-author-fact/sketch/`](510-outside-author-fact/sketch/)
type-checks against main at 357b41f with plain `lean` v4.35.0 over the whole closure, `Snapshot`
and its axiom audit included. It has no `sorry`. Named fixtures and mutants are listed below.

revisit_when: re-check after #630, #599, #637 or #643 merges. Each one edits `SnapshotCli.lean`,
`ProvenanceCli.lean`, `Snapshot.lean`, `Speech.lean` or `Provenance.lean`. This design leaves
`Provenance.lean`, `Snapshot/Obs.lean`, `Snapshot/Types.lean` and `Speech` untouched so that it
rebases over them.

library: `gate/MitosGate/Imports.lean` closes the gate layer to Init, Std, Lean and MitosGate, so
no touched Lean file imports Mathlib or Batteries. From Lean core, `Outside.claimed` takes the
newest claim with `List.maxOn?` (the first claim with the greatest id, `Init.Data.List.MinMaxOn`),
and `claimed_ok` uses `List.maxOn?_mem`. The sketch's hand-written `newest` and `newest_mem` are
gone. The other new code uses `List.any`, `List.all`, `List.find?` and `List.filterMap` from
`Init`. The rest stays hand-written because no library has it: the app table, the claim reader
and the reasons. No refactor-first row applies.

#599 merged after 357b41f, on 28 November. It changed two of the files the sketch edits:
`SnapshotCli.lean` (`unread`, a new `noteJson`, and a `notes` list in `run`'s output) and
`Snapshot.lean` (two imports and seven names in the audit list). The sketch's copies of those two
files were first main at 357b41f plus this design's hunks, and copying them over main would have
undone #599. They now carry the three-way merge, so the build copies all ten sketch files over
main. [`sketch/CHECK.md`](510-outside-author-fact/sketch/CHECK.md) gives the merge and the build of
the merged tree against main at ed7567d. If either file has changed on main since, the build
applies the design's hunks to main's copy instead. #599 also added `Snapshot.note`,
which `/land` uses to say why a pull request holds (#509). An entry that `resolve` refuses has no
fact, so its note names `entry`, not the `Why`. Whether the note names the `Why` is the re-check
that #599's merge leaves to PR 1.

### Caller usage

An outside agent, after each push to its own pull request, posts one new comment through its
own app:

````
Pushed the fix for the reader.

```mitos-protocol
{"v":1,"kind":"author","task":512,"head":"<the 40-hex head it pushed>","model":"<exact model id>"}
```
````

`task` is the pull request number. Codex may leave `model` out. Cursor and Antigravity must
name it. The agent never edits the comment, and it posts a new one after each later push.

The root publishes the pull request's record entry with `number` and `verdicts` and no
`author` key, using `mitos-gate provenance render` as today.

Both consumers call one function:

```lean
match Provenance.Outside.resolve ⟨owner, opener, comments, pushes⟩ entry with
| .ok fact => Provenance.admitted obs fact labels    -- unchanged admission
| .error why => hold why.name                       -- e.g. "claim-without-model"
```

`SnapshotCli.run` calls it before it builds `Global`, so `Global.provenance` stays a
`List PullFact`. `ProvenanceCli.finalValue` calls it before it computes content ids.

### Modules

| File | Topic | Lines (sketch) | Layout copies |
|---|---|---|---|
| `gate/MitosGate/Apps.lean` (new) | The GitHub Apps that open pull requests here: `claude` and one row per outside app, with the row rules proved by `decide` | 93 | `ModelIdentity.lean` (small table plus kernel facts) |
| `gate/MitosGate/Provenance/Outside.lean` (new) | Who authored a pull request, from its opener and its app's claim; `resolve`, `Why` and their statements | 450 (155 definitions, 295 proofs) | `Provenance/Decode.lean` |
| `gate/MitosGate/Provenance/OutsideFixtures.lean` (new) | Kernel controls for `Outside`: each rule, each spoof, and the real #488, #505 and #504 shapes | 258 | `Provenance/Fixtures.lean` |
| `gate/MitosGate/ModelIdentity.lean` | Adds `outsideModel`, a model an outside app may claim, and its statements | +87 | itself |
| `gate/MitosGate/Provenance/Decode.lean` | `PullRecord` with an optional `author`; `actualOk` made public so a claim checks a model the same way as the record | +29 −10 | itself |
| `gate/MitosGate/Provenance/Fixtures.lean` | Migrates to `PullRecord`; adds the missing-author and null-author fixtures | +27 −5 | itself |
| `gate/MitosGate/SnapshotCli.lean` | `openerOf` (the issue route to `Opener`) and `provenanceOf` (records plus reads to facts and reasons); the hold line names the reason | +48 −9 | itself |
| `gate/MitosGate/ProvenanceCli.lean` | Reads `opener-{n}`; reads `thread-ic-{n}` only for an outside opener; prints the reason | +16 −4 | itself |
| `gate/MitosGate/Snapshot.lean` | Imports the fixtures; adds the new statements to the axiom audit list | +9 −1 | itself |
| `gate/ProvenanceProviderTest.lean` | Reads `PullRecord.recorded?` | +2 −1 | itself |
| `gate/provenance-transport-test.sh` | Its embedded `Facts.lean` parity probe takes `PullRecord`, and its source gains a pull with no `author` (see Decoder consumers) | about +10 −3 | itself |
| `gate/snapshot-fetch.sh` | Adds `read_to "opener-$n" "repos/$repo/issues/$n"` to the per-pull loop | +1 | itself |
| `.claude/hooks/pr-state.sh` | Adds `fetch "opener-$n" "repos/$repo/issues/$n" &` to the candidate branch of round 2 | +1 | itself |
| `gate/snapshot-test.sh`, `.claude/hooks/pr-state.test.sh` | Native controls listed under Fixtures, and an `opener-$n` read in each existing `snapshot-test.sh` case that expects admission (see Decoder consumers) | about +120 | themselves |
| `gate/provenance-provider-mutants.py` | Migrates its two anchors (the Decode `identity` text and the probe's `.ok [p] := decode`) and adds the guard mutants listed under Cheat cases | about +40 | itself |

The fixtures live in their own file, as `Provenance/Fixtures.lean` does on main. They need
`Provenance.admitted` and `Provenance.Fixture.real488`, which `Outside.lean` does not otherwise
import. And both CLIs import `Outside`, so a 106 s kernel check inside it would sit on every CLI
build.

Make `keys`, `record?`, `newest`, `identity` and `claimed` private in the build, along with
`identity_ok` and `claimed_ok`. `claim?`, `claims` and `witnessed` stay public because public
statements name them.

### Decoder consumers

`decode` now returns `List PullRecord`, and PR 1 migrates every caller on main:
`SnapshotCli.run`, `ProvenanceCli.inputs`, the `decodePayload` fixtures in
`Provenance/Fixtures.lean`, `ProvenanceProviderTest.lean`, the probe that
`provenance-provider-mutants.py` writes, and the `Facts.lean` probe that
`provenance-transport-test.sh` writes. Run over the sketch's `Decode`, main's `Facts.lean` fails
with `Application type mismatch` at `old.map factView`. In the build, its `factView` takes a
`PullRecord` and shows a missing author as one `no author` cell, and the check stays
`old.map factView = fresh.map factView`. The test gains one case: its source gets a second pull
with no `author` key, which keeps v1/v2 parity, and the same pull with `"author": null` refuses
with empty stdout in both versions.

The opener read changes what the native tests see, though no type changes for them. A pull
request with no `opener-$n` read holds as `opener-unread`. So each existing `snapshot-test.sh`
case that expects a pull request to pass admission gains an `opener-$n` read that names the
`claude` app, both in its read folder and in `prepare_native_hook`. The fetch case's exact file
list gains `opener-$n.json`.

Nothing else needs a change. `Snapshot/Fixtures.lean`, `Snapshot/Note.lean` and
`Snapshot/Obs.lean` build a `PullFact` themselves, or take one, and keep today's type.
`land-decide.test.sh` and `land.test.sh` stub the snapshot. `shadow-test.sh` and the shadow
replay in `provenance-provider-test.sh` replay stored snapshots. `pr-state.test.sh` runs a stub
tool, and `provenance-hook-test.sh` only runs `pr-state.test.sh`. When a hold stops
`.claude/scripts/land.sh`, it already prints a failed `opener-$n` read's line for that pull
request only, because its pattern takes any `[a-z-]+-<n>` read.

### Types

```lean
-- Apps.lean
inductive Account | owner | bot (login : String)
inductive Models | vendor | harness
structure App where slug provider : String; account : Account; models : Models
def claude : String := "claude"
def codex       : App := ⟨"chatgpt-codex-connector", "openai", .owner, .vendor⟩
def cursor      : App := ⟨"cursor", "cursor", .bot "cursor[bot]", .harness⟩
def antigravity : App := ⟨"antigravity-for-github", "google", .owner, .harness⟩
def outside : List App := [codex, cursor, antigravity]
def find? (slug : String) : Option App
def App.speaksAs (a : App) (owner login : String) : Bool
def App.sound (a : App) : Bool   -- slug ≠ claude, provider ≠ claude, vendor ⇒ canonicalOutside

-- ModelIdentity.lean
def outsideModel (provider model : String) : Bool :=
  key provider model == some (.reported provider model) && model.toList.any Char.isDigit

-- Provenance/Decode.lean
structure PullRecord where number : Pr; author : Option AuthorFact; verdicts : List VerdictFact
def PullRecord.recorded? : PullRecord → Option PullFact
def actualOk (provider s : String) : Bool
def decode (repo body : String) : Except String (List PullRecord)

-- Provenance/Outside.lean
inductive Opener | app (slug : String) | hand | stranger | unread
structure Seen where owner : String; opener : Opener; comments : List Speech.Comment; pushes : List Carry.Push
inductive Why | openerUnread | hand | stranger | unknownApp | unrecorded | notClaude
  | recordBesideClaims | unclaimed | modelMissing | modelRefused | unwitnessed
def Why.name : Why → String
structure Claim where said : Nat; head : Sha; model : Option String
def claim? (owner : String) (pr : Pr) (a : Apps.App) (c : Speech.Comment) : Option Claim
def claims (owner : String) (pr : Pr) (a : Apps.App) (cs : List Speech.Comment) : List Claim
def witnessed (a : Apps.App) (pushes : List Carry.Push) (h : Sha) : Bool
def resolve (s : Seen) (r : PullRecord) : Except Why PullFact

-- SnapshotCli.lean
def openerOf (owner : String) (n : Nat) : Option Json → Provenance.Outside.Opener
def provenanceOf (owner : String) (records : List Provenance.PullRecord)
    (pulls : List (Pull × Reads × Provenance.Outside.Opener)) :
    List Provenance.PullFact × List (Nat × Provenance.Outside.Why)
```

The rules `resolve` applies:

1. `unread`, `hand` and `stranger` hold. `openerOf` gives `unread` for a failed read, a
   `number` that is not the pull request's, a missing `performed_via_github_app` key or an app
   with no slug. It gives `hand` only for an explicit `null`, and `stranger` for a pull request
   whose `user.login` is not the owner.
2. The `claude` app: the record's author, whose provider must be `claude` (`notClaude`
   otherwise). A missing author holds as `unrecorded`. Comments are not read.
3. An app in `Apps.outside`: the record must name no author (`recordBesideClaims` otherwise).
   The author is the app's newest claim by comment id. A claim counts only when all of these
   hold: the comment came through that app, from the owner's login or the app's bot; it was
   never edited; it holds exactly one `mitos-protocol` fence, with no list item or quote beside
   it; and the fence is `{"v":1,"kind":"author","task":<this pull>,"head":<sha>}` with an
   optional string `model` and no other key. The provider is the app's row, and the actor is
   its slug. A vendor app's claim may leave the model out, and the author is then `absent`. A
   harness app's must name it (`modelMissing`). A named model must pass `actualOk` and
   `outsideModel` (`modelRefused`). A bot app's head must be the `after` of a push by that bot
   (`unwitnessed`).
4. Any other app holds as `unknownApp`.

`authorOf` then checks, unchanged, that the fact's head carries to the current head. So a
push by anyone but the updater after the claim leaves no author until a new claim names the new
head.

### Statements

All proved in the sketch, with no `sorry`:

- `Apps.outsideIsSound`, `Apps.slugsDistinct`, `Apps.find?_claude`, `Apps.find?_self`,
  `Apps.vendorIsCanonical`: the rows obey the row rules, slugs are distinct and none is
  `claude`, and a vendor row's provider is `openai` or `google`.
- `ModelIdentity.outsideModelIsNotClaude`: an outside model never has a Claude key.
- `ModelIdentity.outsideModelDiffersFromEveryClaudeJudge`: it is `different` from every Claude
  judge model that keys.
- `ModelIdentity.reportedOutsideModels`, `claudeIdsAreNotOutsideModels`,
  `aliasesPlaceholdersAndModesAreNotOutsideModels`: kernel fixtures for the digit and key rules.
- `Outside.providerIsTheOpener`: the resolved provider is `claude` from the `claude` app, or the
  opener row's provider.
- `Outside.claudeOnlyFromTheClaudeApp`: a `claude` author comes only from a pull request that
  the `claude` app opened.
- `Outside.outsideAuthorIsAClaim`: a non-Claude author is exactly one comment's claim. The
  comment came through the opener app, from a login that speaks for it, and was never edited. The
  head and model are the claim's, the provider and actor are the row's, the record names no
  author, and the head is witnessed.
- `Outside.outsideModelIsNeverClaude`: a non-Claude author's model is an outside model.
- `Outside.harnessNamesItsModel`: a harness app's author always has a model.
- `Outside.botHeadWasPushedByTheBot`: a bot app's author head is the `after` of one of its pushes.
- `Outside.recordBesideClaimsHolds`: a record author on an outside app's pull request holds,
  whatever the claims.
- `Outside.withoutAnAppNothingIsAnAuthor`, `Outside.unknownAppHolds`.
- `Outside.otherAppsCannotClaim`, `Outside.editsCannotClaim`: other apps' comments and edited
  comments do not change the claims.
- `Outside.reasonsFitTheHook`: each reason fits the hook's `^[a-z][a-z0-9-]{0,39}$`.

The sketch puts thirteen of them in `Snapshot.lean`'s axiom audit list: `Apps.vendorIsCanonical`,
`ModelIdentity.outsideModelIsNotClaude`, `ModelIdentity.outsideModelDiffersFromEveryClaudeJudge`,
and the ten `Outside` statements other than `unknownAppHolds` and `reasonsFitTheHook`. The build
adds the other nine (`Apps.outsideIsSound`, `Apps.slugsDistinct`, `Apps.find?_claude`,
`Apps.find?_self`, the three `ModelIdentity` kernel fixtures, `unknownAppHolds` and
`reasonsFitTheHook`), as Done when asks.

### Reuse

- `Provenance.authorOf`, `admitted`, `project`, `PullFact`, `sourceGuard`, `withFacts` and the
  `Land.Obs.Covered` proofs, unchanged. The carry check on the author head is the existing one.
- `ModelIdentity.key`, `claudeKey`, `canonicalOutside` and `different`, unchanged.
- `Speech.Comment`, `Speech.scan`, `Speech.unbom`, `Speech.fields?`, `Speech.get`,
  `Speech.sha?`, `Speech.joinLines`, `Speech.nested` and `Speech.pushLike` for the fence. This
  is the same reader the land records use, so the claim grammar has one parser.
- `Carry.Push` and `SnapshotCli.activityOf` for the witness pushes, and `SnapshotCli.commentsOf`
  for the comments.
- `SnapshotCli.login`, `nat`, `str` and `field` in `openerOf`.

### Fixtures

Kernel fixtures in `Provenance.Fixture.Outside`, all passing in the sketch. The namespace puts
them in the existing audit automatically.

- Landing: `codexClaimCarriesAcrossTheUpdaterRebase`,
  `codexClaimWithoutAModelUsesProviderIndependence`, `cursorBotClaimAtItsOwnPushLands`,
  `cursorClaimThroughTheOwnersLoginCounts`, `antigravityClaimWithAModelLands`,
  `theNewestClaimNamesTheHead`, `theFooterIsNotIdentity`, `claudePullUsesTheRecord`.
- Moving heads: `aPushAfterTheClaimLeavesNoAuthor` and `anOlderClaimDoesNotOutliveANewerOne`.
- Spoofs that hold: `claudeAppCannotClaimACodexPull`, `typedClaimIsIgnored`,
  `anotherAppsClaimIsIgnored`, `anotherLoginThroughTheAppIsIgnored`, `editedClaimIsIgnored`,
  `claimForAnotherPullIsIgnored`, `landRecordIsNotAClaim`, `twoFencesAreRefused`,
  `aListItemBesideTheFenceIsRefused`, `cursorClaimAtAPushByTheOwnerAccountHolds`.
- Models: `claudeFamilyClaimIsRefused`, `aliasPlaceholderAndModeClaimsAreRefused`,
  `aNewerRefusedClaimIsNotSkipped`, `cursorClaimWithoutAModelHolds`,
  `antigravityClaimWithoutAModelHolds`.
- Record and opener: `recordBesideClaimsHoldsEvenWithAClaim`,
  `claudePullWithAnOutsideRecordHolds`, `claudePullIgnoresClaims`, `unknownAppHolds`,
  `handOpenerHolds`, `strangerOpenerHolds`, `unreadOpenerHolds`, `speechAppsAreKnown`.
- Real shapes: `theDerivedCodexFactAdmitsLikeTheRecordedOne` (#488: a Codex claim without a
  model admits exactly as the hand record does), `real505CursorClaimResolves`
  (`d5f989e`, pushed by `cursor[bot]`, with the model its run log reports), `real504WithoutAModelHolds`.
- Decoder (`Provenance.Fixture`): `aMissingAuthorDecodesAsNone`, `aNullAuthorIsMalformed`,
  `aMissingAuthorStatesNoFact`.

The build PR adds these, which the sketch does not have:

- `authorClaimIsNotLand`, in `OutsideFixtures.lean`: Cursor's claim read by
  `Speech.read` is `.ignored .notLand`, so a claim never acts as a land record. Main's
  `Speech.otherKindIsNotLand` already shows this for another kind.
- Native `provenance hook` cases, in `snapshot-test.sh` beside its existing ones, because
  `provenance-hook-test.sh` only runs `pr-state.test.sh`, whose tool is a stub: a Codex candidate
  with `opener-$n` and a claim in `thread-ic-$n` is eligible. Without the opener file the reason
  is `opener-unread`, which is the old-hook case. A Cursor claim with no model gives
  `claim-without-model`, and a record author on a Codex pull request gives
  `record-beside-claims`.
- Native, in `snapshot-test.sh`: `snapshot: #k holds: provenance opener-without-app` for an
  explicit `null` app, and the same Codex case eligible end to end.
- `pr-state.test.sh`: the opener fetch is in round 2 for candidates only, and the budget
  arithmetic is unchanged.
- Native, in `provenance-transport-test.sh`: a pull with no `author` keeps v1/v2 parity, and
  `"author": null` refuses in both versions (see Decoder consumers).

### Cheat cases

`eval/cheats/` tests proof submissions, not provenance, so this task adds no corpus case. The
spoofs are the kernel fixtures above. Each guard also has a mutant in
`provenance-provider-mutants.py`, and the build must keep each one killed. The sketch already
ran them in two layers. In the statement layer, the mutant is applied to the full sketch and
`Outside.lean`'s own theorems must fail. In the fixture layer, `Outside.lean`'s statements are
removed first, so only `OutsideFixtures.lean` can kill the mutant.

| Guard (in `Outside.lean` unless named) | Mutant | Statement layer | Fixture layer: killed by |
|---|---|---|---|
| `c.updated != c.created` | drop it | killed (`claim?_spec`, `claim?_edited`) | `editedClaimIsIgnored` |
| `c.slug != some a.slug` | drop it | killed (`claim?_spec`, `claim?_otherApp`) | `claudeAppCannotClaimACodexPull`, `typedClaimIsIgnored` |
| `a.speaksAs owner c.login` | drop it | not run | `anotherLoginThroughTheAppIsIgnored` |
| bot witness | `.bot _ => true` | killed (`botHeadWasPushedByTheBot`) | `cursorClaimAtAPushByTheOwnerAccountHolds` |
| harness needs a model | let `none` through | killed (`identity_ok`) | `cursorClaimWithoutAModelHolds`, `antigravityClaimWithoutAModelHolds`, `real504WithoutAModelHolds` |
| `recordBesideClaims` | `if false` | killed (`outsideAuthorIsAClaim`, `harnessNamesItsModel`, `botHeadWasPushedByTheBot`) | `recordBesideClaimsHoldsEvenWithAClaim` |
| `t == pr` (model branch) | drop it | survives every statement; killed only by the fixture `claimForAnotherPullIsIgnored` | `claimForAnotherPullIsIgnored` |
| `outsideModel` in `identity` | drop it | not run | `claudeFamilyClaimIsRefused`, `aliasPlaceholderAndModeClaimsAreRefused`, `aNewerRefusedClaimIsNotSkipped` |
| `claude` app needs a `claude` record | `if true` | not run | `claudePullWithAnOutsideRecordHolds` |
| `newest` picks the greatest id | pick the least | not run | `theNewestClaimNamesTheHead`, `anOlderClaimDoesNotOutliveANewerOne`, `aNewerRefusedClaimIsNotSkipped` |
| no list item or quote beside the fence | `if false` | not run | `aListItemBesideTheFenceIsRefused` |
| digit rule (`ModelIdentity.outsideModel`) | drop it | killed (`outsideModel_key` and the kernel fixture `aliasesPlaceholdersAndModesAreNotOutsideModels`) | not run: the build stops in `ModelIdentity` |

In the fixture layer, a control with no mutant built (103 s). All 11 mutants were killed, and
each kill is a failed kernel check at the fixture named. Each figure is from one run.
The `task` mutant shows why both layers are needed: no statement pins the task number, and only
the fixture kills it. The statement-layer mutants `edit`, `slug`, `witness`, `harness` and `beside`
fail inside the theorems, so a builder who "fixes" a proof instead of the guard still meets
the fixture.

### Agent decisions, with reasons

- **The source is the opener app plus the app's own claim comment.** GitHub sets
  `performed_via_github_app` from the token, so no agent can set it for another. The run log and
  the PR body are rejected, because anyone who pushes or edits can write them.
- **The claim names the head.** The fact must name the head it covers (#510, Moving heads). Taking
  the current head instead would admit a Claude push onto a Codex branch as Codex work.
- **The newest claim decides.** A newer claim with a refused model is not skipped in favor of an
  older one, so an agent cannot fall back to a favorable claim, except by deleting or editing the
  newer one. An edited claim is ignored, so the older claim stands if its head still carries.
- **Cursor's provider is `cursor`,** the harness, as the #505 record already says. Cursor runs
  several vendors' models, so no model vendor names it truthfully.
- **Antigravity is a harness, so its claim names a model.** Antigravity can run Claude models, and
  `google` with no model would pass provider independence for a Claude-written PR. This is
  stricter than the #470 and #504 records. If the owner confirms that Antigravity runs only
  Google's models here, it becomes `.vendor` in one row
  ([`OWNER-CALLS.md`](510-outside-author-fact/OWNER-CALLS.md), call 2).
- **The actor is the app slug.** It is the identity GitHub gives, and it is stable. Merged records
  keep their old actors. Nothing re-derives them.
- **A Claude-family model in a claim is refused** (`modelRefused`), as #510's constraints require.
- **Hand-opened, other-login and unknown-app pull requests hold.** There are none today. A new
  outside agent is one `Apps.outside` row plus fixtures.
- **A Claude takeover of an outside pull request is a new pull request that the `claude` app
  opens.** Claude never pushes onto an outside branch, and that rule is in PR 2. The code already makes
  a Claude push alone hold on every outside pull request, because the claim's head no longer
  carries. For a bot app, the witness also refuses a later claim of that head, but a later
  `cursor[bot]` push on top of a Claude commit is witnessed and carries, so only this rule covers
  it. For an owner-account app, only this rule stops the outside agent from claiming it.
- **The claim is its own new comment.** Antigravity edits its status comments (#504), and an
  edited comment counts for nothing.
- **No `consistentActors` check in `resolve`.** The decoder still checks the record's verdict
  actors. A derived author's provider comes from the row, and admission compares giver and
  provider pairs, so the derived author cannot collide with a verifier.
- **Numeric app id pinning is deferred** (see deferrals). Slugs are unique on GitHub, and the
  issue route shows both.
- **Resolve before `Global`, not inside `Obs`.** This keeps `PullFact`, `Snapshot/Obs.lean`,
  `Snapshot/Types.lean` and `Speech` unchanged, which are the files that #630, #599, #637 and
  #643 edit.
- **The proof run starts with Codex, on a row the root picks.** A Codex claim needs no model, and
  `theDerivedCodexFactAdmitsLikeTheRecordedOne` shows that such a claim admits exactly as the #488
  hand record did. When PR 2 merges, the root names the row: the next open plan row that suits
  Codex. Starting the run stays with the owner
  ([`OWNER-CALLS.md`](510-outside-author-fact/OWNER-CALLS.md), call 5).
- **The transport test's `factView` takes a `PullRecord`,** not the `recorded?` facts, because a
  filter through `recorded?` drops an entry without an author from the parity check, so a v1/v2
  difference in that entry's verdicts would pass.

### Cut line

PR 1 ships the resolver in both consumers, the fetch lines, and the decoder that accepts a
missing author. PR 2 ships the rules. The proof run is the first real outside pull request that
lands this way.

Not in this task:

- deriving `Speech.apps` from `Apps`;
- numeric app ids;
- a workflow that writes the record;
- re-deriving merged records;
- any change to admission.

### Deferrals

- `Speech.apps` from `Apps.outside`: follow-up issue, after #637 merges. It changes Cursor's
  speech provider to `cursor` and how agent comments answer, so it needs its own
  fixtures. Until then, `speechAppsAreKnown` fails the build when `Speech.apps` names an app that
  `Apps` lacks.
- Pin `performed_via_github_app.id` next to the slug: follow-up issue, same milestone.
- #511 and #512 (per-agent onboarding), item 3: these become fixtures and one `Apps.outside` row
  each, with no new mechanism (#510, One mechanism).
- #509 (hold reasons): it prints `Why.name` as the hold reason.

### Owner decisions

See [`OWNER-CALLS.md`](510-outside-author-fact/OWNER-CALLS.md). Each call has a default that
stands when the owner says nothing, so no work waits on an answer. In short:

- the owner merges PR 1 and then PR 2;
- whether Antigravity runs only Google's models;
- the settings outside the repo: the outside agents' model settings, and who can trigger the
  apps;
- starting the outside agent's run that becomes the proof run, which costs money.

No path needs `spec-approved`.

### PR sequence

| PR | Concern | Owner-kept paths | Who merges | Trust-critical |
|---|---|---|---|---|
| 1 | Derive an outside author from the opener app and its claim, in the gate and the hook | `gate/` (trust infrastructure), `.claude/hooks/pr-state.sh` and its test (agent rules) | owner | yes: the verifiers that Verdicts requires for trust-critical work |
| 2 | Rules: an outside agent posts the claim after each push; the root writes no author for an outside app's pull request; Claude never pushes onto an outside branch; the Implementor row may write that claim comment | `.claude/skills/kitimark-mode/SKILL.md` (its Verdicts, Provenance and PR owner text is now in `references/verdicts.md`, `references/provenance.md`, `references/pr-owner.md` and `references/stacks.md`, after the split in #783), `docs/process.md` (agent rules); `.agents/skills/kitimark-mode/SKILL.md` and its `references/` files edited to match, and its stamp in `.agents/scripts/agents-roster.tsv` refreshed with `python3 .agents/scripts/agents-skills.py stamp` | owner | yes (agent rules) |
| 3 | Proof run: the next outside agent's own task pull request lands through `/land`, with its author from a claim; the root reports it on #179 | none | `/land` | no new code |

PR 2's bullets, at the line that defines the record shape
(`Each pull has number, an author object and a verdicts list`): the author is left out for a
pull request that an outside agent's app opened, and the root never writes one there. The gate
holds such an entry with `record-beside-claims`. The claim format appears once, in
kitimark-mode, with the example from Caller usage, and `docs/process.md` points to it.

### Deployment order

1. PR 1 merges. The root moves its main-tool worktree to the new `main` and builds it. Then
   it runs `gate/snapshot-fetch.sh` and `mitos-gate snapshot` from main. The check is that no
   `holds: unread` line names `dashboard`, and that no `claude`-opened pull request in flight
   gains a `holds: provenance ...` line. This works because every `claude` pull request is
   opened through the `claude` app, as all 162 so far were.
2. PR 2 merges. From here on the root publishes outside entries without `author`.
3. The proof run.

Order safety:

- Before step 1, main's decoder needs `author`. So `mitos-gate provenance render` from main
  refuses an entry without one, and the root cannot publish it early. Hand-formatted bytes
  without an author would make every pull request hold, but the rules already forbid
  hand-formatting.
- A session whose checkout predates PR 1 runs the old `pr-state.sh`, with no opener fetch,
  against the new main tool. Every candidate then holds as `opener-unread` in that session's
  hook only, until the checkout is refreshed. That is fail-closed. `/land` and the snapshot run
  from main and are not affected.
- The reverse skew is harmless: the new script with an old tool fetches a file the tool ignores.
- On 2026-11-30 six outside pull requests are open (#721, #729, #730, #735, #736, #737). After
  PR 1 merges, #721 and #729, which have authors in the live provenance record, hold as
  `record-beside-claims` until those record authors are dropped and the apps post claims (PR 2
  brings the rules). Merged entries keep their authors, and the consumers read only open pull
  requests.

### Hook budget

Round 2 gains one parallel `gh api repos/$repo/issues/$n` per candidate: at most 10, in the
same 3 s round. The rounds stay `2 × (3 + 1) + 2 × (1 + 1) = 12 < 15` s, and the check at
line 71 is unchanged. The native `provenance hook` call now parses `thread-ic-$n` for outside
candidates only. A `claude` pull request parses no thread (see `finalValue`). Overrunning the
native call's 1 s gives `native-timeout`, which holds. The build PR measures the native call on
a 10-candidate fixture with 100 comments each, and reports the run count and spread.

## Reshape at build

The no-comments pass removed the sketch's comments after the build, and six places leaned on a
comment to excuse their shape. PR 1's builder resolves each one in code:

- `ModelIdentity.outsideModel`: `model.toList.any Char.isDigit` stands in for "not a harness or
  mode name such as cursor or auto". Replace it with an explicit check.
- `Apps.Models` (`vendor` and `harness`): the names do not say that `vendor` means the claim may
  omit the model. Rename them or use a named field.
- `Apps.App.sound`: the vendor branch relies on `authorOf` admitting a canonical provider with an
  unknown model. Add a theorem that states that link.
- `Provenance.Outside.witnessed`: it returns true for owner-account apps, where a push witnesses
  nothing. Split it into a bot-only push check and put the owner case at the caller.
- `Provenance.Outside.record?`: it returns a `Claim` with `said := 0` as a placeholder that
  `claim?` overwrites. Return the record without the id.
- `Provenance.Decode.pull`: a missing `author` and `"author": null` are told apart only by two
  theorems. Make the type say it.

The design's verdict added one more:

- `Provenance.Outside.reasonsFitTheHook`: it checks the length and the alphabet only. Also state
  that each reason starts with a lowercase letter, as the hook's `^[a-z][a-z0-9-]{0,39}$` requires.

A `performed_via_github_app: null` opener, the case `Opener` names for a token that is no app's,
was not observed on any pull request in this repository.

## Build (PR 1)

PR 1 starts from main at 5a6ea74. The ten sketch files went in as the design's hunks on main's
copies. Main had moved since ed7567d in three places the sketch touches:

- `SnapshotCli.run` reads `provenance-issue` and sets `issueRead` (#592), where the sketch read
  `dashboard`.
- The audit list in `Snapshot.lean` is longer.
- `Obs` has no `botAt` (#614), so `OutsideFixtures.rebased` no longer sets it.

The reshape items were resolved as follows:

- **`ModelIdentity.outsideModel`.** The digit rule is now the named `namesAVersion`: an exact
  model id names its version. A deny list of harness and mode
  names was rejected because it fails open, since a new mode name would pass it.
  `aliasesPlaceholdersAndModesAreNotOutsideModels` pins `auto`, `cursor`, `antigravity`,
  `gemini` and `codex`.
- **`Apps.Models`.** It is now `Apps.ModelInClaim`, with `optional` (Codex) and `required`
  (Cursor, Antigravity). `App.models` is now `App.modelInClaim`.
- **`Apps.App.sound`.** `Apps.omittedModelIsAnAbsentAuthor` states the link: a row whose claim may
  omit the model has a canonical provider, so `authorOf` keeps its author with an `.absent` model
  when the head carries. `Outside.modelessOutsideAuthorIsAbsent` states the same for every
  resolved outside author without a model.
- **`Outside.witnessed`.** It is replaced by `botPushed`, which checks only a bot's push.
  `claimed` matches on `a.account`, and an owner-account app's claim has no witness. `claimed_ok`
  and `outsideAuthorIsAClaim` now end with
  `∀ b, a.account = .bot b → botPushed b s.pushes cl.head = true`.
- **`Outside.record?`.** It returns `Sha × Option String`, and `claim?` adds the comment's id.
- **`Outside.newest`.** It is replaced by Lean core's `List.maxOn? (·.said)` (see `library:`).
  Comment ids are unique, so taking the first claim with the greatest id is the same as taking
  the greatest.
- **`Decode.pull`.** A private `Given` (`absent` or `value j`) tells a missing key from a value.
  `"author": null` throws `null author`.
- **`reasonsFitTheHook`.** It states that the first character is lowercase and is followed by at
  most 39 characters from `[a-z0-9-]`. That is the hook's `^[a-z][a-z0-9-]{0,39}$`.

`actualOk` is public now, and it gives one decode message (`unknown actual model`) where main had
two. Neither message reaches any output.

**Note re-check (#599).** `Snapshot.note` is unchanged and still names `entry` for an entry that
`resolve` refuses. The `Why` reaches `/land` another way. The snapshot prints
`snapshot: #k holds: provenance <why>` on stderr, and `land.sh`'s `held_lines` prints that line
for its own pull request. The native hook prints the `Why` as its `reason`. Naming the `Why` in
the note would change `Snapshot/Note.lean`, which this design leaves alone.

**Existing snapshot cases.** The design asked only for an opener read in each existing
`snapshot-test.sh` case. That was not enough. A `claude`-opened pull request with a non-`claude`
record author now holds as `record-not-claude`, so 22 cases that used an `openai`, `google`,
`grok` or `cursor` record author failed. `claimed_by_app` moves such a case's author into a
claim through the app that names the provider. The case then reads the way an outside pull
request reads after PR 2. Three expectations got stricter:

- A Google author with no model holds as `claim-without-model`.
- The Grok Sonnet case holds with no author.
- The requested-alias case became two `record-beside-claims` and `author-unclaimed` cases.

`outside_case` adds 20 native controls, each checked in the snapshot and in
`provenance candidates` and `provenance hook`.

**Mutants.** `provenance-provider-mutants.py` runs all 12 guards in the statement layer and 11 in the fixture
layer, since the digit rule has no fixture-layer run. In the fixture layer, the control and the
11 runs build in their own symlinked closure. Statement-layer
kills in this build:

| Guard | Statement layer | Fixture layer |
|---|---|---|
| edit | `claim?_spec`, `claim?_edited` | `editedClaimIsIgnored` |
| slug | `claim?_spec`, `claim?_otherApp` | `claudeAppCannotClaimACodexPull`, `typedClaimIsIgnored` |
| login | `claim?_spec` | `anotherLoginThroughTheAppIsIgnored` |
| bot witness | `claimed_ok` | `cursorClaimAtAPushByTheOwnerAccountHolds` |
| harness needs a model | `identity_ok` | the three named |
| record beside claims | `outsideAuthorIsAClaim`, `harnessNamesItsModel`, `botHeadWasPushedByTheBot`, `recordBesideClaimsHolds` | `recordBesideClaimsHoldsEvenWithAClaim` |
| task (model branch) | survives every statement | `claimForAnotherPullIsIgnored` |
| `outsideModel` in `identity` | `identity_ok` | the three named |
| `claude` record | `providerIsTheOpener`, `outsideAuthorIsAClaim`, `outsideModelIsNeverClaude` | `claudePullWithAnOutsideRecordHolds` |
| newest (`maxOn?` becomes `minOn?`) | `claimed_ok`, only because its proof names `maxOn?`; no statement pins the choice, so the script does not require it | the three named |
| nested | survives every statement | `aListItemBesideTheFenceIsRefused` |
| digit rule | `outsideModel_key`, `aliasesPlaceholdersAndModesAreNotOutsideModels` | not run |

The bot witness now dies in `claimed_ok`, not in `botHeadWasPushedByTheBot`, because the public
statement goes through that lemma. The script requires each listed set as a subset of the
failures. It also requires that every failure is a theorem, so a mutant that breaks a definition
counts for nothing. Four runs of the whole script, with 2 parallel fixture builds on 4 cores, took from 11 min 36 s
to 12 min 18 s each, the 14 earlier probe mutants included. The last of them ran at the head
with `List.maxOn?`.

**Hook timing.** The fixture has 10 candidates, each with 100 issue comments (110 KB per thread),
and one `mitos-protocol` claim. It runs in a local git repo, with content ids computed for each
head. Each setting was run 20 times:

- Codex openers, so every thread is parsed: median 205 ms, range 187 to 222 ms, standard
  deviation 8 ms.
- `claude` openers with recorded authors, so no thread is parsed: median 179 ms, range 170 to
  207 ms.

Every run ended `provenance-ready`. The native call's budget is 1 s.

## Build (PR 2)

PR 2 starts from main at 4da6583, after PR 1 (#762) merged. The rules now say:

- `.claude/skills/kitimark-mode/SKILL.md`, Verdicts (now `references/verdicts.md` and `references/provenance.md`, after the split in #783): the record shape gives an `author` only to a
  pull request that the `claude` app opened, with provider `claude`. The root writes none for an
  outside app's pull request, and each publish drops one that an earlier publish wrote while that
  pull request is open. A new **Outside authors** bullet holds the claim format, with the example
  from Caller usage, and the hold reasons. A new **Claude never pushes onto an outside branch**
  bullet holds the takeover rule. The null-model paragraph now says what `resolve` allows: only a
  claim through an app whose row lets it leave the model out, which today is Codex. That fixes
  the stale "exactly `openai` or `google`" line that #764 lists.
- `docs/process.md`: the Implementor row may write its claim comment, the Builder row may not
  write an outside agent's branch, and §4 points to kitimark-mode for the format.
- `.agents/skills/kitimark-mode/SKILL.md` and its `references/` files carry the same text.

Deviations:

- **The `.agents` copy is a rewrite, not a mirror.** Its roster row is `rewrite`, so
  `agents-skills.py sync` writes nothing for it. The same edits went in by hand, and
  `agents-skills.py stamp` refreshed the row's `claude_sha256` in
  `.agents/scripts/agents-roster.tsv`. So PR 2 also touches the roster.
- **The example uses `~~~` fences.** `agents-skills.py check` pairs backticks without reading
  Markdown. A backtick fence in the example made it read the rest of the `.agents` copy as code
  spans and refuse a model name there. The gate's scanner (`Speech.opener`) reads a `~~~` fence
  as it reads a backtick fence, and the rule says that either works. Three `~~~` claims, with
  the example's text, were added to a scratch copy of `gate/snapshot-test.sh` and run with a tool
  built from main's `Outside.lean` and `Speech/Syntax.lean`. A Codex claim with and without a
  model gave `provenance-ready`, and a Cursor claim with no model gave `claim-without-model`, in
  the snapshot and in the native hook (349 passed, 0 failed, one run).
- **The fence rule is the decoder's.** The design said "no list item or quote beside it". The
  rule says what `Speech.nested` refuses: a line outside a fence that starts a list item or holds
  a `<`. A `>` line does not refuse a claim, but a fence inside a quote is no fence, so that
  comment has no claim.
- **Three rules beyond the design's bullets.** Without them, a rule would still tell a Claude
  agent to push onto an outside branch, or keep an author in the record:
  - a `needs-rebase` label, a later round, a failed verdict and a chained or stacked pull
    request go back to the outside agent whose pull request it is;
  - the Builder row may not write an outside agent's branch;
  - each publish drops an author that an earlier publish wrote for an open outside pull request,
    which is what lets #721 and #729 leave `record-beside-claims` once their apps post claims.

  Starting that agent stays with the owner, as Outside the repo and
  [`OWNER-CALLS.md`](510-outside-author-fact/OWNER-CALLS.md) call 5 already say.

Round 2 starts from main at 0487951. The rebase changed only the roster stamp. It answers two
CodeRabbit findings at 10b6070 and folds in three verifier minors:

- **The claim names the model that wrote most of the PR's diff at its head,** not the model of
  the last push. Verdicts runs the verifier on a model that did not write most of the diff. A
  harness can run a Claude model, so with "the push", a PR that a Claude model wrote through
  Cursor or Antigravity, followed by a small push from another model, would claim that model and
  admit a Claude verifier of the same family. Now that claim names the Claude model and holds as
  `claim-model-refused`. The gate cannot see which model wrote an earlier push, so the rule
  carries this. Caller usage names only `<exact model id>`, so this does not depart from the
  design.
- **A stack that holds an outside agent's PR never goes to a Claude PR owner,** because the Stacks
  push names every branch in one atomic push. A stack of only that agent's PRs goes back to that
  agent, a mixed one waits on the owner, and Claude never stacks a PR with an outside agent's PR.
  A chain is unaffected, because each of its branches is pushed alone.
- Minors: the claim is a comment on the PR's conversation, not in a review, because
  `snapshot-fetch.sh` reads `issues/<n>/comments`. A `null` model makes the claim count for
  nothing, because `record?` matches only a missing key or a string. The example's `task` is
  `<this PR's number>`, because #512 is an issue.

## Done when

- [ ] all `checks` pass locally and in CI at the head
- [x] no `sorry`, no new axioms; the new statements are in the axiom audit
- [x] every mutant in Cheat cases is killed in `provenance-provider-mutants.py`
- [x] the hook's native call time on the 10-candidate fixture is reported, with its run count and spread
- [ ] after PR 1 merges, the deployment check in step 1 is reported on PR 1
- [ ] a real outside pull request lands through `/land` with its author from a claim, reported on #179
- [x] run-log record written for each PR (ops/runs/)
