# tasks/509-land-report-closes-issues.md

phase: 1 (Land; item 2 of #509)
goal: When land's app merges a pull request on the owner's `/land`, the open issues of this repository that its body closes are closed too.
statement: none in `statements.lock` (land tooling); gate statements `MitosGate.LandCloses.closedIsANamedOpenIssueHere`, `namedIsAReadReference`, `anItemIsAKeywordASpaceAndAReference`, `aReferenceIsANumberOfThisRepository`, `aStopIsABlockOrALessThan`, `aTaintLastsToItsParagraphsEnd`, `nothingAfterAStop`, `nothingInAnOpenFence`, `atMostTenEachOnce`, `closingAgainClosesNothing`
touches: gate/MitosGate/LandCloses.lean (new), gate/MitosGate/LandClosesCli.lean (new), gate/Main.lean, gate/MitosGate/Workflow/LandPins.lean, gate/workflow-pins-check.py, gate/land-closes-test.sh (new), .github/workflows/land.yml, .github/scripts/land-decide.sh, .github/scripts/land-decide.test.sh, .github/scripts/land-report.sh, .github/scripts/land-report.test.sh, tasks/509-land-report-closes-issues.md, tasks/P1-020-land-merge-workflow.md, ops/runs/2026-11-28/509-land-report-closes-issues-builder-1.json
must_not_touch: statements.lock, models.lock, core/, eval/cheats/, plan/, the `apply` job and its app token
checks: build, imports, lock, mitos-lint-test, runlog, workflow pins and placement, every gate/*-test.sh, land-decide.test.sh, land-apply.test.sh, land-protection.test.sh, land-report.test.sh, app-token.test.sh, shellcheck, actionlint
budget: 30 iterations · 6h wall · tokens not counted
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

[#509](https://github.com/kitimark/mitos/issues/509) has two items. Item 1, naming why a `/land`
stopped, merged with #520. This file is item 2: close the issues a land merge closes. The
`Held answers` section of `tasks/P1-020-land-merge-workflow.md` left it here.

**Cause.** GitHub closes the issues a pull request's body names only when the merge's actor may
close them. Read over REST on 28 Nov: each pull request the owner's account merged since 22 Nov
whose body this rule names (#554, #588, #590, #597, #604, #607, #609, #612, #613, #618, #620)
closed each named issue within 3 seconds, closed by `kitimark`. The land merge of #505, by
`mitos-pr-updater[bot]` at 09:43:48 UTC on 19 Nov, left #485 open until the owner closed it at
09:51:18. The app token `apply` mints has only `contents` and `workflows` write. That is one app
merge, so the cause is strongly suggested, not proved.

**The pick** stays the root's recorded default: `report` closes the issues, with `issues: write`
on `report` alone. Widening the app token to `issues: write`, so that GitHub would close natively
and exactly, was not taken, because #509 keeps `apply`'s token able only to merge. A root step
after each land merge was not taken, because nothing would enforce it.

## Design

depth: build
revisit_when: none
modules:
  - `gate/MitosGate/LandCloses.lean`: which issues a land merge closes, from the pull request's
    body and one read of each issue the body names; the statements, their proofs and the
    fixtures; about 680 lines; laid out as `gate/MitosGate/LandAnswer.lean` (definitions,
    statements, proofs, fixtures, axiom check).
  - `gate/MitosGate/LandClosesCli.lean`: `mitos-gate land-closes <owner/name> <pull.json>
    [<issues-dir>]`, the REST reads in and one JSON line out; about 90 lines; laid out as
    `gate/MitosGate/LandCli.lean`.
  - `.github/scripts/land-decide.sh`: when a merge is planned, reads each issue the body names and
    hands `closes` on.
  - `.github/scripts/land-report.sh`: when `apply` merged, re-reads each issue in `closes` and
    closes it if it is still an open issue of this repository.
  - `.github/workflows/land.yml` and `gate/MitosGate/Workflow/LandPins.lean`: the `closes` output,
    `LAND_CLOSES` on `report`'s step, and `issues: write` on `report`.
types: `Target` (`here n`, `full name n`), `Code` (one line's code-span scan), `Mode` (`text
  tainted`, `fence c k`), `Issue` (`number`, `repositoryUrl`, `pull`, `state`);
  `named : List Char → List Char → List Nat`, `closes : List Char → List Char → (Nat → Option
  Issue) → List Nat`
statements:
  - `ClosedIsANamedOpenIssueHere`: a closed number is named, and its read is an issue with that
    number, this repository's `repository_url`, no `pull_request` and state `open`. So a pull
    request number is never closed without a read that shows it is an issue.
  - `NamedIsAReadReference`: a named number comes from a line read outside a fence, after no stop,
    in an untainted paragraph, whose text (after a list marker) starts with a letter, from a
    keyword at the text's start or after a space, before the text's first special character.
  - `AnItemIsAKeywordASpaceAndAReference`: such an item is one of the nine keywords in ASCII case,
    one space, and a reference.
  - `AReferenceIsANumberOfThisRepository`: the reference is `#<n>` or this repository's
    `<owner>/<name>#<n>` in ASCII case, with 1 to 7 digits, no leading zero, then an allowed end.
  - `AStopIsABlockOrALessThan`: a line stops reading only if it holds a fence, `$$` or a `<`, and
    is not one whole HTML comment.
  - `ATaintLastsToItsParagraphsEnd`: a tainted paragraph is read again only after a blank line or
    a whole-comment line (or a fence, which leaves text mode).
  - `NothingAfterAStop`, `NothingInAnOpenFence`: lines after a stop, or inside a fence that never
    closes, name nothing.
  - `AtMostTenEachOnce`: at most ten numbers close, each once.
  - `ClosingAgainClosesNothing`: once each closed number reads as not open, the same body closes
    nothing, so a second run is a no-op.
reuse: `MitosGate.Base.Text` (`split`, `lines`, `hasSub`, `parseNat`); `ciLine`; the Std lemmas
  `List.mem_eraseDups`, `List.eraseDups_cons`, `List.nodup_cons`, `List.Nodup.filter`,
  `List.length_filter_le`, `List.filter_eq_nil_iff`, `List.takeWhile_append_dropWhile`
fixtures: in `MitosGate.LandCloses.Fixture`, each proved by `decide +kernel`:
  `theRepositorysOwnForms`, `aMarkerCommentAboveIsRead`, `partOfClosesNothing`,
  `everyKeywordInAnyCase`, `otherWordsCloseNothing`, `aKeywordInProseCloses`,
  `eachReferenceNeedsItsKeyword`, `whatMayFollowTheNumber`, `numbersOfOneToSevenDigits`,
  `fullNamesOfThisRepositoryOnly`, `aListItemIsRead`, `onlyALetterFirstText`, `crlfLines`,
  `eachNumberOnce`, `tenAreNamedElevenAreNot`, `anotherRepositoryDoesNotCount`,
  `codeInTheLineClosesNothing`, `aCodeSpanLeftOpenTaintsItsParagraph`,
  `aLinkStrikeOrMathTaintsItsParagraph`, `aBlankLineOfSpacesEndsAParagraph`,
  `aFenceHidesItsLines`, `anOpenFenceHidesTheRest`, `aFenceElsewhereStops`,
  `htmlClosesNothingAfterIt`, `aLessThanInCodeDoesNotStop`,
  `aLessThanBesideAPipeDollarLinkOrTaintStops`, `anOpenIssueCloses`, `aPullRequestNeverCloses`,
  `aClosedIssueStaysAsItIs`, `anUnreadIssueNeverCloses`,
  `aReadOfAnotherIssueOrRepositoryNeverCloses`
cut_line: this ships the rule, the reads in `decide`, the closes in `report` after a merge, and
  the tests. A real run needs a land merge after this merges (below).
deferrals: none from other rows
owner_decisions: none beyond the recorded pick; the owner approves `issues: write` on `report`
  by merging this trust-critical change.

## The rule

`LandCloses.lean`'s module doc is the rule. It names a subset of what GitHub's rule closes: a
keyword, one space, `#<n>` or this repository's `<owner>/<name>#<n>`, in plain text of a line
that GitHub renders as text. Where the Markdown around a line could make it code, a link, math,
a strike or HTML, the line is not read, and where it could hide what follows, reading stops.
Being a subset means a body can name an issue that this rule leaves open. Then the owner closes
it as before. The fixtures pin each form the rule reads and each it leaves out.

On the 224 merged pull requests read on 28 Nov, the rule names nothing that a loose regex
(`close[sd]?|fix(e[sd])?|resolve[sd]?`, an optional colon, spaces, `#<n>`) does not find. Of the 90
bodies the regex matches, it names the same numbers in 81. In 6 of the other 9, reading stops
early at a line with a `<` in code beside a `|` (#225, and the tables of #246 and #608), `://`
(#288, #336) or `$` (#447). The last 3 are `closes #58)` (#274), `resolved #9's` (#15), and
`Closes #190` inside a code span (#248), which GitHub does not close either.

## What a pull request's author can make `report` close

The body is the author's text. `decide` reads it from the open-pulls list it already fetches,
and only `mitos-gate land-closes` reads it. No shell expands it, and no workflow expression holds
it. `decide` hands on only a JSON list of at most ten numbers, and `report` checks its shape
before any call. So an author can make `report` close at most ten open issues of this repository,
and only when the owner's `/land` merges that pull request at that head. GitHub's own rule would
let an owner merge close the same issues. It cannot close:

- an issue named by `Part of`, `Refs` or any other word, or after `Closes:` or two spaces;
- another repository's issue, because `#<n>` is this repository's, `<owner>/<name>#<n>` counts
  only when it is this repository, and `report` checks `repository_url` again before it writes.
  `GITHUB_TOKEN` cannot write another repository anyway;
- a pull request, because both `decide`'s rule and `report`'s re-read require no `pull_request`;
- a closed issue's reason, because a closed issue is left as it is;
- anything when `apply` did not merge: only `success` with a `merged` outcome closes.

Land never merges a fork's pull request. The body is read when `decide` runs after the owner's
`/land`, so an edit after that adds nothing to this run. A closed issue can be reopened.

## Proof needed from a real run

A real run needs a land merge with this change on `main`: an open issue `#X`, then a pull request
whose body says `Closes #X` that the owner lands with `/land`. It passes when `report`'s log shows
no failure, `#X` reads closed with `state_reason` `completed` and `closed_by`
`github-actions[bot]`, and the pull request has the `Landed` answer. Before that, these were proved
here:

- the Lean statements and fixtures, with only the standard axioms;
- `land-decide.test.sh` and `land-report.test.sh` with a stub `gh` for each read, close and
  failure, and each apply outcome;
- `gate/land-closes-test.sh` end to end;
- real REST reads (no writes) of #505, #485, #509 and a missing issue: `land-closes` names `[485]`
  from #505's body, the issue route marks #505 with `pull_request`, and a missing issue answers
  `"status":"404"`.

## Deviations

- `decide`, not `report`, reads the issues and runs the rule, because only `decide` builds the
  Lean tool. `report` re-reads each issue before it writes and checks the same three facts in
  `jq`, so a change between the jobs cannot make it close a pull request, another repository's
  issue or a closed one.
- An issue the route does not find (404 or 410) is not closed, so a typo does not fail the job.
  Any other failed read hands on `closes=null`. After a merge, `report` then says the issues were
  not read and fails.
- The landed answer's text is unchanged, so an earlier answer still matches.

## Done when
- [x] all `checks` pass locally
- [x] no `sorry`, no new axioms
- [x] run-log record written (ops/runs/)
- [ ] a real land merge closes its issue (above)
