# tasks/509-land-report-closes-issues.md

phase: 1 (Land; item 2 of #509)
goal: When land's app merges a pull request on the owner's `/land`, the open issues of this repository that its body closes are closed too.
statement: none in `statements.lock` (land tooling); gate statements `MitosGate.LandCloses.closedIsANamedOpenIssueHere`, `namedIsAReadReference`, `aReadLineHoldsNoLineEnding`, `anItemIsAKeywordASpaceAndAReference`, `aReferenceIsANumberOfThisRepository`, `aStopIsABlockOrALessThan`, `aTaintLastsToItsParagraphsEnd`, `nothingAfterAStop`, `nothingInAnOpenFence`, `atMostTenEachOnce`, `closingAgainClosesNothing`
touches: gate/MitosGate/LandCloses.lean (new), gate/MitosGate/LandCloses/Fixtures.lean (new), gate/MitosGate/LandClosesCli.lean (new), gate/Main.lean, gate/MitosGate/Workflow/LandPins.lean, gate/workflow-pins-check.py, gate/land-closes-test.sh (new), .github/workflows/land.yml, .github/scripts/land-decide.sh, .github/scripts/land-decide.test.sh, .github/scripts/land-report.sh, .github/scripts/land-report.test.sh, tasks/509-land-report-closes-issues.md, tasks/P1-020-land-merge-workflow.md, ops/runs/2026-11-28/509-land-report-closes-issues-builder-1.json, ops/runs/2026-11-28/509-land-report-closes-issues-builder-2.json, ops/runs/2026-11-29/509-land-report-closes-issues-builder-3.json
must_not_touch: statements.lock, models.lock, core/, eval/cheats/, plan/, the `apply` job and its app token
checks: build, imports, lock, mitos-lint-test, runlog, workflow pins and placement, every gate/*-test.sh, land-decide.test.sh, land-apply.test.sh, land-protection.test.sh, land-report.test.sh, app-token.test.sh, shellcheck, actionlint
budget: 30 iterations · 6h wall · tokens not counted
escalation: hint → automation → stronger model → pair → split → revisit statement

## Context

[#509](https://github.com/kitimark/mitos/issues/509) has two items. Item 1, naming why a `/land`
stopped, merged with #520. This file is item 2: close the issues a land merge closes. The
`Held answers` section of `tasks/P1-020-land-merge-workflow.md` left it here.

**Cause.** The suggested cause is that GitHub closes the issues a pull request's body names only
when the merge's actor may close them, so it closes none when land's app merges. The
observations below suggest it, and nothing proves it. Read over REST on 28 Nov: each pull request
the owner's account merged since 22 Nov whose body this rule names (#554, #588, #590, #597, #604,
#607, #609, #612, #613, #618, #620) closed each named issue within 3 seconds, closed by
`kitimark`. Read over REST on 29 Nov: four pull requests that land's app merged, as
`mitos-pr-updater[bot]`, closed none of the issues this rule names in their bodies. Each issue
stayed open until the owner's account closed it minutes later, with no commit. #505, merged at
09:43:48 UTC on 19 Nov, left #485 open until 09:51:18. On 29 Nov, #690 (07:11:55) left #680 and
#681 open until 07:13:04 and 07:13:06, #696 (08:13:04) left #695 open until 08:24:06, and #688
(08:22:51) left #565 open until 08:27:41. The app token
`apply` mints has only `contents` and `workflows` write. No run tried the token with
`issues: write`, so these observations cannot rule out another cause. `report` closes the issues
either way, and a run that finds them already closed leaves them as they are.

**The pick** stays the root's recorded default: `report` closes the issues, with `issues: write`
on `report` alone. Widening the app token to `issues: write`, so that GitHub would close natively
and exactly, was not taken, because #509 keeps `apply`'s token able only to merge. A root step
after each land merge was not taken, because nothing would enforce it.

## Design

depth: build
revisit_when: none
modules:
  - `gate/MitosGate/LandCloses.lean`: which issues a land merge closes, from the pull request's
    body and one read of each issue the body names, with the statements and their proofs beside
    the definitions; about 500 lines.
  - `gate/MitosGate/LandCloses/Fixtures.lean`: the fixture theorems of that rule, and the axiom
    check of every statement's proof and fixture; about 150 lines. `LandClosesCli.lean` imports
    it, so `lake build` checks both.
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
    keyword at the text's start or after a space, before the text's first character that hides
    the rest of the line.
  - `AReadLineHoldsNoLineEnding`: each line the rule reads holds no line feed and no carriage
    return, the two characters CommonMark ends a line at, so a lone carriage return cannot join
    two lines into one that the rule reads.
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
reuse: `MitosGate.Base.Text` (`split`, `lines`, `hasSub`, `parseNat`, `sep_not_mem_split`);
  `ciLine`; the Std lemmas `List.mem_eraseDups`, `List.eraseDups_cons`, `List.nodup_cons`,
  `List.Nodup.filter`, `List.length_filter_le`, `List.filter_eq_nil_iff`,
  `List.takeWhile_append_dropWhile`, `List.all_takeWhile`, `List.takeWhile_prefix`,
  `List.takeWhile_append`, `List.IsPrefix.eq_of_length`, `List.dropLast_subset`
fixtures: in `MitosGate.LandCloses.Fixture` (`gate/MitosGate/LandCloses/Fixtures.lean`), each
  proved by `decide +kernel`:
  `theRepositorysOwnForms`, `aMarkerCommentAboveIsRead`, `partOfClosesNothing`,
  `everyKeywordInAnyCase`, `otherWordsCloseNothing`, `aKeywordInProseCloses`,
  `eachReferenceNeedsItsKeyword`, `whatMayFollowTheNumber`, `numbersOfOneToSevenDigits`,
  `fullNamesOfThisRepositoryOnly`, `aListItemIsRead`, `onlyALetterFirstText`,
  `aTextLineInsideABlockIsRead`, `crlfLines`, `aLoneCarriageReturnStopsReading`, `eachNumberOnce`, `tenAreNamedElevenAreNot`, `anotherRepositoryDoesNotCount`,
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

This section is the rule in prose. `closes` in `gate/MitosGate/LandCloses.lean` is the rule
itself, and the names in parentheses are its steps. It reads a subset of what GitHub's rule
closes on a merge by hand: a keyword, one space, `#<n>` or this repository's `<owner>/<name>#<n>`,
in plain text of a line that GitHub renders as text. Where the Markdown around a line could make
it code, a link, math, a strike or HTML, the line is not read, and where it could hide what
follows, reading stops.

- **A closing reference** is a keyword, one of GitHub's nine (`close`, `closes`, `closed`,
  `fix`, `fixes`, `fixed`, `resolve`, `resolves`, `resolved`) in any ASCII case, at the start of
  a line's text or after a space or tab; then exactly one space; then `#<n>` or
  `<owner>/<name>#<n>`; then the line's end, a space or tab, or one of `.,;:!?` followed by the
  line's end, a space or a tab (`mayFollowTheNumber`). `<n>` has 1 to 7 digits and no leading
  zero. Each reference needs its own keyword, so `Closes #5, #6` names only 5.
- **This repository.** `#<n>` names this repository's `<n>`. `<owner>/<name>#<n>` names it only
  when `<owner>/<name>` is this repository's in ASCII case. Any other reference names nothing.
- **A line's text** is what follows a list marker (`-`, `*` or `+`, or 1 to 9 digits and `.` or
  `)`, then one space), or else the whole line (`afterMarker`). It is read only when it starts
  with an ASCII letter (`startsWithALetter`). So a line of indented code is never read, nor a
  line that starts with a quote's `>`, an ATX heading's `#` or a table row's leading `|`. A line
  that GitHub renders as text inside such a block is read: a quote's lazy continuation line
  (`> a`, then `Closes #5`), the text of a setext heading (`Closes #5`, then `===`) and a table
  row with no leading pipe (`a | b`, `--|--`, then `Closes #5 | x`). It is read only before its
  first `` ` ``, `[`, `$`, `~`, `<`, `\` or `&` (`hidesRestOfLine`). Lines end at a line feed,
  and a carriage return before it is dropped. Reading stops for good at the first line that
  still holds a carriage return (`bodyLines`). CommonMark also ends a line at a lone carriage
  return, so in `a\r\r    Closes #5` the last line is indented code.
- **Fences.** A fence opens at a line whose first characters are three or more backticks or
  tildes; a backtick fence's opening line holds no other backtick. Its lines are not read up to
  the line that closes it: up to three spaces, at least as many of the same character, then only
  spaces or tabs. A fence that never closes hides the rest of the body.
- **What stops reading.** Outside a fence, a line that does not open one stops reading for good
  (`endsReading`) when it holds three backticks, three tildes, `$$`, or a `<` that may be raw
  HTML, unless the line is one whole HTML comment: `<!--` at its first column, `-->` at its end
  before any spaces or tabs, and no other `<` or `>`. A `<` may be raw HTML
  (`lessThanMayBeHtml`) unless it lies in a code span that its line opens and closes, the line's
  paragraph is not tainted, and the line holds no `$`, `|`, `://` or `www.`.
- **Tainted paragraphs.** A paragraph is tainted from a line that could carry a span into the
  lines below it (`mayCarryASpanBelow`): one that leaves a code span open, holds `[` or `~`
  outside code, holds `$`, or holds a backtick and `://` or `www.`. The paragraph's later lines
  are not read (`taintedAfter`). A paragraph ends at a blank line (only spaces or tabs), at a
  line that is one whole HTML comment, and at a fence.
- **The cap of ten.** Each number is named once. When more than ten different numbers are
  named, none is.
- **The read.** A named number is closed only when its read is an issue with that number, this
  repository's `repository_url` (`https://api.github.com/repos/<owner>/<name>`), no
  `pull_request` and state `open`.

The rule is meant to name only numbers that GitHub's rule would close on an owner merge.
GitHub does not publish how its parser reads Markdown, so the fixtures and the survey below are
the evidence for that, not a proof. A body can name an issue that this rule leaves open. Then
the owner closes it as before. The fixtures pin each form the rule reads and each it leaves out.

On the 224 merged pull requests read on 28 Nov, the rule names nothing that a loose regex
(`close[sd]?|fix(e[sd])?|resolve[sd]?`, an optional colon, spaces, `#<n>`) does not find. Of the 90
bodies the regex matches, it names the same numbers in 81. In 6 of the other 9, reading stops
early at a line with a `<` in code beside a `|` (#225, and the tables of #246 and #608), `://`
(#288, #336) or `$` (#447). The last 3 are `closes #58)` (#274), `resolved #9's` (#15), and
`Closes #190` inside a code span (#248). There GitHub's parser is looser than this rule, which is
the safe direction. Read over REST on 29 Nov: #58 closed at 06:55:52 UTC on 15 Nov, 4 seconds
after #274 merged, and #9, a pull request, closed 2 seconds after #15 merged at 12:55:27 on 7 Nov,
both closed by `kitimark` with no commit. #248 shows nothing about code spans, because #246's
`Closes #190.` had closed #190 at 13:10:00 on 14 Nov, before #248 merged at 13:25:36. No
observation here shows GitHub skipping a reference in code.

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

## The /no-comments round (attempt 2)

The pass on #692 at 43a2d71 deleted the module docs of `LandCloses.lean` and
`LandClosesCli.lean` and the `Statements`, `Proofs` and `Fixtures` banners. This round pushed
those deletions and the reshape they called for. No statement, definition, proof or fixture
changed in meaning.

- The fixtures and the axiom check moved to `LandCloses/Fixtures.lean`, text only. The proofs
  stayed beside their statements and definitions in `LandCloses.lean`. The brief asked to move
  them too, but `.claude/skills/principle-split-by-topic/SKILL.md` keeps a proof in the file of
  the definition it is about and never splits a topic into definitions, proofs and fixtures
  files. No gate module keeps proofs apart from their definitions, while `Snapshot/Fixtures.lean`
  and `Provenance/Fixtures.lean` keep fixtures apart.
- Six steps were renamed for what the deleted doc said they do: `special` to `hidesRestOfLine`,
  `ends` to `mayFollowTheNumber`, `mayBeHtml` to `lessThanMayBeHtml`, `taints` to
  `mayCarryASpanBelow`, `step` to `taintedAfter` and `stops` to `endsReading`. The letter rule
  is its own step, `startsWithALetter`, used by `refs` and `NamedIsAReadReference`. A scratch
  check compared each round-1 declaration with its renamed one: 376 types and values were
  identical after the renames, and the other 3 (`refs`, `NamedIsAReadReference` and the type of
  `namedIsAReadReference`) were equal once `startsWithALetter` unfolds. It failed on a changed
  definition and on a changed fixture.
- The taint stays a `Bool`. With a named two-value type, every proof followed except
  `aTaintLastsToItsParagraphsEnd`, whose `simp only` needed five more lemmas and one more line,
  and the statements would have changed beyond a rename. It is left as a minor follow-up.
- The rule above is now the only prose statement of the rule, and the cause above says that one
  observation suggests it.

## The fix round (attempt 3)

The verdict at 79da591 failed on three findings. This round fixed those and two one-line items,
and nothing else.

- **A lone carriage return.** `bodyLines` split only at a line feed, so `a\r\r    Closes #5`,
  the same with a tab, and `- a\r\r      Closes #5` named 5, where GitHub renders indented code.
  Two fixes were open: split at a lone carriage return too, or stop reading at the first line
  that still holds one after a CRLF's is dropped. Both make the same new statement true,
  `AReadLineHoldsNoLineEnding`, in a few lines from `sep_not_mem_split` and Std's `takeWhile`
  lemmas, and the split would have kept `bodyLines_append` as it was. The stop was taken because
  it only reads fewer lines than before, so it needs no claim about GitHub. The split would read
  lines that the rule never read, such as both lines of `Closes #5\rFixes #6`, and nothing
  observed shows how GitHub's closing rule reads a lone carriage return. `bodyLines_append` now
  says that a body joined at a line feed reads as the first part's lines, then the second part's
  or none, and `nothingAfterAStop` and `nothingInAnOpenFence` take both cases. Their statements
  are unchanged. `aLoneCarriageReturnStopsReading` pins the three bodies, a lone carriage return
  after the number, and that the lines before the stop are read. `crlfLines` still names 5 and 6.
- **Quotes, headings and tables.** The rule's prose said the rule never reads them. It reads the
  three forms that GitHub renders as text, so the prose now says that, and
  `aTextLineInsideABlockIsRead` pins them. The rule did not change for them.
- **The survey.** It said GitHub does not close the three forms the rule leaves out. GitHub
  closed two of them, and the third shows nothing, so the survey now says so.
- `whatMayFollowTheNumber` also pins that a `#` right after the number names nothing.
- The cause cites the four land merges read on 29 Nov.

## Done when
- [x] all `checks` pass locally
- [x] no `sorry`, no new axioms
- [x] run-log record written (ops/runs/)
- [ ] a real land merge closes its issue (above)
