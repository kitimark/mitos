import MitosGate.Snapshot.Obs

namespace MitosGate.Snapshot

open Land (Sha Pr Teammate Obs Verdict Author Result Base Gate Word Mark Push Entry)
open Speech (Comment Stamp lines lead blank isSha hex digit)

namespace Fixture

def hA : Sha := "5c258d6aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
def hB : Sha := "85b0781bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
def hC : Sha := "5c258d6ccccccccccccccccccccccccccccccccc"
def known : List Sha := [hB, hA]

def dash (rows : String) : String :=
  "Intro.\n\n## Needs you\n\n- | #1 | not | a | row |\n\n## In flight\n\n" ++
    "| PR | Head | `gate` | Verdict |\n|---|---|---|---|\n" ++ rows ++
    "\n\nMerged in the last 24 hours:\n- #9 merged\n\n## Next up\n\n| #5 | x | y | z |\n"

theorem inFlightRows :
    rows (dash "| #7 a PR | `85b0781` | green | PASS opus-xhigh at `85b0781` |\n| #8 b | `x` | running | No verdict |") =
      some [(7, "PASS opus-xhigh at `85b0781`".toList), (8, "No verdict".toList)] := by
  decide +kernel
theorem twoRowsForOnePrSpoilTheDashboard :
    rows (dash "| #7 a | `x` | green | PASS opus-xhigh at `85b0781` |\n| #7 b | `x` | red | No verdict |") =
      none := by decide +kernel
theorem aFifthColumnSpoilsTheDashboard :
    rows (dash "| #7 a | `x` | green | PASS opus-xhigh at `85b0781` | extra |") = none := by
  decide +kernel
theorem aRowWithoutANumberSpoilsTheDashboard :
    rows (dash "| 7 a | `x` | green | PASS opus-xhigh at `85b0781` |") = none := by decide +kernel
theorem aPipeInACellSpoilsTheDashboard :
    rows (dash "| #7 a | `x` | green | PASS opus-xhigh at `85b0781` `a|b` |") = none := by
  decide +kernel
theorem aRowWithoutTheClosingPipeSpoilsTheDashboard :
    rows (dash "| #7 a | `x` | green | PASS opus-xhigh at `85b0781`") = none := by decide +kernel
def passFor7 : String := "| #7 a | `x` | green | PASS opus-xhigh at `85b0781`, author sonnet |\n"
theorem aSecondRowWithoutTheLeadingPipeSpoilsTheDashboard :
    rows (dash (passFor7 ++ "#7 b | `x` | red | FAIL opus-xhigh at `85b0781` |")) = none := by
  decide +kernel
theorem aLineWithoutPipesUnderTheTableSpoilsTheDashboard :
    rows (dash (passFor7 ++ "FAIL opus-xhigh at `85b0781` for #7")) = none := by decide +kernel
theorem aTableWithoutLeadingPipesSpoilsTheDashboard :
    rows (dash (passFor7 ++ "\nPR | Head | `gate` | Verdict\n--- | --- | --- | ---\n" ++
      "#7 b | `x` | red | FAIL opus-xhigh at `85b0781`")) = none := by decide +kernel
theorem aLineWithoutPipesUnderALaterTableSpoilsTheDashboard :
    rows ("## In flight\n\n| #8 b | `x` | running | No verdict |\n\n" ++
      "| PR | Head | `gate` | Verdict |\n|---|---|---|---|\n" ++ passFor7 ++
      "FAIL opus-xhigh at `85b0781` for #7\n\n## Next up\n") = none := by decide +kernel
theorem theLiveShapeReads :
    rows ("## In flight\n\n| PR | Head | `gate` | Verdict |\n|---|---|---|---|\n" ++ passFor7 ++
      "| #8 b (Grok Bot) | `x` | needs-rebase | No verdict. Opened by Grok Bot. |\n\n" ++
      "Merged in the last 24 hours (newest first):\n" ++
      "- #6 merged 11:23 UTC at `85b0781` by Claude: FAIL sonnet-xhigh at `85b0781`.\n" ++
      "- #5 merged 10:52 UTC: PASS sonnet-high + opus-xhigh at `85b0781`.\n\n" ++
      "- #4 merged 20:52 UTC on 11-13.\n\n\n\n- #3 merged 11:55 UTC on 11-11.\n\n## Next up\n") =
      some [(7, "PASS opus-xhigh at `85b0781`, author sonnet".toList),
        (8, "No verdict. Opened by Grok Bot.".toList)] := by decide +kernel
theorem noInFlightSectionIsUnread : rows "## Needs you\n\n| #7 | x | y | z |\n" = none := by
  decide +kernel
theorem twoInFlightSectionsAreUnread :
    rows "## In flight\n\n| #7 | x | y | z |\n## In flight\n" = none := by decide +kernel
theorem crlfDashboard :
    rows "## In flight\r\n\r\n| #7 a | x | y | PASS opus-xhigh at 85b0781 |\r\n" =
      some [(7, "PASS opus-xhigh at 85b0781".toList)] := by decide +kernel

def linked (cell : String) : String :=
  "| " ++ cell ++ " | `x` | green | PASS opus-xhigh at `85b0781`, author sonnet |\n"
def linked7 : String := linked "[#7](https://github.com/owner/mitos/pull/7) a"
def linked7To8 : String := linked "[#7](https://github.com/owner/mitos/pull/8) a"

theorem aLinkedPrCellReads :
    rows (dash (linked7 ++ "| #8 b | `x` | running | No verdict |")) =
      some [(7, "PASS opus-xhigh at `85b0781`, author sonnet".toList), (8, "No verdict".toList)] := by
  decide +kernel
theorem aLinkedCellAloneReads :
    rows (dash (linked "[#7](https://github.com/owner/mitos/pull/7)")) =
      some [(7, "PASS opus-xhigh at `85b0781`, author sonnet".toList)] := by decide +kernel
theorem aLinkedAndAPlainRowForOnePrSpoilTheDashboard :
    rows (dash (linked7 ++ "| #7 b | `x` | red | No verdict |")) = none := by decide +kernel
theorem aLinkToAnotherNumberSpoilsTheDashboard :
    rows (dash linked7To8) = none := by decide +kernel
theorem aLinkToALongerNumberSpoilsTheDashboard :
    rows (dash (linked "[#7](https://github.com/owner/mitos/pull/70) a")) = none := by
  decide +kernel
theorem aLinkToAnIssueSpoilsTheDashboard :
    rows (dash (linked "[#7](https://github.com/owner/mitos/issues/7) a")) = none := by
  decide +kernel
theorem aLinkToAnotherHostSpoilsTheDashboard :
    rows (dash (linked "[#7](https://example.com/owner/mitos/pull/7) a")) = none := by
  decide +kernel
theorem aLinkPastThePullSpoilsTheDashboard :
    rows (dash (linked "[#7](https://github.com/owner/mitos/pull/7/files) a")) = none := by
  decide +kernel
theorem aLinkWithATitleSpoilsTheDashboard :
    rows (dash (linked "[#7](https://github.com/owner/mitos/pull/7 \"8\") a")) = none := by
  decide +kernel
theorem aLinkThatNeverClosesSpoilsTheDashboard :
    rows (dash (linked "[#7](https://github.com/owner/mitos/pull/7 a")) = none := by
  decide +kernel
theorem aLinkedCellWithoutANumberSpoilsTheDashboard :
    rows (dash (linked "[7](https://github.com/owner/mitos/pull/7) a")) = none ∧
      rows (dash (linked "[#](https://github.com/owner/mitos/pull/) a")) = none := by
  constructor <;> decide +kernel
theorem aLinkedNumberRunIntoTextSpoilsTheDashboard :
    rows (dash (linked "[#7a](https://github.com/owner/mitos/pull/7) a")) = none ∧
      rows (dash (linked "[#7](https://github.com/owner/mitos/pull/7)a")) = none := by
  constructor <;> decide +kernel

def tableHead : String := "| PR | Head | `gate` | Verdict |\n|---|---|---|---|\n"
def under (s : String) : String := "## In flight\n\n" ++ tableHead ++ passFor7 ++ s ++ "\n## Next up\n"
def fail8 : String := tableHead ++ "| #8 b | `x` | red | FAIL opus-xhigh at `85b0781` |\n"
def only7 : Option (List (Nat × List Char)) :=
  some [(7, "PASS opus-xhigh at `85b0781`, author sonnet".toList)]

theorem aHeadingInACommentSpoilsTheDashboard :
    rows (under ("\n<!--\n## old\n-->\n\n" ++ fail8)) = none := by decide +kernel
theorem aHeadingInACodeFenceSpoilsTheDashboard :
    rows (under ("\n```\n## old\n```\n\n" ++ fail8)) = none := by decide +kernel
theorem aHeadingInATildeFenceSpoilsTheDashboard :
    rows (under ("\n~~~\n## old\n~~~\n\n" ++ fail8)) = none := by decide +kernel
theorem aHeadingIndentedByATabSpoilsTheDashboard :
    rows (under ("\n\t## old\n\n" ++ fail8)) = none := by decide +kernel
theorem aHeadingIndentedByFourSpacesSpoilsTheDashboard :
    rows (under ("\n    ## old\n\n" ++ fail8)) = none := by decide +kernel
theorem aHeadingInAPreBlockSpoilsTheDashboard :
    rows (under ("\n<pre>\n## old\n</pre>\n\n" ++ fail8)) = none := by decide +kernel
theorem aHeadingInADivBlockSpoilsTheDashboard :
    rows (under ("\n<div>\n## old\n</div>\n\n" ++ fail8)) = none := by decide +kernel
theorem aHeadingThatEndsACommentSpoilsTheDashboard :
    rows (under ("\n<!--\n## old -->\n\n" ++ fail8)) = none := by decide +kernel
theorem aHeadingInAFenceInAListItemSpoilsTheDashboard :
    rows (under ("\n- ```\n  ## old\n  ```\n\n" ++ fail8)) = none := by decide +kernel
theorem aHeadingInACommentInAListItemSpoilsTheDashboard :
    rows (under ("\n- <!--\n  ## old\n  -->\n\n" ++ fail8)) = none := by decide +kernel
theorem aFenceWithNoLaterTableSpoilsTheDashboard :
    rows (under "\n```\n## not a heading\n```\n") = none := by decide +kernel
theorem aHeadingInABlockQuoteSpoilsTheDashboard :
    rows (under ("\n> ## old\n\n" ++ fail8)) = none := by decide +kernel
theorem aFirstLevelHeadingSpoilsTheDashboard :
    rows (under ("\n# old\n\n" ++ fail8)) = none := by decide +kernel
theorem aThirdLevelHeadingSpoilsTheDashboard :
    rows (under ("\n### old\n\n" ++ fail8)) = none := by decide +kernel
theorem aSetextHeadingSpoilsTheDashboard :
    rows (under ("\nNext up\n---\n\n" ++ fail8)) = none := by decide +kernel
theorem aRowInACommentSpoilsTheDashboard :
    rows ("## In flight\n\n" ++ tableHead ++ "| #8 b | x | y | No verdict |\n\n<!--\n" ++ passFor7 ++
      "\n-->\n\n## Next up\n") = none := by decide +kernel
theorem aRowInACodeFenceSpoilsTheDashboard :
    rows ("## In flight\n\n" ++ tableHead ++ "| #8 b | x | y | No verdict |\n\n```\n" ++ passFor7 ++
      "\n```\n\n## Next up\n") = none := by decide +kernel
theorem anIndentedCodeRowSpoilsTheDashboard :
    rows ("## In flight\n\n" ++ tableHead ++ "| #8 b | x | y | No verdict |\n\n    " ++ passFor7 ++
      "\n## Next up\n") = none := by decide +kernel
theorem aHeaderRowInTheBodySpoilsTheDashboard :
    rows (under "| PR | `x` | red | FAIL opus-xhigh at `85b0781` for #7 |\n") = none := by
  decide +kernel
theorem aDelimiterRowInTheBodySpoilsTheDashboard :
    rows (under "|---|---|---|---|\n") = none := by decide +kernel
theorem aPipeAloneSpoilsTheDashboard : rows (under "|\n") = none := by decide +kernel
theorem anEmptyRowSpoilsTheDashboard : rows (under "| | | | |\n") = none := by decide +kernel
theorem aHeaderOverAShortDelimiterSpoilsTheDashboard :
    rows ("## In flight\n\n| PR | Head | `gate` | Verdict |\n|---|---|\n" ++ passFor7) = none := by
  decide +kernel
theorem aHeaderPairUnderADataRowSpoilsTheDashboard : rows (under tableHead) = none := by
  decide +kernel
theorem aHeaderRowWithoutADelimiterSpoilsTheDashboard :
    rows (under "\n| PR | `x` | red | FAIL opus-xhigh at `85b0781` for #7 |\n") = none := by
  decide +kernel
theorem aRowOverADelimiterSpoilsTheDashboard :
    rows ("## In flight\n\n" ++ passFor7 ++ "|---|---|---|---|\n" ++
      "| #8 b | `x` | red | FAIL opus-xhigh at `85b0781` |\n") = none := by decide +kernel
theorem aDelimiterWithAnEmptyCellSpoilsTheDashboard :
    rows ("## In flight\n\n| PR | Head | `gate` | Verdict |\n|---| |---|---|\n" ++ passFor7) = none := by
  decide +kernel
theorem aDelimiterWithASpacedCellSpoilsTheDashboard :
    rows ("## In flight\n\n| PR | Head | `gate` | Verdict |\n|---|- -|---|---|\n" ++ passFor7) =
      none := by decide +kernel
theorem aDelimiterWithColonsReads :
    rows ("## In flight\n\n| PR | Head | `gate` | Verdict |\n| :-- | --: | :-: | - |\n" ++ passFor7) =
      only7 := by decide +kernel
theorem aHiddenInFlightHeadingIsUnread :
    rows ("<!--\n## In flight\n\n" ++ tableHead ++ passFor7 ++ "\n-->\n") = none := by decide +kernel
theorem anInFlightHeadingInAFenceIsUnread :
    rows ("```\n## In flight\n\n" ++ tableHead ++ passFor7 ++ "\n```\n") = none := by decide +kernel
theorem anIndentedInFlightHeadingIsUnread :
    rows ("    ## In flight\n\n" ++ tableHead ++ passFor7) = none := by decide +kernel
theorem anInFlightHeadingInAListItemIsUnread :
    rows ("- x\n\n    <!--\n  ## In flight\n\n  | PR | Head | `gate` | Verdict |\n  |---|---|---|---|\n  " ++
      passFor7 ++ "\n  -->\n") = none := by decide +kernel
def fail7 : String := tableHead ++ "| #7 a | `x` | red | FAIL opus-xhigh at `85b0781` |\n"
def passThenNextUp : String := "## In flight\n\n" ++ tableHead ++ passFor7 ++ "\n## Next up\n\n"
theorem aSecondInFlightHeadingAfterASpaceIsUnread :
    rows (passThenNextUp ++ " ## In flight\n\n" ++ fail7) = none := by decide +kernel
theorem aSecondInFlightHeadingAfterThreeSpacesIsUnread :
    rows (passThenNextUp ++ "   ## In flight\n\n" ++ fail7) = none := by decide +kernel
theorem anIndentedInFlightHeadingAboveTheSectionIsUnread :
    rows ("  ## In flight\n\n" ++ fail7 ++ "\n" ++ passThenNextUp) = none := by decide +kernel
theorem aSecondInFlightHeadingInAListItemIsUnread :
    rows (passThenNextUp ++ "- x\n\n  ## In flight\n\n  | PR | Head | `gate` | Verdict |\n" ++
      "  |---|---|---|---|\n  | #7 a | `x` | red | FAIL opus-xhigh at `85b0781` |\n") = none := by
  decide +kernel
theorem nextUpEndsTheSection :
    rows ("## In flight\n\n" ++ tableHead ++ passFor7 ++ "\n## Next up\n\n" ++ fail8) = only7 := by
  decide +kernel
theorem aHeadingAfterThreeSpacesEndsTheSection :
    rows (under "\n   ## old\n\n| #8 b | `x` | red | FAIL |\n") = only7 := by decide +kernel
theorem aHeadingAfterATabEndsTheSection :
    rows (under "\n##\told\n\n| #8 b | `x` | red | FAIL |\n") = only7 := by decide +kernel
theorem anEmptyHeadingEndsTheSection :
    rows (under "\n##\n\n| #8 b | `x` | red | FAIL |\n") = only7 := by decide +kernel

def owner : String := "owner"
def repo : String := "owner/mitos"
def protection : Protection := ⟨true, true, ["gate"]⟩
def cellFor7 (verdict : String) : Option (List (Pr × List Char)) := some [(7, verdict.toList)]
def source (authorModel : Option String := some "sonnet")
    (head : Sha := hB) : Provenance.PullFact :=
  ⟨7, ⟨head, ⟨"claude", "actual-builder", authorModel, none⟩⟩,
    [⟨head, ⟨"claude", "actual-reviewer", some "opus", none⟩,
      some .xhigh, .pass, 1, "https://github.com/owner/mitos/pull/7#issuecomment-1"⟩]⟩
def g : Global :=
  { repo, owner, protection := some protection, stacked := some [],
    verdictCells := cellFor7 "PASS opus-xhigh at `85b0781`, author sonnet",
    provenance := some [source] }
def withSource (s : Provenance.PullFact) : Global := { g with provenance := some [s] }
def footer : String := "\n\n---\n_Generated by [Claude Code](https://claude.ai/code)_"
def pull : Pull :=
  { number := 7, state := "open", draft := false, head := hB, headRepo := some repo,
    baseRef := "main", baseRepo := repo, labels := [], body := "Why." ++ footer }
def pushes : List Carry.Push :=
  [⟨"2026-11-14T07:00:36Z", "force_push", Carry.updater, hA, hB⟩,
   ⟨"2026-11-13T19:51:49Z", "branch_creation", owner, "0000000000000000000000000000000000000000",
    hA⟩]
def gateRun : Check := ⟨10, "gate", "github-actions", hB, "completed", "success"⟩
def rabbit : Review := ⟨3, "coderabbitai[bot]", "COMMENTED", hB, 20261114070100, "Review."⟩
def land : Comment := ⟨900, owner, none, 20261114080000, 20261114080000, "/land " ++ hB⟩
def question : Comment := ⟨800, owner, none, 20261114075900, 20261114075900, "why this?"⟩
def answer (t : Stamp) : Comment := ⟨850, owner, some "claude", t, t, "Because." ++ footer⟩
def reads : Reads :=
  { comments := some [land], reviewComments := some [], reviews := some [rabbit],
    activity := some pushes, files := some ["gate/Main.lean"], checks := some [gateRun] }
def withComments (cs : List Comment) : Reads := { reads with comments := some cs }
def withReviewComments (ps : List Post) : Reads := { reads with reviewComments := some ps }
def withActivity (ps : List Carry.Push) : Reads := { reads with activity := some ps }
def withChecks (cs : List Check) : Reads := { reads with reviews := some [], checks := some cs }
def git : Git := ⟨[(hB, "id-1"), (hA, "id-1")], .current⟩
def o (g : Global := g) (p : Pull := pull) (r : Reads := reads) (x : Git := git) : Obs :=
  obs g p r x
def o0 : Obs := o
def stepOf (g : Global := g) (p : Pull := pull) (r : Reads := reads) (x : Git := git) :
    Land.Step :=
  let ob := o g p r x
  Land.step Land.Fixture.orchestrator (Land.queueOf [ob]) ob
def step0 : Land.Step := stepOf
def carried : String := "PASS opus-xhigh carried from `5c258d6`, author sonnet"

theorem allReadAndCoveredIsPresented : step0 = .present hB := by decide +kernel
theorem theOwnersLandIsTheEntry : o0.words = [.ownerLand ⟨1800, hB, true⟩] := by decide +kernel
theorem unreadCommentsHold : stepOf (r := { reads with comments := none }) = .stop .held := by
  decide +kernel
theorem unreadReviewCommentsHold :
    stepOf (r := { reads with reviewComments := none }) = .stop .held := by decide +kernel
theorem unreadReviewsHold : stepOf (r := { reads with reviews := none }) = .stop .held := by
  decide +kernel
theorem unreadActivityHolds : stepOf (r := { reads with activity := none }) = .stop .held := by
  decide +kernel
theorem unreadFilesHold : stepOf (r := { reads with files := none }) = .stop .held := by
  decide +kernel
theorem unreadChecksHold : stepOf (r := { reads with checks := none }) = .stop .held := by
  decide +kernel
theorem unreadProtectionHolds : stepOf (g := { g with protection := none }) = .stop .held := by
  decide +kernel
theorem unreadStacksHold : stepOf (g := { g with stacked := none }) = .stop .held := by
  decide +kernel
theorem unreadDashboardHolds : stepOf (g := { g with verdictCells := none }) = .stop .held := by
  decide +kernel
theorem activityAtAnotherHeadHolds :
    stepOf (p := { pull with head := hC }) = .stop .held := by decide +kernel
theorem activityOutOfOrderHolds :
    stepOf (r := withActivity (pushes ++ [⟨"2026-11-13T20:00:00Z", "push", owner, hC, hA⟩])) =
      .stop .held := by decide +kernel
theorem activityListedOldestFirstHolds :
    stepOf (r := { reads with activity := some pushes.reverse }) = .stop .held := by decide +kernel
theorem activityWithANonShaHolds :
    stepOf (r := withActivity (pushes ++ [⟨"2026-11-13T19:00:00Z", "push", owner, "HEAD", hA⟩])) =
      .stop .held := by decide +kernel
theorem protectionWithoutAdminsIsUnenforced :
    stepOf (g := { g with protection := some { protection with admins := false } }) =
      .stop .unenforced := by decide +kernel
theorem protectionWithoutGateIsUnenforced :
    stepOf (g := { g with protection := some { protection with checks := ["ci"] } }) =
      .stop .unenforced := by decide +kernel
theorem aStackedPullRequestIsNotEligible :
    stepOf (g := { g with stacked := some [7] }) = .stop .notEligible := by decide +kernel
theorem aDraftIsNotEligible : stepOf (p := { pull with draft := true }) = .stop .notEligible := by
  decide +kernel
theorem aForkIsNotEligible :
    stepOf (p := { pull with headRepo := some "other/mitos" }) = .stop .notEligible := by
  decide +kernel
theorem anotherBaseIsNotEligible :
    stepOf (p := { pull with baseRef := "dev" }) = .stop .notEligible := by decide +kernel
theorem noRowIsNotEligible :
    stepOf (g := { g with provenance := some [] }) = .stop .notEligible := by decide +kernel
theorem anOpusPassOnATrustPathCoversASonnetAuthor : o0.covered = true := by decide +kernel
theorem anOpusAuthorIsNotCoveredByItsOwnModel :
    stepOf (g := withSource (source (some "claude-opus-4-6"))) = .stop .notEligible := by
  decide +kernel
theorem noAuthorNoteIsNotEligible :
    stepOf (g := withSource (source none)) = .stop .notEligible := by decide +kernel
theorem aVerdictOnAnOlderHeadCarriesOverTheUpdatersPush :
    stepOf (g := withSource (source (head := hA))) = .present hB := by decide +kernel
theorem aVerdictOnOtherContentDoesNotCarry :
    stepOf (g := withSource (source (head := hA))) (x := ⟨[(hB, "id-1"), (hA, "id-2")], .current⟩) =
      .stop .notEligible := by decide +kernel
theorem anOwnerQuestionWithoutAnswerIsNotEligible :
    stepOf (r := withComments [question, land]) = .stop .notEligible := by decide +kernel
theorem anAnsweredOwnerQuestionIsEligible :
    stepOf (r := withComments [question, answer 20261114075930, land]) = .present hB := by
  decide +kernel
theorem anAnswerInTheSameSecondIsNoAnswer :
    stepOf (r := withComments [question, answer 20261114075900, land]) = .stop .notEligible := by
  decide +kernel
theorem anUnansweredReviewCommentIsNotEligible :
    stepOf (r := withReviewComments [⟨owner, none, 20261114075900, 20261114075900, "rename", none⟩]) =
      .stop .notEligible := by decide +kernel
theorem aLandAfterAByteOrderMarkNeedsNoAnswer :
    stepOf (r := withComments [{ land with body := "﻿/land " ++ hB }]) = .present hB := by
  decide +kernel
theorem anOtherLoginsCommentNeedsNoAnswer :
    stepOf (r := withReviewComments [⟨"someone", none, 20261114075900, 20261114075900, "rename", none⟩]) =
      .present hB := by decide +kernel
theorem aBodyWithoutTheFooterIsNotEligible :
    stepOf (p := { pull with body := "Why." }) = .stop .notEligible := by decide +kernel
theorem aBodyWithTwoFootersIsNotEligible :
    stepOf (p := { pull with body := "Why." ++ footer ++ footer }) = .stop .notEligible := by
  decide +kernel
theorem aSummaryBelowTheFooterIsPresented :
    stepOf (p := { pull with body := "Why." ++ footer ++ "\n\n## Summary by CodeRabbit\n" }) =
      .present hB := by decide +kernel
theorem aSessionLinkIsNotEligible :
    stepOf (p := { pull with body := "Why. " ++ String.ofList sessionLink ++ "x" ++ footer }) =
      .stop .notEligible := by decide +kernel
theorem aSpecPathWithoutTheLabelIsNotEligible :
    stepOf (r := { reads with files := some ["core/Mitos/Core/Graph.lean"] }) =
      .stop .notEligible := by decide +kernel
theorem aSpecPathWithTheLabelIsPresented :
    stepOf (p := { pull with labels := ["spec-approved"] })
      (r := { reads with files := some ["examples/acme/models.lock"] }) = .present hB := by
  decide +kernel
def skippedRabbit : Check := ⟨11, "CodeRabbit", "coderabbitai", hB, "completed", "skipped"⟩
def unreviewed : Reads := withChecks [gateRun, skippedRabbit]
theorem noBotReviewIsPresented :
    stepOf (r := { reads with reviews := some [] }) = .present hB := by decide +kernel
theorem aSkippedRabbitCheckAndNoReviewIsPresented : stepOf (r := unreviewed) = .present hB := by
  decide +kernel
theorem aGateRunFromAnotherAppIsNoGate :
    gateOf hB [⟨12, "gate", "other-app", hB, "completed", "success"⟩] = .missing := by decide +kernel
theorem theNewestGateRunCounts :
    gateOf hB [gateRun, ⟨12, "gate", "github-actions", hB, "completed", "cancelled"⟩] =
      .cancelled := by decide +kernel
theorem aGateRunAtAnotherHeadIsNoGate :
    gateOf hB [⟨12, "gate", "github-actions", hA, "completed", "success"⟩] = .missing := by
  decide +kernel
theorem aRunningGateIsPending :
    gateOf hB [⟨12, "gate", "github-actions", hB, "in_progress", ""⟩] = .pending := by decide +kernel
theorem aTimedOutGateIsRed :
    gateOf hB [⟨12, "gate", "github-actions", hB, "completed", "timed_out"⟩] = .failure := by
  decide +kernel
theorem theContentIdsAsked : contentIdCommits (o (g := withSource (source (head := hA)))) = [hB, hA] := by
  decide +kernel
theorem eachFailedReadIsIncomplete :
    [complete { g with protection := none } pull reads, complete { g with stacked := none } pull reads,
     complete { g with verdictCells := none } pull reads,
     complete g pull { reads with comments := none },
     complete g pull { reads with reviewComments := none },
     complete g pull { reads with reviews := none }, complete g pull { reads with activity := none },
     complete g pull { reads with files := none }, complete g pull { reads with checks := none },
     complete g pull reads] =
      [false, false, false, false, false, false, false, false, false, true] := by decide +kernel

def planOf (p : Pull := pull) (r : Reads := reads) : Land.Plan :=
  Land.plan (Land.queueOf [o g p r git])
def rename (t : Stamp) : Post := ⟨owner, none, t, t, "rename", none⟩
def renamed (t : Stamp) : Post := ⟨owner, none, t, t, "Renamed." ++ footer, none⟩

theorem aTypedApprovalOnATrustPathIsMerged : planOf = .merge 7 hB := by decide +kernel
theorem aLinkedRowLeavesTheTypedApprovalToMerge :
    Land.plan (Land.queueOf [o { g with verdictCells := rows (dash linked7) } pull reads git]) =
      .merge 7 hB := by decide +kernel
theorem aLinkToAnotherNumberStillHolds :
    stepOf (g := { g with verdictCells := rows (dash linked7To8) }) = .stop .held := by
  decide +kernel

def unreviewedPlan (g : Global := g) (p : Pull := pull) (r : Reads := unreviewed) (x : Git := git) :
    Land.Plan := Land.plan (Land.queueOf [o g p r x])

theorem noBotReviewIsMerged : unreviewedPlan = .merge 7 hB := by decide +kernel
theorem noBotReviewAndNoVerdictIsNotMerged :
    unreviewedPlan (g := { g with provenance := some [] }) = .idle := by decide +kernel
theorem noBotReviewAndAVerdictOnTheAuthorsModelIsNotMerged :
    unreviewedPlan (g := withSource (source (some "claude-opus-4-6"))) = .idle := by decide +kernel
theorem noBotReviewAndARedGateIsNotMerged :
    unreviewedPlan (r := withChecks [{ gateRun with conclusion := "failure" }, skippedRabbit]) =
      .idle := by decide +kernel
theorem noBotReviewAndARunningGateIsNotMerged :
    unreviewedPlan (r := withChecks [{ gateRun with status := "in_progress", conclusion := "" },
      skippedRabbit]) = .idle := by decide +kernel
theorem noBotReviewAndABehindBaseIsPushedNotMerged :
    unreviewedPlan (x := ⟨[(hB, "id-1"), (hA, "id-1"), (hC, "id-1")], .clean hC⟩) =
      .push 7 hB hC := by decide +kernel
theorem noBotReviewAndAConflictIsNotMerged :
    unreviewedPlan (x := ⟨git.ids, .conflict⟩) = .idle := by decide +kernel
theorem noBotReviewAndAnUnansweredOwnerCommentIsNotMerged :
    unreviewedPlan (r := { unreviewed with comments := some [question, land] }) = .idle := by
  decide +kernel
theorem noBotReviewAndASpecPathWithoutTheLabelIsNotMerged :
    unreviewedPlan (r := { unreviewed with files := some ["core/Mitos/Core/Graph.lean"] }) =
      .idle := by decide +kernel
theorem noBotReviewAndADraftIsNotMerged :
    unreviewedPlan (p := { pull with draft := true }) = .idle := by decide +kernel
theorem noBotReviewAndUnenforcedProtectionIsNotMerged :
    unreviewedPlan (g := { g with protection := some { protection with admins := false } }) =
      .idle := by decide +kernel
theorem noBotReviewAndAHoldIsNotMerged :
    unreviewedPlan (r := { unreviewed with comments := some [land,
      ⟨950, owner, none, 20261114080100, 20261114080100, "/hold"⟩] }) = .idle := by decide +kernel
theorem noBotReviewAndNoLandIsNotMerged :
    unreviewedPlan (r := { unreviewed with comments := some [] }) = .idle := by decide +kernel

theorem anAnsweredReviewCommentAfterTheApprovalRetiresIt :
    planOf (r := withReviewComments [rename 20261114080100, renamed 20261114080200]) = .idle := by
  decide +kernel
theorem aReviewCommentInTheApprovalsSecondRetiresIt :
    planOf (r := withReviewComments [rename 20261114080000, renamed 20261114080100]) = .idle := by
  decide +kernel
theorem aReviewCommentEditedAfterTheApprovalRetiresIt :
    planOf (r := withReviewComments
      [⟨owner, none, 20261114075900, 20261114080100, "rename", none⟩, renamed 20261114080200]) = .idle := by
  decide +kernel
theorem aReviewCommentBeforeTheApprovalLeavesIt :
    planOf (r := withReviewComments [rename 20261114075900, renamed 20261114075930]) =
      .merge 7 hB := by decide +kernel
theorem aReviewSummaryWithTextBeforeTheApprovalRetiresIt :
    planOf (r := { reads with
      reviews := some [rabbit, ⟨4, owner, "COMMENTED", hB, 20261114075900, "rename"⟩],
      reviewComments := some [renamed 20261114075930] }) = .idle := by
  decide +kernel
theorem anApprovalTypedAfterAReviewCommentIsMerged :
    planOf (r := { reads with
      comments := some [land, ⟨950, owner, none, 20261114080200, 20261114080200, land.body⟩],
      reviewComments := some [rename 20261114080100, renamed 20261114080130] }) = .merge 7 hB := by
  decide +kernel
theorem aBareLandOnATrustPathIsMerged :
    planOf (r := withComments [{ land with body := "/land" }]) = .merge 7 hB := by decide +kernel
theorem anAppPostedApprovalIsNotMerged :
    planOf (r := withComments [{ land with slug := some "claude" }]) = .idle := by decide +kernel
theorem aLaterTypedCommentAnAgentAnsweredRetiresTheApproval :
    planOf (r := withComments [land, ⟨950, owner, none, 20261114080100, 20261114080100, "wait"⟩,
      ⟨960, owner, some "claude", 20261114080200, 20261114080200, "Waiting." ++ footer⟩]) =
      .idle := by decide +kernel
theorem aSpecPathWithoutTheLabelIsNotMerged :
    planOf (r := { reads with files := some ["core/Mitos/Core/Graph.lean"] }) = .idle := by
  decide +kernel
theorem aSpecPathWithTheLabelIsMerged :
    planOf (p := { pull with labels := ["spec-approved"] })
      (r := { reads with files := some ["examples/acme/models.lock"] }) = .merge 7 hB := by
  decide +kernel
theorem aLaterAgentPostRetiresNothing :
    planOf (r := withComments [land,
      ⟨960, owner, some "claude", 20261114080200, 20261114080200, "Noted." ++ footer⟩]) =
      .merge 7 hB := by decide +kernel


def emptyReview (t : Stamp) : Review := ⟨4, owner, "COMMENTED", hB, t, ""⟩

theorem aSummaryEmptiedAfterTheApprovalRetiresIt :
    planOf (r := { reads with
      reviews := some [rabbit, emptyReview 20261114080100] }) = .idle := by
  decide +kernel
theorem aSummaryEmptiedBeforeTheApprovalRetiresItToo :
    planOf (r := { reads with
      reviews := some [rabbit, emptyReview 20261114075900] }) = .idle := by
  decide +kernel
theorem aReviewWhoseCommentsWereDeletedRetiresIt :
    planOf (r := { reads with
      reviews := some [rabbit, emptyReview 20261114080100],
      reviewComments := some [] }) = .idle := by decide +kernel
theorem anAgentFooterReplyAfterTheApprovalLeavesIt :
    planOf (r := { reads with
      reviews := some [rabbit, emptyReview 20261114080100],
      reviewComments := some [{ renamed 20261114080100 with review := some 4 }] }) =
      .merge 7 hB := by decide +kernel
theorem aDraftedCommentSubmittedAfterTheApprovalRetiresIt :
    planOf (r := { reads with
      reviews := some [rabbit, emptyReview 20261114080100],
      reviewComments := submittedPosts [emptyReview 20261114080100]
        [{ rename 20261114075900 with review := some 4 }] }) = .idle ∧
    planOf (r := { reads with
      comments := some [answer 20261114075930, land],
      reviews := some [rabbit, emptyReview 20261114080100],
      reviewComments := submittedPosts [emptyReview 20261114080100]
        [{ rename 20261114075900 with review := some 4 }] }) = .idle := by
  constructor <;> decide +kernel

theorem aDraftSubmittedBeforeItsAnswerLeavesTheApproval :
    planOf (r := { reads with
      comments := some [answer 20261114075930, land],
      reviews := some [rabbit, emptyReview 20261114075915],
      reviewComments := submittedPosts [emptyReview 20261114075915]
        [{ rename 20261114075900 with review := some 4 }] }) = .merge 7 hB := by decide +kernel
theorem aCommentOfAnUnlistedReviewIsAFailedRead :
    submittedPosts [] [{ rename 20261114075900 with review := some 4 }] = none := by decide +kernel
theorem aDraftedCommentAnswerBeforeSubmissionIsNoAnswer :
    rest g pull { reads with
      reviewComments := submittedPosts [emptyReview 20261114080100]
        [{ rename 20261114075900 with review := some 4 }, renamed 20261114075930] } = false := by
  decide +kernel

def bareAt (t : Stamp) : Comment := ⟨900, owner, none, t, t, "/land"⟩
def noted : Comment :=
  ⟨960, owner, some "claude", 20261114080200, 20261114080200, "Noted." ++ footer⟩
def otherText : Reads := withComments [{ land with body := "approved\n/land" }, noted]
def mergedInAt (t : Stamp) : Reads :=
  { withComments [bareAt t] with
    activity := some (⟨"2026-11-14T07:00:36Z", "pr_merge", owner, hA, hB⟩ :: pushes.drop 1) }
def pushedPull : Pull := { pull with head := hC }
def pushedAfter : Reads :=
  { reads with
    comments := some [bareAt 20261114080000],
    activity := some (⟨"2026-11-14T08:00:30Z", "push", owner, hB, hC⟩ :: pushes),
    reviews := some [{ rabbit with commit := hC }],
    checks := some [{ gateRun with sha := hC }] }
def pushedGit : Git := ⟨[(hC, "id-1"), (hB, "id-1"), (hA, "id-1")], .current⟩
def pushedObs : Obs := obs (withSource (source (head := hC))) pushedPull pushedAfter pushedGit
def labelled : Pull := { pull with labels := ["spec-approved"] }
def onSpec (cs : List Comment) : Reads :=
  { withComments cs with files := some ["examples/acme/models.lock"] }

theorem aBareLandWithOtherTextOnATrustPathIsNotMerged :
    planOf (r := otherText) = .idle ∧ (o (r := otherText)).rest = true ∧
      (o (r := otherText)).word = .unnamed := by decide +kernel
theorem aBareLandBeforeTheUpdatersReplayIsMerged :
    planOf (r := withComments [bareAt 20261114070000]) = .merge 7 hB := by decide +kernel
theorem aBareLandBeforeTheUpdatersReplayPinsTheOlderHead :
    (o (r := withComments [bareAt 20261114070000])).words = [.ownerLand ⟨1800, hA, true⟩] := by
  decide +kernel
theorem aBareLandInTheReplaysSecondHolds :
    stepOf (r := withComments [bareAt 20261114070036]) = .stop .held := by decide +kernel
theorem aBareLandBeforeAnOwnerPushIsStale :
    pushedObs.word = .stale ∧ Land.plan (Land.queueOf [pushedObs]) = .idle ∧
      pushedObs.eligibleBeforeRebase = true := by decide +kernel
theorem aBareLandAfterASubPrMergeIsMerged :
    planOf (r := mergedInAt 20261114080000) = .merge 7 hB := by decide +kernel
theorem aBareLandBeforeASubPrMergeIsStale :
    (o (r := mergedInAt 20261114070000)).word = .stale ∧
      planOf (r := mergedInAt 20261114070000) = .idle := by decide +kernel
theorem aBareLandInASubPrMergesSecondHolds :
    stepOf (r := mergedInAt 20261114070036) = .stop .held := by decide +kernel
theorem aBareLandOnASpecPathWithTheLabelIsNotMerged :
    planOf (p := labelled) (r := onSpec [bareAt 20261114080000]) = .idle := by decide +kernel
theorem aBareLandOnASpecPathDoesNotApprove :
    (o (p := labelled) (r := onSpec [bareAt 20261114080000])).words =
      [.ownerLand ⟨1800, hB, false⟩] := by decide +kernel
theorem aBareLandOnASpecPathIsUnnamed :
    (o (p := labelled) (r := onSpec [bareAt 20261114080000])).word = .unnamed := by decide +kernel
theorem aNamedLandOnASpecPathWithTheLabelIsMerged :
    planOf (p := labelled) (r := onSpec [land]) = .merge 7 hB := by decide +kernel
theorem aBareLandAfterANamedApprovalOnASpecPathIsNotMerged :
    planOf (p := labelled) (r := onSpec [land, { bareAt 20261114080200 with id := 950 }]) =
      .idle := by decide +kernel
theorem theReaderIsToldWhetherThePullRequestNeedsTheLabel :
    (ctx g pull reads).requiresSpec = false ∧
      (ctx g labelled (onSpec [land])).requiresSpec = true ∧
      (ctx g pull { reads with files := none }).requiresSpec = true := by decide +kernel

end Fixture

end MitosGate.Snapshot
