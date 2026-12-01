import MitosGate.Snapshot.Obs
import MitosGate.Snapshot.Fixture.World

namespace MitosGate.Snapshot

open Land (Sha Pr Teammate Obs Verdict Author Result Base Gate Word Mark Push Entry)
open Speech (Comment Stamp lines lead blank isSha hex digit)

namespace Fixture

theorem allReadAndCoveredIsPresented : step0 = .present hB := by decide +kernel
theorem theOwnersLandIsTheEntry : o0.words = [.ownerLand ⟨1800, hB, true⟩] := by decide +kernel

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
theorem anAstraPassOnATrustPathCoversASonnetAuthor :
    stepOf (g := withSource astraSource) = .present hB := by decide +kernel
theorem anAstraAuthorIsNotCoveredByItsOwnModel :
    stepOf (g := withSource { astraSource with author :=
      ⟨hB, ⟨"openai", "actual-builder", some "gpt-6.2-astra", none⟩⟩ }) =
      .stop .notEligible := by decide +kernel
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

end Fixture

end MitosGate.Snapshot
