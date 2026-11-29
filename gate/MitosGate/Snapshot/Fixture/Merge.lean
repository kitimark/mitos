import MitosGate.Snapshot.Obs
import MitosGate.Snapshot.Fixture.World

namespace MitosGate.Snapshot

open Land (Sha Pr Teammate Obs Verdict Author Result Base Gate Word Mark Push Entry)
open Speech (Comment Stamp lines lead blank isSha hex digit)

namespace Fixture

theorem aTypedApprovalOnATrustPathIsMerged : planOf = .merge 7 hB := by decide +kernel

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

end Fixture

end MitosGate.Snapshot
