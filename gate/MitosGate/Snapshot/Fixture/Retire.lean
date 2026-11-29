import MitosGate.Snapshot.Obs
import MitosGate.Snapshot.Fixture.World

namespace MitosGate.Snapshot

open Land (Sha Pr Teammate Obs Verdict Author Result Base Gate Word Mark Push Entry)
open Speech (Comment Stamp lines lead blank isSha hex digit)

namespace Fixture

def rename (t : Stamp) : Post := ⟨owner, none, t, t, "rename", none⟩
def renamed (t : Stamp) : Post := ⟨owner, none, t, t, "Renamed." ++ footer, none⟩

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

end Fixture

end MitosGate.Snapshot
