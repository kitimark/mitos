import MitosGate.Snapshot.Obs
import MitosGate.Snapshot.Fixture.World

namespace MitosGate.Snapshot

open Land (Sha Pr Teammate Obs Verdict Author Result Base Gate Word Mark Push Entry)
open Speech (Comment Stamp lines lead blank isSha hex digit)

namespace Fixture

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
theorem unreadIssueHolds : stepOf (g := { g with issueRead := false }) = .stop .held := by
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

theorem eachFailedReadIsIncomplete :
    [complete { g with protection := none } pull reads, complete { g with stacked := none } pull reads,
     complete { g with issueRead := false } pull reads,
     complete g pull { reads with comments := none },
     complete g pull { reads with reviewComments := none },
     complete g pull { reads with reviews := none }, complete g pull { reads with activity := none },
     complete g pull { reads with files := none }, complete g pull { reads with checks := none },
     complete g pull reads] =
      [false, false, false, false, false, false, false, false, false, true] := by decide +kernel

end Fixture

end MitosGate.Snapshot
