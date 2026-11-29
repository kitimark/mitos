import MitosGate.Snapshot.Obs
import MitosGate.Snapshot.Fixture.World

namespace MitosGate.Snapshot

open Land (Sha Pr Teammate Obs Verdict Author Result Base Gate Word Mark Push Entry)
open Speech (Comment Stamp lines lead blank isSha hex digit)

namespace Fixture

theorem aBareLandOnATrustPathIsMerged :
    planOf (r := withComments [{ land with body := "/land" }]) = .merge 7 hB := by decide +kernel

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
