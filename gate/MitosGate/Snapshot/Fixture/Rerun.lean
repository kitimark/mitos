import MitosGate.Snapshot.Obs
import MitosGate.Snapshot.Fixture.World

namespace MitosGate.Snapshot

open Land (Sha Pr Teammate Obs Verdict Author Result Base Gate Word Mark Push Entry)
open Speech (Comment Stamp lines lead blank isSha hex digit)

namespace Fixture

/-! The annotations are the ones of real runs that `land.sh`'s test replays: 43724947711 (cancelled
by the owner at its second attempt), 44314571686 (a job timed out) and 42628265474 (cancelled by a
concurrency group). -/

def cancelledGate : Check := ⟨12, "gate", "github-actions", hB, "completed", "cancelled"⟩
def byOwner : String := "The run was canceled by @kitimark."
def byGroup : String := "Canceling since a higher priority waiting request for ci-114 exists"
def overTime : String := "The job has exceeded the maximum execution time of 20m0s"
def cancelledRun (attempt : Nat := 1) (notes : List String := [byOwner, "The operation was canceled."]) :
    GateRun :=
  ⟨12, hB, "completed", "cancelled", attempt, [11, 12], notes⟩
def cancelledChecks : Reads := { reads with checks := some [gateRun, cancelledGate] }
def runRead (y : Option GateRun) : Global := { g with gateRuns := (y.map fun y => [(7, y)]).getD [] }
def gateAt (y : Option GateRun) (r : Reads := cancelledChecks) : Gate := (o (runRead y) (r := r)).gate
def stepAt (y : Option GateRun) : Land.Step := stepOf (runRead y) (r := cancelledChecks)
def mainRead : Sha := "e49e025aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
def writeAt (y : Option GateRun) : Land.Write :=
  Land.write (some mainRead) (Land.queueOf [o (runRead y) (r := cancelledChecks)])

theorem aGateSomeoneCancelledIsRerun :
    gateAt (some cancelledRun) = .cancelled ∧ writeAt (some cancelledRun) = .rerun 7 hB := by
  decide +kernel
theorem aGateCancelledAtItsSecondAttemptIsRerun :
    writeAt (some (cancelledRun 2)) = .rerun 7 hB := by decide +kernel
theorem aGateCancelledAtItsThirdAttemptIsRedAndWritesNoRerun :
    gateAt (some (cancelledRun 3)) = .failure ∧ writeAt (some (cancelledRun 3)) = .idle ∧
      stepAt (some (cancelledRun 3)) = .stop (.stuck .red) := by decide +kernel
theorem aTimedOutJobIsRed :
    gateAt (some (cancelledRun (notes := [byOwner, overTime]))) = .failure ∧
      writeAt (some (cancelledRun (notes := [byOwner, overTime]))) = .idle := by decide +kernel
theorem aCancelThatNamesNobodyIsRed :
    gateAt (some (cancelledRun (notes := [byGroup]))) = .failure := by decide +kernel
theorem aRunRunningAgainIsPendingAndWritesNoRerun :
    gateAt (some ⟨12, hB, "in_progress", "", 2, [], []⟩) = .pending ∧
      writeAt (some ⟨12, hB, "in_progress", "", 2, [], []⟩) = .idle ∧
      stepAt (some ⟨12, hB, "in_progress", "", 2, [], []⟩) = .awaitGate hB := by decide +kernel
theorem anUnreadRunIsRed : gateAt none = .failure ∧ writeAt none = .idle := by decide +kernel
theorem theRunOfAnotherCheckIsRed :
    gateAt (some { cancelledRun with check := 10 }) = .failure := by decide +kernel
theorem aRunAtAnotherHeadIsRed : gateAt (some { cancelledRun with head := hA }) = .failure := by
  decide +kernel
theorem aLatestAttemptWithoutTheCheckIsRed :
    gateAt (some { cancelledRun with jobs := [21, 22] }) = .failure := by decide +kernel
theorem theRunOfAnotherPullRequestIsNotRead :
    (o { g with gateRuns := [(8, cancelledRun)] } (r := cancelledChecks)).gate = .failure := by
  decide +kernel
theorem aNewerGreenGateIsGreenWhateverTheRun :
    gateAt (some (cancelledRun 3)) { reads with checks := some [cancelledGate, { gateRun with id := 13 }] } =
      .success := by decide +kernel

end Fixture

end MitosGate.Snapshot
