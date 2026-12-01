import MitosGate.Snapshot.Obs
import MitosGate.Snapshot.Fixture.World

namespace MitosGate.Snapshot

open Land (Sha Pr Teammate Obs Verdict Author Result Base Gate Word Mark Push Entry)
open Speech (Comment Stamp lines lead blank isSha hex digit)

namespace Fixture

def cancelledGate : Check := ⟨12, "gate", "github-actions", hB, "completed", "cancelled"⟩
def byOwner : String := "The run was canceled by @kitimark."
def byGroup : String := "Canceling since a higher priority waiting request for ci-114 exists"
def overTime : String := "The job has exceeded the maximum execution time of 20m0s"
def cancelledRun (attempt : Nat := 1)
    (cancelledAnnotations : List String := [byOwner, "The operation was canceled."])
    (checkId : Nat := 12) (head : Sha := hB) (jobs : List Nat := [11, 12])
    (conclusion : String := "cancelled") : GateRun :=
  .completed checkId head attempt conclusion jobs cancelledAnnotations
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
    gateAt (some (cancelledRun (cancelledAnnotations := [byOwner, overTime]))) = .failure ∧
      writeAt (some (cancelledRun (cancelledAnnotations := [byOwner, overTime]))) = .idle := by
  decide +kernel
theorem aCancelThatNamesNobodyIsRed :
    gateAt (some (cancelledRun (cancelledAnnotations := [byGroup]))) = .failure := by decide +kernel
theorem aRunRunningAgainIsPendingAndWritesNoRerun :
    gateAt (some (.running 12 hB 2)) = .pending ∧
      writeAt (some (.running 12 hB 2)) = .idle ∧
      stepAt (some (.running 12 hB 2)) = .awaitGate hB := by decide +kernel
theorem anUnreadRunIsRed : gateAt none = .failure ∧ writeAt none = .idle := by decide +kernel
theorem theRunOfAnotherCheckIsRed :
    gateAt (some (cancelledRun (checkId := 10))) = .failure := by decide +kernel
theorem aRunAtAnotherHeadIsRed : gateAt (some (cancelledRun (head := hA))) = .failure := by
  decide +kernel
theorem aLatestAttemptWithoutTheCheckIsRed :
    gateAt (some (cancelledRun (jobs := [21, 22]))) = .failure := by decide +kernel
theorem theRunOfAnotherPullRequestIsNotRead :
    (o { g with gateRuns := [(8, cancelledRun)] } (r := cancelledChecks)).gate = .failure := by
  decide +kernel
theorem aNewerGreenGateIsGreenWhateverTheRun :
    gateAt (some (cancelledRun 3)) { reads with checks := some [cancelledGate, { gateRun with id := 13 }] } =
      .success := by decide +kernel

def failedGate : Check := { cancelledGate with conclusion := "failure" }
def failedChecks : Reads := { reads with checks := some [gateRun, failedGate] }
def writeOn (y : Option GateRun) (r : Reads) : Land.Write :=
  Land.write (some mainRead) (Land.queueOf [o (runRead y) (r := r)])

theorem aFailedGateSomeoneCancelledIsRerun :
    gateAt (some cancelledRun) failedChecks = .cancelled ∧
      writeOn (some cancelledRun) failedChecks = .rerun 7 hB := by decide +kernel
theorem aFailedGateAtItsSecondAttemptIsRerun :
    writeOn (some (cancelledRun 2)) failedChecks = .rerun 7 hB := by decide +kernel
theorem aFailedGateAtItsThirdAttemptIsRed :
    gateAt (some (cancelledRun 3)) failedChecks = .failure ∧
      writeOn (some (cancelledRun 3)) failedChecks = .idle := by decide +kernel
theorem aFailedGateAtItsFourthAttemptIsRed :
    gateAt (some (cancelledRun 4)) failedChecks = .failure := by decide +kernel
theorem aTimedOutJobOnAFailedGateIsRed :
    gateAt (some (cancelledRun (cancelledAnnotations := [byOwner, overTime]))) failedChecks = .failure := by
  decide +kernel
theorem aConcurrencyCancelOnAFailedGateIsRed :
    gateAt (some (cancelledRun (cancelledAnnotations := [byGroup]))) failedChecks = .failure := by
  decide +kernel
theorem aFailedGateWhoseRunFailedIsRed :
    gateAt (some (cancelledRun (conclusion := "failure"))) failedChecks = .failure := by
  decide +kernel
theorem aFailedGateRunningAgainIsPending :
    gateAt (some (.running 12 hB 2)) failedChecks = .pending := by decide +kernel
theorem aFailedGateWithNoRunIsRed : gateAt none failedChecks = .failure := by decide +kernel
theorem aSkippedGateStaysSkipped :
    gateAt (some cancelledRun) { reads with checks := some [{ gateRun with conclusion := "skipped" }] } =
      .skipped := by decide +kernel
theorem aTimedOutCheckIsNotReadFromItsRun :
    gateAt (some cancelledRun) { reads with checks := some [{ cancelledGate with conclusion := "timed_out" }] } =
      .failure := by decide +kernel

end Fixture

end MitosGate.Snapshot
