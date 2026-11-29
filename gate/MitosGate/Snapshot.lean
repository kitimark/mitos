import MitosGate.Snapshot.Obs
import MitosGate.Snapshot.Note
import MitosGate.Snapshot.Fixture.Hold
import MitosGate.Snapshot.Fixture.Step
import MitosGate.Snapshot.Fixture.Merge
import MitosGate.Snapshot.Fixture.Retire
import MitosGate.Snapshot.Fixture.Bare
import MitosGate.Snapshot.NoteFixtures
import MitosGate.Provenance.Fixtures

namespace MitosGate.Snapshot

open Lean in
#eval show CoreM Unit from do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let fixtures := (← getEnv).constants.fold (fun acc n c =>
    if ((`MitosGate.Snapshot.Fixture).isPrefixOf n ||
        (`MitosGate.Provenance.Fixture).isPrefixOf n) && c.isTheorem then acc.push n else acc) #[]
  if fixtures.isEmpty then throwError "no fixture theorem found"
  for n in [``failedReadHolds, ``enforcedNeedsProtection, ``updatableNeedsTheGuard,
      ``unreadFilesAreKept, ``onlyTheOwnerOrADelegateQueues, ``greenIsTheNewestGateRun,
      ``specMergeNamesItsCommit,
      ``pushesAreTheActivity, ``verdictsFromTheSource, ``restNeedsSourceGuard,
      ``Provenance.projectionPreservesEvents, ``Provenance.admittedRequiredHasEffort,
      ``Provenance.eligibleNeedsAdmission, ``Provenance.projectionEligibility,
      ``Provenance.render_isDecoded, ``Provenance.absentAuthorOf,
      ``Provenance.unknownAdmitted, ``Provenance.unknownRequiredHasEffort,
      ``ModelIdentity.reportedDifferent_eq, ``ModelIdentity.absentDifferentNeedsKnown,
      ``ModelIdentity.canonicalOutsideNotClaude, ``ModelIdentity.fableKeyIsNeverOpus,
      ``ModelIdentity.fableKeysAreOneFamily, ``Land.reportedCovered_iff, ``obs_projection,
      ``reviewCommentsSpeakWhenSubmitted, ``restNeedsAnswersAndTheLabel,
      ``keptMergeIsTheOwnersTypedApproval, ``everyFailedReadIsNamed, ``unmetRestIsNamed,
      ``noOwnerWordWhereTheOwnerDecidedNothing, ``ownerWordIsTheCompleteReadsWord,
      ``ownerWordNeedsItsReads] ++ fixtures.toList do
    for a in ← collectAxioms n do
      unless standard.contains a do
        throwError "{n} depends on the axiom {a}"

end MitosGate.Snapshot
