import MitosGate.Snapshot.Obs
import MitosGate.Snapshot.Note
import MitosGate.Snapshot.Fixture.Hold
import MitosGate.Snapshot.Fixture.Step
import MitosGate.Snapshot.Fixture.Merge
import MitosGate.Snapshot.Fixture.Retire
import MitosGate.Snapshot.Fixture.Bare
import MitosGate.Snapshot.Fixture.Rerun
import MitosGate.Snapshot.NoteFixtures
import MitosGate.Provenance.Fixtures
import MitosGate.Provenance.OutsideFixtures
import MitosGate.Provenance.Compatibility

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
      ``gateReadOnlyNarrowsCancelled, ``cancelledGateMayBeRerun, ``rerunHasAnAttemptLeft,
      ``noRerunAtTheLimit,
      ``specMergeNamesItsCommit,
      ``pushesAreTheActivity, ``verdictsFromTheSource, ``restNeedsSourceGuard,
      ``Provenance.projectionPreservesEvents, ``Provenance.admittedRequiredHasEffort,
      ``Provenance.eligibleNeedsAdmission, ``Provenance.projectionEligibility,
      ``Provenance.render_isDecoded, ``Provenance.absentAuthorOf,
      ``Provenance.unknownAdmitted, ``Provenance.unknownRequiredHasEffort,
      ``Provenance.highEnough_iff, ``Provenance.openAiOtherFamily_iff, ``Provenance.mainAdmissionPreserved,
      ``Provenance.openAiGptAnotherGiver_iff, ``Provenance.openAiGptTopTier_iff,
      ``Provenance.admissionBefore831Preserved, ``Provenance.eligibilityBefore831Preserved,
      ``ModelIdentity.unknownAcceptedVerifier, ``ModelIdentity.gptForReportedClaude,
      ``ModelIdentity.openAiVerifier_iff, ``ModelIdentity.knownGptIndependentOfClaude, ``ModelIdentity.openAiTopTier_iff,
      ``ModelIdentity.knownGptKey, ``ModelIdentity.knownGptFamiliesDiffer_iff, ``ModelIdentity.gptOnGptVerifier_iff,
      ``ModelIdentity.reportedDifferent_eq, ``ModelIdentity.absentDifferentNeedsKnown,
      ``ModelIdentity.canonicalOutsideNotClaude, ``ModelIdentity.fableKeyIsNeverOpus,
      ``ModelIdentity.fableKeysAreOneFamily, ``Land.reportedCovered_iff, ``obs_projection,
      ``reviewCommentsSpeakWhenSubmitted, ``restNeedsAnswersAndTheLabel,
      ``keptMergeIsTheOwnersTypedApproval, ``everyFailedReadIsNamed, ``unmetRestIsNamed,
      ``noOwnerWordWhereTheOwnerDecidedNothing, ``ownerWordIsTheCompleteReadsWord,
      ``ownerWordNeedsItsReads, ``Apps.outsideIsSound, ``Apps.slugsDistinct, ``Apps.find?_claude,
      ``Apps.find?_self, ``Apps.vendorIsCanonical, ``Apps.omittedModelIsAnAbsentAuthor,
      ``ModelIdentity.outsideModelIsNotClaude,
      ``ModelIdentity.outsideModelDiffersFromEveryClaudeJudge,
      ``ModelIdentity.reportedOutsideModels, ``ModelIdentity.claudeIdsAreNotOutsideModels,
      ``ModelIdentity.aliasesPlaceholdersAndModesAreNotOutsideModels,
      ``Provenance.Outside.providerIsTheOpener, ``Provenance.Outside.claudeOnlyFromTheClaudeApp,
      ``Provenance.Outside.outsideAuthorIsAClaim, ``Provenance.Outside.outsideModelIsNeverClaude,
      ``Provenance.Outside.harnessNamesItsModel, ``Provenance.Outside.botHeadWasPushedByTheBot,
      ``Provenance.Outside.recordBesideClaimsHolds,
      ``Provenance.Outside.withoutAnAppNothingIsAnAuthor, ``Provenance.Outside.unknownAppHolds,
      ``Provenance.Outside.otherAppsCannotClaim, ``Provenance.Outside.editsCannotClaim,
      ``Provenance.Outside.modelessOutsideAuthorIsAbsent, ``Provenance.Outside.reasonsFitTheHook] ++
      fixtures.toList do
    for a in ← collectAxioms n do
      unless standard.contains a do
        throwError "{n} depends on the axiom {a}"

end MitosGate.Snapshot
