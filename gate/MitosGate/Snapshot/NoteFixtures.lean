import MitosGate.Snapshot.Fixtures
import MitosGate.Snapshot.Note

namespace MitosGate.Snapshot

namespace Fixture

def noteOf (g : Global := g) (p : Pull := pull) (r : Reads := reads) : Note := note g p r git

theorem aCompleteAdmittedReadNotesNothing : noteOf = ⟨[], [], true, some .stands⟩ := by
  decide +kernel
theorem eachFailedReadIsNoted :
    [(noteOf (g := { g with protection := none })).unread,
     (noteOf (g := { g with stacked := none })).unread,
     (noteOf (g := { g with verdictCells := none })).unread,
     (noteOf (r := { reads with comments := none })).unread,
     (noteOf (r := { reads with reviewComments := none })).unread,
     (noteOf (r := { reads with reviews := none })).unread,
     (noteOf (r := { reads with activity := none })).unread,
     (noteOf (r := { reads with files := none })).unread,
     (noteOf (r := { reads with checks := none })).unread] =
      [[.protection], [.stacks], [.dashboard], [.comments], [.reviewComments], [.reviews],
       [.activity], [.files], [.checks]] := by decide +kernel
theorem aLinkToAnotherNumberIsAnUnreadDashboard :
    (noteOf (g := { g with verdictCells := rows (dash linked7To8) })).unread =
      [.dashboard] ∧
    (noteOf (g := { g with verdictCells := rows (dash linked7) })).unread = [] := by
  decide +kernel
theorem unreadProvenanceIsNoted :
    (noteOf (g := { g with provenance := none })).unmet = [.provenance] := by decide +kernel
theorem aMissingEntryIsNoted :
    (noteOf (g := { g with provenance := some [] })).unmet = [.entry] := by decide +kernel
theorem anAuthorWithoutAModelIsNoted :
    (noteOf (g := withSource (source none))).unmet = [.author] := by decide +kernel
theorem anAuthorAtOtherContentIsNoted :
    (note (withSource (source (head := hA))) pull reads
      ⟨[(hB, "id-1"), (hA, "id-2")], .current⟩).unmet = [.author] := by decide +kernel
theorem aVerdictByTheAuthorsModelIsNoted :
    (noteOf (g := withSource (source (some "claude-opus-4-6")))).unmet = [.verdict] := by
  decide +kernel
theorem anUnansweredQuestionIsNoted :
    (noteOf (r := withComments [question, land])).unmet = [.unanswered] := by decide +kernel
theorem aBodyWithoutTheFooterIsNoted :
    (noteOf (p := { pull with body := "Why." })).unmet = [.footer] := by decide +kernel
theorem aSpecPathWithoutTheLabelIsNoted :
    (noteOf (r := { reads with files := some ["core/Mitos/Core/Graph.lean"] })).unmet =
      [.label] := by decide +kernel
theorem unreadFilesAreNotedAsASpecPath :
    (noteOf (r := { reads with files := none })).unmet = [.label] := by decide +kernel
theorem theOwnerDecidesByALandOrAHold :
    [(noteOf).ownerMayDecide, (noteOf (r := withComments [])).ownerMayDecide,
     (noteOf (r := withComments [question])).ownerMayDecide,
     (noteOf (r := withComments [{ land with body := "/hold" }])).ownerMayDecide,
     (noteOf (r := { reads with comments := none })).ownerMayDecide] =
      [true, false, false, true, true] := by decide +kernel

def unreadDashboard : Global := { g with verdictCells := none }
def laterComment (body : String) : Speech.Comment :=
  ⟨950, owner, none, 20261114080100, 20261114080100, body⟩
def wordsAt (r : Reads) (p : Pull := pull) : Option Land.OwnerWord × Land.OwnerWord :=
  ((note unreadDashboard p r git).ownerWord, (obs unreadDashboard p r git).word)

theorem aStandingLandIsNotedBesideAFailedRead : wordsAt reads = (some .stands, .held) := by
  decide +kernel
theorem aLaterCommentIsNotedBesideAFailedRead :
    wordsAt (withComments [land, laterComment "wait"]) = (some .spoke, .held) := by decide +kernel
theorem aHoldIsNotedBesideAFailedRead :
    wordsAt (withComments [land, laterComment "/hold"]) = (some .held, .held) := by decide +kernel
theorem anEditIsNotedBesideAFailedRead :
    wordsAt (withComments [{ question with updated := 20261114080100 }, land]) =
      (some .held, .held) := by decide +kernel
theorem aLandBeforeAPushIsNotedBesideAFailedRead :
    wordsAt (withActivity (⟨"2026-11-14T08:30:00Z", "push", owner, hB, hC⟩ :: pushes))
      { pull with head := hC } = (some .stale, .held) := by decide +kernel
theorem aBareLandOnASpecPathIsNotedBesideAFailedRead :
    wordsAt { withComments [{ land with body := "/land" }] with
      files := some ["core/Mitos/Core/Graph.lean"] } = (some .unnamed, .held) := by
  decide +kernel
theorem aBareLandOnAKeptPathStandsBesideAFailedRead :
    wordsAt (withComments [{ land with body := "/land" }]) = (some .stands, .held) := by
  decide +kernel
theorem noOwnerWordIsNotedBesideAFailedRead :
    wordsAt (withComments [question]) = (some .none, .held) := by decide +kernel
theorem theWordIsNotedOnlyWhereItsReadsSucceeded :
    [(noteOf (g := { g with protection := none })).ownerWord,
     (noteOf (g := { g with stacked := none })).ownerWord,
     (noteOf (g := { g with verdictCells := none })).ownerWord,
     (noteOf (r := { reads with comments := none })).ownerWord,
     (noteOf (r := { reads with reviewComments := none })).ownerWord,
     (noteOf (r := { reads with reviews := none })).ownerWord,
     (noteOf (r := { reads with activity := none })).ownerWord,
     (noteOf (r := { reads with files := none })).ownerWord,
     (noteOf (r := { reads with checks := none })).ownerWord] =
      [some .stands, some .stands, some .stands, none, none, none, none, none, some .stands] := by
  decide +kernel
theorem aBareLandWithoutTheActivityIsNoWord :
    (noteOf (r := { withComments [{ land with body := "/land" }] with activity := none })).ownerWord =
      none ∧
    (wordObs g pull { withComments [{ land with body := "/land" }] with activity := none } git).word =
      .held := by decide +kernel
theorem eachWordHasTheNameLandPrints :
    ownerWords.map ownerWordName = ["none", "held", "unnamed", "spoke", "stale", "stands"] := by
  decide +kernel

end Fixture

end MitosGate.Snapshot
