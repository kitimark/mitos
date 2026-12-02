import MitosGate.OwnerReview

namespace MitosGate.OwnerReview.Fixtures

set_option warningAsError true

private def pull : Pull := ⟨"fixture/sample", 7⟩
private def headA : ReviewedHead := ⟨"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", by decide⟩
private def headB : ReviewedHead := ⟨"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb", by decide⟩

private def reviewA : Review pull where
  reviewId := ⟨10, by decide⟩
  head := headA
  created := 20261201120000
  result := .pass
  publicationPresent := true
  passEvidence := .eligible ⟨⟨30, by decide⟩, headB, "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee"⟩

private def reviewB : Review pull :=
  {reviewA with reviewId := ⟨11, by decide⟩, created := 20261201120001}

private def owner (command : Command) : AuthenticatedOwnerCommand pull :=
  ⟨⟨20, by decide⟩, 20261201120001, command⟩

private def later : Review pull :=
  {reviewA with reviewId := ⟨21, by decide⟩, created := (owner .bare).created}

private def capture (reviews : List (Review pull)) : Creation pull :=
  ⟨(owner .bare).commentId, .allowed, some headA, some reviews⟩

private def coordinates (answer : Except Blocker (Binding pull)) :
    Except Blocker (Nat × String × Nat) :=
  answer.map fun b => (b.ownerComment.val, b.head.val, b.reviewId.val)

private def current : Current pull :=
  ⟨headA, some (owner .bare).commentId, some reviewA, .clear, true, true⟩

private def checkOriginal (state : Current pull) : Except Blocker Unit :=
  (bind (some (owner .bare)) (capture [reviewA])).bind (check · state)

example : coordinates (bind (some (owner .bare)) (capture [reviewA])) =
    .ok (20, headA.val, 10) := by rfl

example : coordinates (bind (some (owner .bare)) (capture [reviewB])) =
    .ok (20, headA.val, 11) := by rfl

example : bind (some (owner .bare)) (capture [reviewA]) =
    bind (some (owner (.explicit headA reviewA.reviewId))) (capture [reviewA]) := by rfl

example : bind (some (owner .bare)) (capture [reviewA, reviewB]) =
    .error .ambiguousReview := by rfl

example : coordinates (bind (some (owner (.explicit headA reviewB.reviewId)))
    (capture [reviewA, reviewB])) = .ok (20, headA.val, 11) := by rfl

example : bind (some (owner (.explicit headB reviewA.reviewId))) (capture [reviewA]) =
    .error .noEligibleReview := by rfl

example : bind (some (owner .bare)) (capture [{reviewA with head := headB}]) =
    .error .noEligibleReview := by rfl

example : bind (some (owner .bare)) (capture []) =
    .error .noEligibleReview := by rfl

example : bind (some (owner .bare)) (capture [{reviewA with passEvidence := .ineligible}]) =
    .error .noEligibleReview := by rfl

example : bind (some (owner .bare)) (capture [{reviewA with result := .hold}]) =
    .error .noEligibleReview := by rfl

example : bind (some (owner .bare))
    (capture [reviewA, {reviewB with passEvidence := .unknown}]) =
    .error .unresolvedReview := by rfl

example : bind (some (owner .bare))
    (capture [reviewA, {reviewB with publicationPresent := false}]) =
    .error .unresolvedReview := by rfl

example : bind (some (owner (.explicit headA reviewB.reviewId)))
    (capture [reviewA, {reviewB with publicationPresent := false}]) =
    .error .unresolvedReview := by rfl

example : coordinates (bind (some (owner (.explicit headA reviewA.reviewId)))
    (capture [reviewA, {reviewB with publicationPresent := false}])) =
    .ok (20, headA.val, 10) := by rfl

example : coordinates (bind (some (owner .bare))
    (capture [reviewA, {reviewB with passEvidence := .ineligible}])) =
    .ok (20, headA.val, 10) := by rfl

example : bind (some (owner .bare)) {capture [reviewA] with reviewHistory := none} =
    .error .incompleteHistory := by rfl

example : bind (some (owner .bare)) {capture [reviewA] with ownerComment := later.reviewId} =
    .error .wrongCreationEvent := by rfl

example : bind none (capture [reviewA]) =
    .error .missingOwnerAuthentication := by rfl

example : bind (some (owner .bare)) {capture [reviewA] with headAtCreation := none} =
    .error .missingCreationHead := by rfl

example : bind (some (owner .bare)) {capture [reviewA] with barePolicy := .unknown} =
    .error .missingPathEvidence := by rfl

example : bind (some (owner .bare)) {capture [reviewA] with barePolicy := .explicitHeadRequired} =
    .error .explicitHeadRequired := by rfl

example : coordinates (bind (some (owner (.explicit headA reviewA.reviewId)))
    {capture [reviewA] with barePolicy := .explicitHeadRequired, headAtCreation := none}) =
    .ok (20, headA.val, 10) := by rfl

example : bind (some (owner .bare)) (capture [reviewA, reviewA]) =
    .error .inconsistentHistory := by rfl

example : bind (some (owner .bare)) (capture [reviewB, reviewA]) =
    .error .inconsistentHistory := by rfl

example : bind (some (owner .bare))
    (capture [reviewA, {reviewB with created := 20261201115959}]) =
    .error .inconsistentHistory := by rfl

example : bind (some (owner .bare))
    (capture [reviewA, {reviewB with created := reviewA.created}]) =
    .error .ambiguousReview := by rfl

example : bind (some (owner .bare)) (capture [{reviewA with created := 20261201120002}]) =
    .error .inconsistentHistory := by rfl

example : bind (some (owner .bare)) (capture [reviewA, later]) =
    bind (some (owner .bare)) (capture [reviewA]) := by rfl

example : bind (some (owner .bare)) (capture [later]) =
    .error .noEligibleReview := by rfl

example : bind (some (owner (.explicit headA later.reviewId))) (capture [later]) =
    .error .noEligibleReview := by rfl

example : checkOriginal current = .ok () := by rfl

example : checkOriginal {current with head := headB} = .error .staleHead := by rfl

example : checkOriginal {current with activeOwnerComment := none} =
    .error .inactiveOwnerCommand := by rfl

example : checkOriginal {current with activeOwnerComment := some later.reviewId} =
    .error .inactiveOwnerCommand := by rfl

example : checkOriginal {current with selectedReview := some later} =
    .error .boundReviewUnavailable := by rfl

example : checkOriginal {current with selectedReview := some {reviewA with head := headB}} =
    .error .boundReviewUnavailable := by rfl

example : checkOriginal {current with selectedReview := none} =
    .error .boundReviewUnavailable := by rfl

example : checkOriginal {current with selectedReview := some {reviewA with publicationPresent := false}} =
    .error .boundReviewUnavailable := by rfl

example : checkOriginal {current with standingAdverse := .fail} =
    .error .standingFail := by rfl

example : checkOriginal {current with standingAdverse := .hold} =
    .error .standingHold := by rfl

example : checkOriginal {current with standingAdverse := .unknown} =
    .error .unknownStanding := by rfl

example : checkOriginal {current with protectionsClear := false} =
    .error .protectionsPending := by rfl

example : checkOriginal {current with exactHeadCiGreen := false} =
    .error .exactHeadCiPending := by rfl

end MitosGate.OwnerReview.Fixtures
