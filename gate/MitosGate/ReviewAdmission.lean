import MitosGate.OwnerReview
import MitosGate.ReviewCli

namespace MitosGate.ReviewAdmission

open OwnerReview

abbrev Independence := CommentId → PassEvidence

structure AtCreation (pull : Pull) where
  ownerComment : CommentId
  barePolicy : BarePolicy
  headAtCreation : Option ReviewedHead
  history : Option ReviewCli.Folded
  independence : Independence

structure Current (pull : Pull) where
  head : ReviewedHead
  activeOwnerComment : Option CommentId
  history : Option ReviewCli.Folded
  independence : Independence
  standingAdverse : StandingAdverse
  protectionsClear : Bool
  exactHeadCiGreen : Bool

private def review (independence : Independence) (row : ReviewCli.FoldedReview) :
    Option (Review pull) := do
  let id ← if positive : 0 < row.id then some ⟨row.id, positive⟩ else none
  let sha := row.receipt.head
  let head ← if valid : Speech.isSha sha.toList = true then some ⟨sha, valid⟩ else none
  let result ← match row.receipt.result with
    | "pass" => some Result.pass
    | "fail" => some Result.fail
    | "hold" => some Result.hold
    | _ => none
  return ⟨id, head, row.receipt.created, result, row.publication.isSome, independence id⟩

private def history (pull : Pull) (atHead : ReviewedHead) (folded : Option ReviewCli.Folded)
    (independence : Independence) : Option (List (Review pull)) := do
  let f ← folded
  unless f.repo == pull.repo && f.pr == pull.number && f.heads.contains atHead.val &&
      f.unreceipted.isEmpty do none
  f.reviews.toList.mapM (review independence)

def bind (owner : Option (AuthenticatedOwnerCommand pull)) (capture : AtCreation pull) :
    Except Blocker (Binding pull) :=
  let target := match owner.map (·.command) with
    | some (.explicit head _) => some head
    | _ => capture.headAtCreation
  let rows := target.bind fun head => history pull head capture.history capture.independence
  OwnerReview.bind owner ⟨capture.ownerComment, capture.barePolicy, capture.headAtCreation, rows⟩

def check (binding : Binding pull) (current : Current pull) : Except Blocker Unit :=
  let rows := history pull current.head current.history current.independence
  let selected := rows.bind fun rs => rs.find? fun r => r.reviewId.val == binding.reviewId.val
  let standing := match current.standingAdverse with
    | .clear => if rows.isSome then .clear else .unknown
    | other => other
  OwnerReview.check binding ⟨current.head, current.activeOwnerComment, selected, standing,
    current.protectionsClear, current.exactHeadCiGreen⟩

end MitosGate.ReviewAdmission
