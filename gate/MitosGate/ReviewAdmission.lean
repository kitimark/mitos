import MitosGate.OwnerReview
import MitosGate.ReviewCli

namespace MitosGate.ReviewAdmission

open OwnerReview

structure ReviewAttestation (pull : Pull) where
  reviewId : CommentId
  head : ReviewedHead
  publication : ReviewedPublication

structure DiffParticipants (pull : Pull) where
  base : ReviewedHead
  head : ReviewedHead
  contributors : List PrincipalId
  reviews : List (ReviewAttestation pull)

def passEvidence (participants : Option (DiffParticipants pull))
    (row : ReviewCli.FoldedReview) : PassEvidence := Id.run do
  let some diff := participants | return .unknown
  if diff.head.val != row.receipt.head || diff.contributors.isEmpty then return .unknown
  let [attestation] := diff.reviews.filter (·.reviewId.val == row.id) | return .unknown
  let reviewed := attestation.publication
  if attestation.head != diff.head || reviewed.base != diff.base ||
      reviewed.bodyHash != row.receipt.body_sha256 then return .unknown
  return if diff.contributors.contains reviewed.reviewer then .ineligible else .eligible reviewed

theorem passEvidence_eligible_iff (participants : Option (DiffParticipants pull))
    (row : ReviewCli.FoldedReview) (publication : ReviewedPublication) :
    passEvidence participants row = .eligible publication ↔
      ∃ diff, participants = some diff ∧ diff.head.val = row.receipt.head ∧ diff.contributors ≠ [] ∧
        ∃ a, diff.reviews.filter (·.reviewId.val == row.id) = [a] ∧ a.head = diff.head ∧
          a.publication = publication ∧ publication.base = diff.base ∧
          publication.bodyHash = row.receipt.body_sha256 ∧ publication.reviewer ∉ diff.contributors := by
  cases participants with
  | none => simp [passEvidence]
  | some diff =>
    simp only [Option.some.injEq, exists_eq_left']
    by_cases h : diff.head.val = row.receipt.head
    · by_cases c : diff.contributors = []
      · simp [passEvidence, c]
      · cases found : diff.reviews.filter (·.reviewId.val == row.id) with
        | nil => simp [passEvidence, h, c, found]
        | cons a rest =>
          cases rest with
          | cons b tail => simp [passEvidence, h, c, found]
          | nil =>
            by_cases ah : a.head = diff.head <;> by_cases ab : a.publication.base = diff.base <;>
              by_cases hash : a.publication.bodyHash = row.receipt.body_sha256 <;>
              simp [passEvidence, h, c, found, ah, ab, hash] <;> grind
    · simp [passEvidence, h]

structure PrefixRow where
  reviewId : Nat
  receipt : ReviewCli.Receipt
  publicationPresent : Bool
  deriving BEq

structure OwnerPrefix (pull : Pull) where
  action : AuthenticatedOwnerCommand pull
  creationHead : Option ReviewedHead
  base : ReviewedHead
  receipts : Array PrefixRow
  legacy : Option (Array Ledger.Fact)
  participants : Option (DiffParticipants pull)

structure AtCreation (pull : Pull) where
  ownerComment : CommentId
  barePolicy : BarePolicy
  headAtCreation : Option ReviewedHead
  history : Option ReviewCli.Folded
  original : Option (OwnerPrefix pull)

structure Current (pull : Pull) where
  base : ReviewedHead
  head : ReviewedHead
  activeOwner : Option (AuthenticatedOwnerCommand pull)
  history : Option ReviewCli.Folded
  participants : Option (DiffParticipants pull)
  migrationCoverage : Option StandingAdverse
  protectionsClear : Bool
  exactHeadCiGreen : Bool

private def review (participants : Option (DiffParticipants pull)) (row : ReviewCli.FoldedReview) :
    Option (Review pull) := do
  let id ← if positive : 0 < row.id then some ⟨row.id, positive⟩ else none
  let sha := row.receipt.head
  let head ← if valid : Speech.isSha sha.toList = true then some ⟨sha, valid⟩ else none
  let result ← match row.receipt.result with
    | "pass" => some Result.pass
    | "fail" => some Result.fail
    | "hold" => some Result.hold
    | _ => none
  return ⟨id, head, row.receipt.created, result, row.publication.isSome, passEvidence participants row⟩

private def history (pull : Pull) (base atHead : ReviewedHead) (folded : Option ReviewCli.Folded)
    (participants : Option (DiffParticipants pull)) : Option (List (Review pull)) := do
  let f ← folded
  unless f.repo == pull.repo && f.pr == pull.number && f.heads.contains atHead.val &&
      f.unreceipted.isEmpty do none
  f.reviews.toList.mapM (review (participants.filter (·.base == base)))

private def legacyResult (claim : Ledger.Claim) : Option String :=
  match claim with
  | .verdict _ _ _ result => some result
  | .word false => some "hold"
  | _ => none

def retained (f : ReviewCli.Folded) (before : Option Nat := none) : Option Blocker := Id.run do
  let prior := fun id => before.all (fun limit => id < limit)
  let contains := fun result =>
    f.reviews.any (fun row => prior row.id && row.receipt.result == result) ||
    f.legacy.any (fun row => prior row.said && legacyResult row.claim == some result)
  if contains "fail" then return some .standingFail
  if contains "hold" then return some .standingHold
  if f.legacyUnread then return some .unknownStanding
  return none

structure Frozen (pull : Pull) extends Binding pull where
  private mk ::
  receipt : ReviewCli.Receipt
  owner : AuthenticatedOwnerCommand pull
  deriving DecidableEq

def bind (owner : Option (AuthenticatedOwnerCommand pull)) (capture : AtCreation pull) :
    Except Blocker (Frozen pull) :=
  let target := match owner.map (·.command) with
    | some (.explicit head _) => some head
    | _ => capture.headAtCreation
  let rows := do
    let command ← owner
    let original ← capture.original
    let f ← capture.history
    unless original.action == command && original.creationHead == capture.headAtCreation do none
    unless original.legacy == some f.legacy && f.legacy.all (fun r => r.said < command.commentId.val) do none
    unless f.reviews.all (fun r => r.id < command.commentId.val && r.receipt.created ≤ command.created) &&
        f.reviews.map (fun r => (⟨r.id, r.receipt, r.publication.isSome⟩ : PrefixRow)) == original.receipts do none
    history pull original.base (← target) capture.history original.participants
  do
    let binding ← OwnerReview.bind owner ⟨capture.ownerComment, capture.barePolicy, capture.headAtCreation, rows⟩
    if let some why := capture.history.bind (retained · (some capture.ownerComment.val)) then
      throw why
    let some original := capture.original | throw .incompleteHistory
    let some selected := original.receipts.find? (·.reviewId == binding.reviewId.val) | throw .boundReviewUnavailable
    return ⟨binding, selected.receipt, original.action⟩

def recheck (binding : Frozen pull) (reviewBase currentHead : ReviewedHead)
    (activeOwner : Option (AuthenticatedOwnerCommand pull)) (folded : Option ReviewCli.Folded)
    (participants : Option (DiffParticipants pull)) (coverage : Option StandingAdverse) : Except Blocker Unit :=
  let rows := history pull reviewBase binding.head folded participants
  let selected := do
    let f ← folded
    let row ← f.reviews.find? (·.id == binding.reviewId.val)
    unless row.receipt == binding.receipt do none
    (← rows).find? (·.reviewId == binding.reviewId)
  let floor := folded.bind fun f =>
    if f.repo == pull.repo && f.pr == pull.number && f.heads[0]? == some currentHead.val then
      retained f
    else some .unknownStanding
  let standing := match floor, coverage with
    | some .standingFail, _ | _, some .fail => .fail
    | some .standingHold, _ | _, some .hold => .hold
    | none, some .clear => if rows.isSome then .clear else .unknown
    | _, _ => .unknown
  let active := (activeOwner.filter (· == binding.owner)).map (·.commentId)
  OwnerReview.checkReview binding.toBinding active selected standing

def check (binding : Frozen pull) (current : Current pull) : Except Blocker Unit := do
  if current.head != binding.head then throw .staleHead
  recheck binding current.base current.head current.activeOwner current.history current.participants current.migrationCoverage
  checkGates current.protectionsClear current.exactHeadCiGreen

end MitosGate.ReviewAdmission
