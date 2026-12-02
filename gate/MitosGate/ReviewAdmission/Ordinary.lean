import MitosGate.ReviewAdmission
import MitosGate.Land.OrdinaryQueue

namespace MitosGate.ReviewAdmission

open OwnerReview
open Lean (Json toJson)

structure Archive where
  artifact_id : Nat
  digest : String
  deriving BEq, Lean.ToJson, Lean.FromJson

structure Opening extends Archive where
  repository_id : Nat
  pull_id : Nat
  created_at : String
  head : String
  deriving BEq, Lean.ToJson, Lean.FromJson

structure PublicationArchive extends Archive where
  review_id : Nat
  status_id : Nat
  deriving BEq, Lean.ToJson, Lean.FromJson

structure OriginalOwner (pull : Pull) where
  archive : Archive
  action : AuthenticatedOwnerCommand pull
  head : ReviewedHead

structure Predecessor where
  pull : Pull
  head : ReviewedHead
  evidence : Option ReviewCli.Folded

structure Originals (pull : Pull) where
  cutover : Speech.Stamp
  enrolled : Speech.Stamp
  opening : Opening
  closeOrReopenEvents : List Nat
  predecessors : List Predecessor
  owner : OriginalOwner pull
  publications : List PublicationArchive
  atOwner : ReviewCli.Folded
  atCreation : DiffParticipants pull
  current : DiffParticipants pull
  botId : Nat

structure Authority where
  cutover : Option Speech.Stamp
  originals : (pull : Pull) → IO (Option (Originals pull))

def unavailable : Authority := ⟨none, fun _ => pure none⟩

structure Pin (pull : Pull) where
  private mk ::
  frozen : Frozen pull
  handoff : Land.OrdinaryPin

def Pin.json (pin : Pin pull) : Json := toJson pin.handoff

def Archive.valid (a : Archive) : Bool :=
  0 < a.artifact_id && a.digest.startsWith "sha256:" &&
    a.digest.length == 71 && (a.digest.drop 7).toString.toList.all Speech.hex

def publicationOk (p : PublicationArchive) : Bool :=
  p.toArchive.valid && p.review_id > 0 && p.status_id > 0

def lineageStanding (prior : List Predecessor) : StandingAdverse := Id.run do
  let floors := prior.map fun row => do
    let f ← row.evidence
    unless f.repo == row.pull.repo && f.pr == row.pull.number && f.heads[0]? == some row.head.val do none
    retained f
  if floors.contains (some .standingFail) then return .fail
  if floors.contains (some .standingHold) then return .hold
  return if prior.isEmpty then .clear else .unknown

def bindOriginals (cutover : Option Speech.Stamp) (e : Originals pull) (opening : Opening) (owner : OriginalOwner pull)
    (observed : List PublicationArchive) (botId : Nat) (now : ReviewCli.Folded) :
    Except Blocker (Frozen pull × PublicationArchive) := do
  match lineageStanding e.predecessors with
  | .fail => throw .standingFail
  | .hold => throw .standingHold
  | .unknown => throw .unknownStanding
  | .clear => pure ()
  let some birth := Speech.stamp? opening.created_at.toList | throw .incompleteHistory
  unless cutover == some e.cutover && e.closeOrReopenEvents.isEmpty && opening == e.opening && opening.toArchive.valid && opening.pull_id > 0 &&
      opening.repository_id > 0 && now.heads.contains opening.head && e.atOwner.heads.contains opening.head &&
      Speech.isSha opening.head.toList && e.cutover < birth &&
      birth ≤ e.enrolled && e.enrolled < owner.action.created && botId == e.botId do throw .incompleteHistory
  unless e.owner.archive == owner.archive && owner.archive.valid &&
      e.owner.action == owner.action && e.owner.head == owner.head do throw .inactiveOwnerCommand
  unless e.atCreation.head == e.current.head && e.atCreation.base == e.current.base &&
      (e.atCreation.contributors.map (·.val)).mergeSort == (e.current.contributors.map (·.val)).mergeSort do
    throw .boundReviewUnavailable
  let f := e.atOwner
  unless f.repo == pull.repo && f.pr == pull.number && f.heads[0]? == some owner.head.val &&
      f.unreceipted.isEmpty && f.reviews.all (fun row => row.id < owner.action.commentId.val &&
        e.enrolled < row.receipt.created && row.receipt.created ≤ owner.action.created) &&
      f.legacy.all (·.said < owner.action.commentId.val) do throw .incompleteHistory
  if let some why := retained f then throw why
  let original : OwnerPrefix pull := ⟨owner.action, some owner.head, e.atCreation.base,
    f.reviews.map (fun r => ⟨r.id, r.receipt, r.publication.isSome⟩), some f.legacy, some e.atCreation⟩
  let prefixNow := now.beforeOwner owner.action.commentId.val
  unless f.heads.all now.heads.contains do throw .incompleteHistory
  unless now.reviews.all (fun row => row.id < owner.action.commentId.val ||
      (row.id > owner.action.commentId.val && row.receipt.created ≥ owner.action.created)) do throw .incompleteHistory
  let binding ← bind (some owner.action) ⟨owner.action.commentId, .allowed, some owner.head,
    some prefixNow, some original⟩
  unless binding.head == owner.head && e.atCreation.head == binding.head do throw .staleHead
  let [published] := e.publications.filter (·.review_id == binding.reviewId.val)
    | throw .boundReviewUnavailable
  unless publicationOk published &&
      observed.filter (·.review_id == binding.reviewId.val) == [published] do throw .boundReviewUnavailable
  return (binding, published)

def makePin (e : Originals pull) (binding : Frozen pull) (published : PublicationArchive)
    (base head : ReviewedHead) : IO (Pin pull) := do
  let r := binding.receipt
  let command := match binding.owner.command with
    | .bare => Json.str "/land"
    | .explicit h id => .str s!"/land {h.val} {id.val}"
  let digest ← sha256 (Json.mkObj [
    ("v", toJson (1 : Nat)), ("repo", toJson pull.repo), ("pr", toJson pull.number), ("opening", toJson e.opening),
    ("cutover", toJson e.cutover), ("enrolled", toJson e.enrolled), ("botId", toJson e.botId),
    ("ownerArchive", toJson e.owner.archive), ("owner", toJson binding.ownerComment.val),
    ("command", command), ("ownerCreated", toJson binding.owner.created), ("ownerHead", toJson e.owner.head.val),
    ("publication", toJson published), ("prefix", e.atOwner.json),
    ("legacy", toJson (e.atOwner.legacy.map (·.write pull.repo))),
    ("reviewer", toJson (e.atCreation.reviews.map fun a =>
      (a.reviewId.val, a.head.val, a.publication.reviewer.val, a.publication.base.val, a.publication.bodyHash))),
    ("contributors", toJson (e.atCreation.contributors.map (·.val))),
    ("reviewedBase", toJson e.atCreation.base.val), ("reviewedHead", toJson binding.head.val),
    ("receipt", toJson (r.reviewer, r.result, r.publisher_id, r.created, r.body_sha256))]).compress
  return ⟨binding, ⟨pull.number, head.val, base.val, binding.ownerComment.val,
    binding.reviewId.val, binding.head.val, e.atCreation.base.val, digest⟩⟩

end MitosGate.ReviewAdmission
