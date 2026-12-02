import MitosGate.Land.Fifo
import MitosGate.Snapshot.Fields
import Lean.Data.Json

namespace MitosGate.Land

structure OrdinaryPin where
  pr : Nat
  head : Sha
  base : Sha
  owner : Nat
  review : Nat
  reviewedHead : Sha
  reviewedBase : Sha
  binding : String
  deriving BEq, Lean.ToJson, Lean.FromJson

def OrdinaryPin.matches (pin : OrdinaryPin) (o : Obs) (main : Option Sha) : Bool :=
  pin.pr == o.pr && some pin.base == main && pin.head == o.head &&
    pin.review > 0 && pin.owner > pin.review &&
    [pin.head, pin.base, pin.reviewedHead, pin.reviewedBase].all (fun s => Speech.isSha s.toList) &&
    pin.binding.length == 64 && pin.binding.toList.all Speech.hex &&
    o.words == [.ownerLand ⟨pin.owner * 2, pin.reviewedHead, false⟩] &&
    o.author.isNone && o.verdicts.isEmpty && o.delegates.isEmpty &&
    o.paths.any (fun paths => !paths.isEmpty && !paths.any (fun path => keptPath path || Snapshot.specPath path))

def protectedWordsAfter (cutover : Option Speech.Stamp) (comments : List Speech.Comment)
    (words : List Word) : List Word :=
  match cutover with
  | none => words
  | some epoch => words.filter fun word =>
    match word with
    | .ownerLand m | .agentLand _ m =>
      match comments.filter (fun c => c.id * 2 == m.said) with
      | [c] => epoch < c.created && c.created == c.updated
      | _ => false
    | .ownerHold _ | .ownerSpoke _ => true

structure QueueChoice where
  next : Option Pr
  write : Write
  ordinary : Option OrdinaryPin := none

def OrdinaryPin.active (pin : OrdinaryPin) (o : Obs) (main : Option Sha) : Bool :=
  pin.matches o main && o.updatable && o.enforced && o.rest && o.carries pin.reviewedHead && o.stuck?.isNone

private def ordinaryTurn (main : Sha) (pin : OrdinaryPin) (o : Obs) :
    Option (Fifo.CheckedAdmission Unit Unit × Write) := do
  unless pin.active o main do none
  let write := match o.base, o.gate with
    | .current, .success => Write.merge o.pr o.head main
    | .current, .cancelled => .rerun o.pr o.head
    | .clean replay, .success => .push o.pr o.head replay main
    | _, _ => .idle
  let status := if write == .idle then .waiting () else .ready
  return (.active o.pr {validCommentId := pin.owner * 2} status, write)

def chooseQueue (main : Option Sha) (os : List Obs) (pins : List OrdinaryPin) : QueueChoice := Id.run do
  let legacy := queueOf (os.filter fun o => !pins.any (·.pr == o.pr))
  let prior := next legacy
  let previous : QueueChoice := ⟨prior.map (·.2.pr), writeOn main legacy, none⟩
  let some base := main | return previous
  let ordinary := pins.filterMap fun pin => do
    let o ← os.find? (·.pr == pin.pr)
    let (turn, write) ← ordinaryTurn base pin o
    return (turn, pin, write)
  if ordinary.isEmpty then return previous
  let turns := ordinary.map (·.1)
  let turns := match prior with
    | some (entry, o) =>
      if entry.lander.isOwner then
        .active o.pr {validCommentId := placeOf entry o} (.ready : Fifo.TurnStatus Unit) :: turns
      else turns
    | none => turns
  let some front := (Fifo.select turns).front | return previous
  let some (_, pin, write) := ordinary.find? (·.2.1.pr == front.pr) | return previous
  return ⟨some pin.pr, write, some pin⟩

def queueStep (me : Teammate) (q : Queue) (o : Obs) (pin : Option OrdinaryPin)
    (main : Option Sha) (choice : QueueChoice) : Step :=
  match pin with
  | none =>
    let previous := step me q o
    if let some front := choice.ordinary then
      match previous with
      | .awaitGate .. | .awaitPush .. | .merge .. | .present .. | .wait .. => .wait front.pr
      | _ => previous
    else previous
  | some binding => Id.run do
    if !o.enforced then return .stop .unenforced
    if let some reason := o.stuck? then return .stop (.stuck reason)
    let some base := main | return .stop .notEligible
    unless binding.active o base do return .stop .notEligible
    let some front := choice.next | return .stop .noEntry
    if front != o.pr then return .wait front
    match o.gate, o.base with
    | .success, .clean _ => return .awaitPush o.head
    | .success, .current => return .present o.head
    | _, _ => return .awaitGate o.head

end MitosGate.Land
