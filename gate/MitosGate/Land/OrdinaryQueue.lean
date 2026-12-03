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
  protectedFront : Option (Entry × Obs) := none

def OrdinaryPin.active (pin : OrdinaryPin) (o : Obs) (main : Option Sha) : Bool :=
  pin.matches o main && o.updatable && o.enforced && o.rest && o.carries pin.reviewedHead && o.stuck?.isNone

private def ownerTurn (pr place : Nat) (write : Write) : Fifo.CheckedAdmission Unit Unit :=
  .active pr {validCommentId := place} (if write == .idle then .waiting () else .ready)

private def ordinaryTurn (main : Sha) (pin : OrdinaryPin) (o : Obs) :
    Option (Fifo.CheckedAdmission Unit Unit × Write) := do
  unless pin.active o main do none
  let write := match o.base, o.gate with
    | .current, .success => Write.merge o.pr o.head main
    | .current, .cancelled => .rerun o.pr o.head
    | .clean replay, .success => .push o.pr o.head replay main
    | _, _ => .idle
  return (ownerTurn o.pr (pin.owner * 2) write, write)

private def protectedTurn (main : Sha) (x : Entry × Obs) : Fifo.CheckedAdmission Unit Unit :=
  ownerTurn x.2.pr (placeOf x.1 x.2) (write main [x])

def mixedOwnerLine (main : Sha) (owners : Queue) (ordinary : List (Fifo.CheckedAdmission Unit Unit)) :=
  Fifo.select (owners.map (protectedTurn main) ++ ordinary)

theorem mixedFront_le_protectedPlace {main : Sha} {owners : Queue} {ordinary} {x : Entry × Obs} {front}
    (hx : x ∈ owners) (hf : (mixedOwnerLine main owners ordinary).front = some front) :
    front.firstValidCommentId ≤ placeOf x.1 x.2 := by
  let turn : Fifo.Turn Unit := ⟨x.2.pr, placeOf x.1 x.2, if write main [x] == .idle then .waiting () else .ready⟩
  have hm : turn ∈ (mixedOwnerLine main owners ordinary).activeLine :=
    Fifo.mem_activeLine.mpr ⟨protectedTurn main x, List.mem_append_left _ (List.mem_map_of_mem hx), rfl⟩
  exact Fifo.front_is_earliest hf hm

private def legacyChoice (main : Option Sha) (q : Queue) : QueueChoice :=
  {next := (next q).map (·.2.pr), write := writeOn main q}

def chooseQueue (main : Option Sha) (os : List Obs) (pins : List OrdinaryPin) : QueueChoice := Id.run do
  let legacy := queueOf (os.filter fun o => !pins.any (·.pr == o.pr))
  let some base := main | return legacyChoice main legacy
  let ordinary := pins.filterMap fun pin => do
    let o ← os.find? (·.pr == pin.pr)
    let (turn, write) ← ordinaryTurn base pin o
    return (turn, pin, write)
  if ordinary.isEmpty then return legacyChoice main legacy
  let owners := legacy.filter fun x => x.1.lander.isOwner && landable x
  let line := mixedOwnerLine base owners (ordinary.map (·.1))
  let idle : QueueChoice := {next := none, write := .idle}
  let some front := line.front | return idle
  if let some (_, pin, write) := ordinary.find? (·.2.1.pr == front.pr) then
    return {next := some pin.pr, write, ordinary := some pin}
  let some x := owners.find? (·.2.pr == front.pr) | return idle
  return {next := some front.pr, write := write base [x], protectedFront := some x}

private theorem legacyChoice_names {main : Option Sha} {q : Queue} {p : Pr}
    (hw : (legacyChoice main q).write.pr? = some p) : (legacyChoice main q).next = some p := by
  cases main with
  | none => cases hw
  | some main =>
    obtain ⟨e, o, hn, _, hp⟩ := write_names hw
    simp [legacyChoice, hn, hp]

private theorem ordinaryTurn_names {base : Sha} {pin : OrdinaryPin} {o : Obs} {turn w p}
    (ht : ordinaryTurn base pin o = some (turn, w)) (hw : w.pr? = some p) : o.pr = p := by
  cases ha : pin.active o (some base) <;> simp [ordinaryTurn, ha] at ht
  split at ht <;> obtain ⟨_, rfl⟩ := ht <;> simp_all [Write.pr?]

theorem chooseQueue_writeNamesFront (main : Option Sha) (os : List Obs) (pins : List OrdinaryPin) {p : Pr} :
    (chooseQueue main os pins).write.pr? = some p → (chooseQueue main os pins).next = some p := by
  unfold chooseQueue
  simp only [Id.run, pure, Pure.pure]
  split <;> try exact legacyChoice_names
  split <;> try exact legacyChoice_names
  split
  · next front _ =>
    split
    · next turn pin w h =>
      have mem := List.mem_of_find?_eq_some h
      obtain ⟨k, _, he⟩ := List.mem_filterMap.mp mem
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨o, hf, tw, ht, eq⟩ := he
      cases tw
      cases eq
      have hpr : o.pr = pin.pr := by simpa using List.find?_some hf
      exact fun hw => congrArg some (hpr.symm.trans (ordinaryTurn_names ht hw))
    · split
      · next x hx =>
        have hpr : x.2.pr = front.pr := by simpa using List.find?_some hx
        intro hw
        obtain ⟨e, o, hn, _, hp⟩ := write_names hw
        have he := next_mem hn
        simp only [List.mem_singleton] at he
        cases he
        exact congrArg some (hpr.symm.trans hp)
      · intro h; cases h
  · intro h; cases h

def QueueChoice.isMixed (choice : QueueChoice) : Bool :=
  choice.ordinary.isSome || choice.protectedFront.isSome

def Step.inLine : Step → Bool
  | .awaitGate .. | .awaitPush .. | .merge .. | .present .. | .wait .. => true
  | .enter .. | .stop .. => false

def QueueChoice.protectedStep (choice : QueueChoice) (me : Teammate) (q : Queue) (o : Obs) : Step :=
  if !choice.isMixed then step me q o
  else
    let ownStep := step me (queueOf [o]) o
    match choice.next with
    | some front =>
      if front != o.pr && ownStep.inLine then .wait front else ownStep
    | none => .stop .noEntry

theorem protectedFollower_waitsForFront {choice : QueueChoice} {me : Teammate} {q : Queue} {o : Obs} {front : Pr}
    (hmixed : choice.isMixed = true) (hfront : choice.next = some front) (hfollower : front ≠ o.pr)
    (hline : (step me (queueOf [o]) o).inLine = true) :
    choice.protectedStep me q o = .wait front := by
  simp [QueueChoice.protectedStep, hmixed, hfront, hfollower, hline]

def queueStep (me : Teammate) (q : Queue) (o : Obs) (pin : Option OrdinaryPin)
    (main : Option Sha) (choice : QueueChoice) : Step :=
  match pin with
  | none => choice.protectedStep me q o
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
