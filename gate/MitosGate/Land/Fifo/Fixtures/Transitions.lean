import MitosGate.Land
import MitosGate.Land.Fifo
import MitosGate.OwnerReview

namespace MitosGate.Land.Fifo.Fixtures.Transitions

set_option warningAsError true

private inductive Wait where
  | replayOnto (main : String)
  | exactHeadCi (head : String)

private abbrev Admission := CheckedAdmission Wait OwnerReview.Blocker

private def firstPull : OwnerReview.Pull := ⟨"fixture/sample", 41⟩
private def first : Admission := .active firstPull.number ⟨10, []⟩ .ready
private def second (status : TurnStatus Wait) : Admission := .active 7 ⟨20, []⟩ status
private def third : Admission := .active 3 ⟨30, []⟩ .ready

attribute [local simp] firstPull first second third select CheckedAdmission.turn? CheckedAdmission.blocker?
  CheckedAuthorizationRun.firstValid CheckedAuthorizationRun.commentIds List.filterMap_cons
  Selection.front Selection.writerCandidate

example :
    let queue := select ([] : List Admission)
    queue.activeLine = [] ∧ queue.humanBlocked = [] ∧
      queue.front = none ∧ queue.writerCandidate = none := by simp

private def afterHold (binding : OwnerReview.Binding firstPull) (current : OwnerReview.Current firstPull) :=
  let held := OwnerReview.check binding {current with activeOwnerComment := none}
  let entry := match held with
    | .ok () => first
    | .error reason => .humanBlocked firstPull.number reason
  select [third, entry, second .ready]

example (binding : OwnerReview.Binding firstPull) (current : OwnerReview.Current firstPull)
    (admitted : OwnerReview.check binding current = .ok ()) :
    let queue := afterHold binding current
    queue.humanBlocked = [(41, .inactiveOwnerCommand)] ∧
      queue.activeLine.map Turn.pr = [7, 3] ∧ queue.writerCandidate.map Turn.pr = some 7 := by
  have sameHead := ((OwnerReview.check_ok_iff binding current).mp admitted).1
  have cancelled : OwnerReview.check binding {current with activeOwnerComment := none} =
      .error .inactiveOwnerCommand := by simp [OwnerReview.check, sameHead]
  simp only [afterHold, cancelled]
  simp [Option.map, Option.filter]

private def remaining (status : TurnStatus Wait) := select [third, second status]

private def view (queue : Selection Wait OwnerReview.Blocker) :=
  (queue.activeLine.map (fun turn => (turn.pr, turn.firstValidCommentId)),
   queue.writerCandidate.map Turn.pr)

example :
    [select [third, first, second .ready],
     remaining (.waiting (.replayOnto "base-b")),
     remaining (.waiting (.exactHeadCi "replay-b")),
     remaining .ready].map view =
    [([(41, 10), (7, 20), (3, 30)], some 41),
     ([(7, 20), (3, 30)], none),
     ([(7, 20), (3, 30)], none),
     ([(7, 20), (3, 30)], some 7)] := by cbv

example (head : String) :
    (remaining (.waiting (.exactHeadCi head))).front = some ⟨7, 20, .waiting (.exactHeadCi head)⟩ := by
  simp [remaining]

example : (remaining .ready).writerCandidate = some ⟨7, 20, .ready⟩ :=
  writerCandidate_eq_some.mpr ⟨by simp [remaining], rfl⟩

example (before : Obs) (binding : OwnerReview.Binding ⟨repo, before.pr⟩)
    (replayed : OwnerReview.Current ⟨repo, before.pr⟩)
    (covered : before.carries binding.head.val = true)
    (unchanged : before.keeps replayed.head.val = true) (moved : replayed.head ≠ binding.head) :
    let after := pushed replayed.head.val before
    after.carries binding.head.val = true ∧ after.gate = .pending ∧
      OwnerReview.check binding replayed = .error .staleHead :=
  ⟨pushKeepsCover before _ _ covered unchanged, rfl, by simp [OwnerReview.check, moved]⟩

end MitosGate.Land.Fifo.Fixtures.Transitions
