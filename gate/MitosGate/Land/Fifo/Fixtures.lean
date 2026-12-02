import MitosGate.Land.Fifo
import MitosGate.Land.Fifo.Fixtures.Transitions

namespace MitosGate.Land.Fifo.Fixtures

set_option warningAsError true

private inductive Wait
  | ci

private inductive Blocker
  | held | conflict

private def older (status : TurnStatus Wait) : CheckedAdmission Wait Blocker :=
  .active 41 ⟨30, [10, 50]⟩ status

private def newer : CheckedAdmission Wait Blocker := .active 3 ⟨20, []⟩ .ready

attribute [local simp] older newer select CheckedAdmission.turn? CheckedAdmission.blocker?
  CheckedAuthorizationRun.firstValid CheckedAuthorizationRun.commentIds List.filterMap_cons
  List.min_cons_cons Selection.front Selection.writerCandidate

example : (select [newer, older .ready]).activeLine =
    [⟨41, 10, .ready⟩, ⟨3, 20, .ready⟩] := by simp

example : (select [older .ready, newer]).writerCandidate =
    (select [newer, older .ready]).front := by simp

example : (select [newer, older (.waiting .ci)]).activeLine =
    [⟨41, 10, .waiting .ci⟩, ⟨3, 20, .ready⟩] := by simp

example : (select [newer, older (.waiting .ci)]).writerCandidate = none := by simp

example : (select [.humanBlocked 41 .held, newer, .humanBlocked 81 .conflict]).humanBlocked =
    [(41, .held), (81, .conflict)] := by simp

example : (select [.humanBlocked 41 .held, newer]).writerCandidate =
    some ⟨3, 20, .ready⟩ := by simp

example : (select ([.humanBlocked 41 .held] : List (CheckedAdmission Wait Blocker))).front =
    none := by simp

example : (select [newer, .active 41 ⟨60, [65]⟩ .ready]).activeLine =
    [⟨3, 20, .ready⟩, ⟨41, 60, .ready⟩] := by simp

end MitosGate.Land.Fifo.Fixtures
