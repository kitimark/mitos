import MitosGate.Ledger
import Lean.Util.CollectAxioms

namespace MitosGate.Ledger

structure Posted where
  repo : String
  owner : String
  ownerId : Nat
  pr : Nat
  userId : Nat
  comment : Speech.Comment
  pushes : List Carry.Push

def authorizedSource (p : Posted) (app : Option String) : Bool :=
  let owner := p.comment.login == p.owner && p.userId == p.ownerId && 0 < p.ownerId
  match app with
  | none => owner && p.comment.slug.isNone
  | some slug => p.comment.slug == some slug &&
    (if slug == Apps.claude then owner else (Apps.find? slug).any fun a =>
      a.speaksAs p.owner p.comment.login && (p.comment.login != p.owner || owner))

def authorized (p : Posted) (c : Claim) : Bool := authorizedSource p c.app

private def appRecord (version : Nat) (slug : String) (pr : Nat) (text : String) : Option (String × Claim) := do
  let scan := Speech.scan (Speech.unbom text.toList)
  let [(true, body)] := scan.protocol | none
  guard (!scan.top.any Speech.nested)
  let fields ← Speech.fields? (Speech.joinLines body)
  let val := Speech.get fields
  let str := fun k => match val k with
    | some (.str cs) => some (String.ofList cs)
    | _ => none
  let some (.num n) := val "task" | none
  guard (pr == n)
  let h ← Speech.sha? (val "head")
  let some (.num v) := val "v" | none
  guard (v == version)
  if v == 2 then
    guard ((reviewProvider slug).isSome && fields.length == 7 && (← str "kind") == "verdict")
    return (h, .review slug (← str "reviewer") (← str "evidence") (← str "result"))
  guard (v == 1 && slug == Apps.claude)
  let a ← str "actor"
  let m ← str "model"
  match ← str "kind" with
  | "author" =>
    guard (fields.length == 6)
    return (h, .author Apps.claude a (some m))
  | "verdict" =>
    guard (fields.length == 8)
    return (h, .verdict a m (← str "effort") (← str "result"))
  | _ => none

def claudeRecord (pr : Nat) (text : String) : Option (String × Claim) :=
  appRecord 1 Apps.claude pr text

def ownerLine? (p : Posted) : Option Speech.Line := do
  guard (authorized p (.word false) && p.comment.created == p.comment.updated)
  let body := p.comment.body.toList
  match Speech.ownerLines body with
  | .ok [.hold] =>
    guard ((Speech.lines (Speech.unbom body)).any fun l =>
      (Speech.lead l).any fun text => Speech.trim text == "/hold".toList)
    return .hold
  | .ok [.land arg] => guard (Speech.doubt body).isNone; return .land arg
  | _ => none

def candidate (p : Posted) : Option (String × Claim) := do
  let c := p.comment
  guard (0 < c.id && 0 < p.pr && 0 < p.userId && c.created == c.updated)
  match c.slug with
  | some slug =>
    if slug == Apps.claude then
      if let some record := claudeRecord p.pr c.body then return record
    if (reviewProvider slug).isSome then
      if let some record := appRecord 2 slug p.pr c.body then return record
    let a ← Apps.find? slug
    let r ← Provenance.Outside.claim? p.owner p.pr a c
    return (r.head, .author a.slug a.slug r.model)
  | none =>
    let known := p.pushes.flatMap fun push => [push.before, push.after]
    match ← ownerLine? p with
    | .hold => return (← Speech.headAt p.pushes c.created, .word false)
    | .land arg => return (← Speech.target ⟨p.owner, p.pr, known, false, Speech.apps⟩ p.pushes c.created arg, .word true)

def witness (p : Posted) : Option StatusWrite :=
  match candidate p with
  | none => none
  | some (head, claim) =>
    let fact : Fact := ⟨head, p.pr, p.comment.id, claim⟩
    let w := fact.write p.repo
    if authorized p claim = true ∧ w.description.length ≤ 140 ∧ decode p.repo w = some fact then
      some w
    else none

private theorem witness_spec (h : witness p = some w) :
    ∃ head claim, candidate p = some (head, claim) ∧ authorized p claim = true ∧
      w.description.length ≤ 140 ∧ decode p.repo w = some ⟨head, p.pr, p.comment.id, claim⟩ ∧
      w = (Fact.mk head p.pr p.comment.id claim).write p.repo := by
  cases hc : candidate p with
  | none => simp [witness, hc] at h
  | some pair =>
    obtain ⟨head, claim⟩ := pair
    simp only [witness, hc] at h
    split at h
    · next ok =>
      cases h
      exact ⟨head, claim, rfl, ok.1, ok.2.1, ok.2.2, rfl⟩
    · cases h

theorem WitnessOnlyKnownApps (h : witness p = some w) :
    ∃ head claim, candidate p = some (head, claim) ∧ w.context = claim.context ∧
      ((claim.app = none ∧ p.comment.slug = none ∧ p.comment.login = p.owner ∧
        p.userId = p.ownerId) ∨
       (claim.app = some Apps.claude ∧ p.comment.slug = some Apps.claude ∧
        p.comment.login = p.owner ∧ p.userId = p.ownerId) ∨
       (∃ a ∈ Apps.outside, claim.app = some a.slug ∧ p.comment.slug = some a.slug ∧
        a.speaksAs p.owner p.comment.login = true)) := by
  obtain ⟨head, claim, hc, ha, _, _, rfl⟩ := witness_spec h
  refine ⟨head, claim, hc, rfl, ?_⟩
  unfold authorized authorizedSource at ha
  cases hs : claim.app with
  | none =>
    simp_all
  | some slug =>
    by_cases hcl : slug = Apps.claude
    · simp_all
    · simp only [hs, beq_iff_eq, hcl, ite_false, Bool.and_eq_true,
        Option.any_eq_true] at ha
      obtain ⟨hspeak, a, hfind, hspeaks, _⟩ := ha
      obtain ⟨hmem, rfl⟩ := Apps.find?_spec hfind
      exact Or.inr (Or.inr ⟨a, hmem, rfl, hspeak, hspeaks⟩)

theorem WitnessFits (h : witness p = some w) : w.description.length ≤ 140 := by
  obtain ⟨_, _, _, _, hw, _⟩ := witness_spec h
  exact hw

theorem WitnessRoundTrip (h : witness p = some w) (hb : 0 < botId) (rowId : Nat) :
    ∃ head claim, candidate p = some (head, claim) ∧ claim.app = p.comment.slug ∧
      read p.repo botId ⟨w, rowId, Carry.updater, botId⟩ =
        .fact ⟨head, p.pr, p.comment.id, claim⟩ := by
  obtain ⟨head, claim, hc, ha, _, hd, _⟩ := witness_spec h
  refine ⟨head, claim, hc, ?_, by simp [read, hb, hd]⟩
  unfold authorized authorizedSource at ha
  cases hs : claim.app <;> simp_all

open Lean in
#eval show CoreM Unit from do
  for n in [``OnlyTheWitnessWrites, ``FactIsOnItsCommit, ``WitnessRoundTrip, ``WitnessOnlyKnownApps,
      ``WitnessFits, ``RowCapRefuses] do
    unless (← getConstInfo n).isTheorem do throwError "{n} is not a theorem"
    for a in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} depends on the axiom {a}"

end MitosGate.Ledger
