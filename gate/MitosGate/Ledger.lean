import Lean.Data.Json
import MitosGate.Provenance.Outside

namespace MitosGate.Ledger

open Lean (Json)

inductive Claim where
  | author (app actor : String) (model : Option String)
  | verdict (actor model effort result : String)
  | review (publisher reviewer evidence result : String)
  | word (land : Bool)
  deriving DecidableEq, Repr

def Claim.app : Claim → Option String
  | .author slug .. => some slug
  | .verdict .. => some Apps.claude
  | .review slug .. => some slug
  | .word _ => none

def Claim.context : Claim → String
  | .author slug .. => "mitos/author/" ++ slug
  | .verdict actor .. => "mitos/verdict/claude/" ++ actor
  | .review slug reviewer .. => "mitos/review/" ++ slug ++ "/" ++ reviewer
  | .word true => "mitos/word/land"
  | .word false => "mitos/word/hold"

def Claim.state : Claim → String
  | .review _ _ _ "fail" | .verdict _ _ _ "fail" => "failure"
  | .review _ _ _ "hold" | .verdict _ _ _ "hold" | .word false => "error"
  | _ => "success"

def describe (claim : Claim) : String :=
  (Json.mkObj (match claim with
    | .author _ actor m => [("a", .str actor)] ++ m.toList.map fun s => ("m", .str s)
    | .verdict a m e r => [("a", .str a), ("m", .str m), ("e", .str e), ("r", .str r)]
    | .review _ _ d r => [("d", .str d), ("r", .str r)]
    | .word _ => [])).compress

def actorOk (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 64 && s.toList.all fun c =>
    c.isLower || c.isDigit || c == '-' || c == '_' || c == '.'

def reviewProvider (slug : String) : Option String :=
  if slug == Apps.claude then some Apps.claude
  else if slug == Apps.codex.slug then some Apps.codex.provider else none

def Claim.valid : Claim → Bool
  | .review slug reviewer evidence result =>
    (reviewProvider slug).isSome && reviewer.length == 32 && reviewer.toList.all Speech.hex &&
      evidence.length == 64 && evidence.toList.all Speech.hex && ["pass", "fail", "hold"].contains result
  | .word _ => true
  | .author slug actor m =>
    actorOk actor && (if slug == Apps.claude then m.any (Provenance.actualOk Apps.claude)
    else (Apps.find? slug).any fun a => actor == a.slug && match m with
      | none => a.modelInClaim == .optional
      | some model => Provenance.actualOk a.provider model && ModelIdentity.outsideModel a.provider model)
  | .verdict a m e r =>
    actorOk a && Provenance.actualOk Apps.claude m &&
      ["low", "medium", "high", "xhigh", "max"].contains e &&
      ["pass", "fail", "hold", "wordingOnly"].contains r

def parse (context description state : String) : Option Claim := do
  guard (description.length ≤ 140)
  let j ← (Json.parse description).toOption
  let field := fun k => (j.getObjValAs? String k).toOption
  let claim ← match context.splitOn "/" with
    | ["mitos", "author", app] => pure (.author app (← field "a") (field "m"))
    | ["mitos", "verdict", "claude", _] => pure (.verdict (← field "a") (← field "m") (← field "e") (← field "r"))
    | ["mitos", "review", slug, reviewer] => pure (.review slug reviewer (← field "d") (← field "r"))
    | ["mitos", "word", w] => pure (.word (w == "land"))
    | _ => none
  guard (claim.valid && claim.context == context && describe claim == description && claim.state == state)
  return claim

structure StatusWrite where
  sha : String
  context : String
  description : String
  state : String
  target_url : String
  deriving DecidableEq, Repr, Lean.ToJson, Lean.FromJson

structure Row extends StatusWrite where
  id : Nat
  creator : String
  creatorId : Nat

structure Fact where
  head : String
  pr : Nat
  said : Nat
  claim : Claim
  deriving DecidableEq, Repr

def target (repo : String) (pr said : Nat) : String :=
  s!"https://github.com/{repo}/pull/{pr}#issuecomment-{said}"

def Fact.write (repo : String) (f : Fact) : StatusWrite :=
  ⟨f.head, f.claim.context, describe f.claim, f.claim.state, target repo f.pr f.said⟩

private def coordinates (repo : String) (w : StatusWrite) : Option (Nat × Nat × Claim) := do
  let [url, id] := w.target_url.splitOn "#issuecomment-" | none
  let [_, number] := url.splitOn "/pull/" | none
  let pr ← number.toNat?
  let said ← id.toNat?
  guard (0 < pr && 0 < said && Speech.isSha w.sha.toList && target repo pr said == w.target_url)
  return (pr, said, ← parse w.context w.description w.state)

def decode (repo : String) (w : StatusWrite) : Option Fact :=
  (coordinates repo w).map fun (pr, said, c) => ⟨w.sha, pr, said, c⟩

inductive Reading where
  | foreign | malformed | fact (f : Fact)
  deriving DecidableEq, Repr

def read (repo : String) (botId : Nat) (row : Row) : Reading :=
  if row.creator = Carry.updater ∧ row.creatorId = botId ∧ 0 < botId then
    match decode repo row.toStatusWrite with
    | some f => .fact f
    | none => .malformed
  else .foreign

theorem OnlyTheWitnessWrites (h : read repo botId row = .fact f) :
    row.creator = Carry.updater ∧ row.creatorId = botId ∧ 0 < botId := by
  unfold read at h
  split at h <;> simp_all

theorem FactIsOnItsCommit (h : read repo botId row = .fact f) : f.head = row.sha := by
  unfold read at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  next g hd =>
    cases h
    obtain ⟨⟨pr, said, claim⟩, _, rfl⟩ := Option.map_eq_some_iff.mp hd
    rfl

def writeAtCount (count : Nat) (w : StatusWrite) : Option StatusWrite :=
  if count < 900 then some w else none

theorem RowCapRefuses (h : 900 ≤ count) : writeAtCount count w = none := by
  simp [writeAtCount, Nat.not_lt.mpr h]

theorem writeAtCount_iff : writeAtCount count w = some permitted ↔ count < 900 ∧ w = permitted := by
  by_cases h : count < 900 <;> simp [writeAtCount, h]

def chain (head : String) : List Carry.Push → List String
  | [] => [head]
  | p :: ps => head :: (if p.after == head && p.updaterForcePush && Speech.isSha p.before.toList
      then chain p.before ps else [])

end MitosGate.Ledger
