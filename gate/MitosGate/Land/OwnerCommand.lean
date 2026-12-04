import MitosGate.Land.Fifo
import MitosGate.SnapshotCli
import MitosGate.Speech.Stamp

namespace MitosGate.Land.OwnerCommand

open Lean (Json)
open SnapshotCli (field nat str arr)
open Speech (Stamp)

def previewFence : String := "2026-12-04T14:00:00Z"

structure Account where
  login : String
  id : Nat

structure Repository where
  id : Nat
  owner : Account

private def positiveId (j : Json) := (nat "id" j).filter (fun i => 0 < i && i < 2^64)

def repositoryIdentity (repo login : String) (j : Json) : Option Repository := do
  guard (str "full_name" j == some repo)
  let id ← positiveId j
  let owner ← field "owner" j
  guard (str "type" owner == some "User" && (str "login" owner).map String.toLower == some login.toLower)
  return ⟨id, ⟨login, ← positiveId owner⟩⟩

private def isOwner (owner : Account) (account : Json) : Except String Bool := do
  let some id := positiveId account | throw "owner identity unavailable"
  let some login := str "login" account | throw "owner identity unavailable"
  let byLogin := login.toLower == owner.login.toLower
  let byId := id == owner.id
  unless byLogin == byId do throw "owner identity mismatch"
  if byId && str "type" account != some "User" then throw "owner identity is not a native user"
  return byId

private def time (key : String) (j : Json) : Option Stamp :=
  (SnapshotCli.stamp key j).filter Speech.validStamp

private def personal (j : Json) : Bool := field "performed_via_github_app" j == some .null

structure Word where
  id : Nat
  said : Stamp
  hold : Bool

inductive Request where
  | absent
  | held (id : Nat)
  | lands (words : List Word)

private inductive Evidence where
  | word (value : Word)
  | uncertain (updated : Stamp) (reason : String)

private def readWord (owner : Account) (url : String) (j : Json) : Except String (Option Evidence) := do
  let some body := str "body" j | throw "unread comment body"
  unless body == "/land" || body == "/hold" do return none
  let some said := time "created_at" j | throw "unknown command time"
  let some fence := Speech.stamp? previewFence.toList | throw "invalid preview fence"
  if said ≤ fence then return none
  let app := field "performed_via_github_app" j
  if app.any (fun a => (positiveId a).isSome && (str "slug" a).any (!·.isEmpty)) then return none
  let account := match field "user" j with
    | some u => isOwner owner u
    | none => .error "owner identity unavailable"
  if account.toOption == some false then return none
  let some id := positiveId j | throw "invalid command ID"
  unless str "html_url" j == some s!"{url}#issuecomment-{id}" do throw "command permalink mismatch"
  let some updated := time "updated_at" j | throw "unknown owner command update time"
  if updated < said then throw "unknown owner command update time"
  match account with
  | .error why => return some (.uncertain updated why)
  | .ok _ =>
    if !personal j then return some (.uncertain updated "owner app attribution unavailable")
    if said != updated then return some (.uncertain updated "edited owner command")
    return some (.word ⟨id, said, body == "/hold"⟩)

def request (owner : Account) (url : String) (comments : List Json) : Except String Request := do
  let some ids := comments.mapM positiveId | throw "unknown comment ID"
  unless ids.Nodup do throw "duplicate comment ID"
  let observations := (← comments.mapM (readWord owner url)).reduceOption
  let mut words := (observations.filterMap fun | .word w => some w | _ => none).mergeSort
    (fun a b => a.id ≤ b.id)
  unless (words.zip words.tail).all (fun (a, b) => a.said ≤ b.said) do throw "ambiguous command order"
  let uncertain := observations.filterMap fun | .uncertain t why => some (t, why) | _ => none
  if let some (barrier, why) := (uncertain.mergeSort (fun a b => b.1 ≤ a.1)).head? then
    words := words.filter fun w => barrier < w.said
    if words.isEmpty then throw why
  let mut state := Request.absent
  for word in words do
    state := if word.hold then .held word.id else match state with
      | .lands earlier => .lands (word :: earlier)
      | _ => .lands [word]
  return state

def sourceUpdate (ref head : String) (activity : Json) : Option Stamp := do
  let [a] ← arr activity | none
  guard ((positiveId a).isSome && str "ref" a == some ("refs/heads/" ++ ref) && !ref.isEmpty)
  let kind ← str "activity_type" a
  let before ← str "before" a
  guard (Speech.isSha before.toList && str "after" a == some head && !head.all (· == '0') && before != head)
  guard (if kind == "branch_creation" then before.all (· == '0')
         else ["push", "force_push"].contains kind && !before.all (· == '0'))
  time "timestamp" a

structure Context where
  latestReset : Stamp := 0
  specLabel : Option (Stamp × Bool) := none

def context (owner : Account) (events : List Json) (needsLabel : Bool) : Except String Context := do
  let some ids := events.mapM positiveId | throw "incomplete PR event history"
  unless ids.Nodup do throw "duplicate PR event"
  let mut result : Context := {}
  let mut labels := []
  for event in events do
    let some kind := str "event" event | throw "unread PR event"
    if ["base_ref_changed", "automatic_base_change_succeeded", "closed", "reopened",
        "convert_to_draft", "ready_for_review"].contains kind then
      let some t := time "created_at" event | throw "unknown PR lifecycle event time"
      result := { result with latestReset := max result.latestReset t }
    if needsLabel && ["labeled", "unlabeled"].contains kind then
      let some label := (field "label" event).bind (str "name") | throw "unknown label event"
      if label == "spec-approved" then
        let some t := time "created_at" event | throw "unknown spec-approved event time"
        labels := (t, kind, event) :: labels
  if let some latest := (labels.map Prod.fst).max? then
    let [(_, kind, event)] := labels.filter (fun e => e.1 == latest)
      | throw "ambiguous spec-approved event order"
    let ownerApplied := kind == "labeled" && personal event &&
      ((field "actor" event).any (fun a => (isOwner owner a).toOption == some true))
    result := { result with specLabel := some (latest, ownerApplied) }
  return result

def currentRun (words : List Word) (after : Stamp) : Option (Fifo.CheckedAuthorizationRun × Stamp) := do
  let first :: rest := (words.filter (fun w => after < w.said)).reverse | none
  return (⟨first.id, rest.map (·.id)⟩, first.said)

end MitosGate.Land.OwnerCommand
