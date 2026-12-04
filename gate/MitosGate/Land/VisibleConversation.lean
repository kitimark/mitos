import MitosGate.Land.Fifo
import MitosGate.ReviewCli

namespace MitosGate.Land.Visible

open Lean (Json)

inductive Request where
  | absent
  | held (id : Nat)
  | lands (run : Fifo.CheckedAuthorizationRun)
  | unclear (why : String)

private def field (j : Json) (key : String) : Except String Json :=
  (j.getObjVal? key).mapError fun _ => s!"missing {key}"

private def string (j : Json) (key : String) : Except String String :=
  (j.getObjValAs? String key).mapError fun _ => s!"unread {key}"

private def idOf (j : Json) : Except String Nat := do
  let id ← (j.getObjValAs? Nat "id").mapError fun _ => "missing ID"
  unless 0 < id && id < 2^64 do throw "invalid GitHub ID"
  return id

private def time (j : Json) (key : String) : Except String String := do
  let s ← string j key
  unless (Speech.stamp? s.toList).any ReviewCli.createdOk do throw s!"invalid {key}"
  return s

private structure Account where
  login : String
  id : Nat

private def publisher (j : Json) : Except String Account := do
  let user ← field j "user"
  let id ← idOf user
  let login ← string user "login"
  unless (← string user "type") == "User" && !login.isEmpty && login.length ≤ 39 &&
      login.toList.all (fun c => c.isAlphanum || c == '-') do throw "unknown or app reviewer"
  return ⟨login, id⟩

private structure Word where
  id : Nat
  atTime : String
  hold : Bool
  actorId : Nat

private def word (owner : String) (j : Json) : Except String (Option Word) := do
  let user ← field j "user"
  let login ← string user "login"
  unless login.toLower == owner.toLower do return none
  let body := (← string j "body").trimAscii.toString
  let command := body == "/land" || body == "/hold"
  let app ← field j "performed_via_github_app"
  if app != .null then
    let _ ← string app "slug"
    if command then throw "app-attributed owner command"
    return none
  let account ← publisher j
  let created ← time j "created_at"
  unless created == (← time j "updated_at") do throw "edited owner comment"
  unless command do
    if (body.splitOn "\n").any (fun line =>
        let l := line.trimAscii.toString
        l == "/land" || l == "/hold" || l.startsWith "/land " || l.startsWith "/hold ") then
      throw "owner command needs interpretation"
    return none
  return some ⟨← idOf j, created, body == "/hold", account.id⟩

private def collect (owner : String) (comments : List Json) : Except String Request := do
  let ids ← comments.mapM idOf
  unless ids.Nodup do throw "duplicate issue comment ID"
  let words := (← comments.mapM (word owner)).reduceOption.mergeSort fun a b => a.id ≤ b.id
  let mut previous : Option Word := none
  let mut state := Request.absent
  for w in words do
    if let some old := previous then
      unless old.atTime < w.atTime && old.actorId == w.actorId do
        throw "ambiguous owner command order or identity"
    previous := some w
    state := if w.hold then .held w.id else match state with
      | .lands run => .lands {run with otherValidCommentIds := w.id :: run.otherValidCommentIds}
      | _ => .lands ⟨w.id, []⟩
  return state

def request (owner : String) (comments : List Json) : Request :=
  match collect owner comments with
  | .ok result => result
  | .error reason => .unclear reason

inductive ReviewedRequest where
  | waiting (why : String)
  | observed (run : Fifo.CheckedAuthorizationRun) (review : String)

private inductive Evidence where
  | other
  | stale
  | candidate (atTime source : String)
  deriving BEq

private def candidate (opener actor : Account) (atTime source : String) : Except String Evidence := do
  if actor.login.toLower == opener.login.toLower || actor.id == opener.id then
    throw s!"{source} uses the opener's login or account ID. The actual reviewer is unclear."
  return .candidate atTime source

private def earlierHead (reviewed current : String) : String :=
  if reviewed == current then "" else s!" on earlier head {reviewed}"

private def submitted (repo : String) (pr : Nat) (head : String) (opener : Account) (j : Json) :
    Except String Evidence := do
  unless (← string j "pull_request_url") == s!"https://api.github.com/repos/{repo}/pulls/{pr}" do
    throw "review from another PR"
  let state ← string j "state"
  if state == "PENDING" || state == "COMMENTED" then return .other
  let source := s!"https://github.com/{repo}/pull/{pr}#pullrequestreview-{← idOf j}"
  unless ["APPROVED", "DISMISSED", "CHANGES_REQUESTED"].contains state do throw "unknown review state"
  let commit ← string j "commit_id"
  unless Speech.isSha commit.toList do throw "unread reviewed head"
  if state != "APPROVED" then throw s!"{source} is {state}{earlierHead commit head}"
  if commit != head then return .stale
  let actor ← publisher j
  if (j.getObjVal? "performed_via_github_app").toOption.any (· != .null) then
    throw s!"{source} is app-attributed"
  let submittedAt ← time j "submitted_at"
  if let .ok edited := j.getObjVal? "updated_at" then
    unless edited == .str submittedAt do throw s!"{source} has an edit or unknown edit time"
  candidate opener actor submittedAt s!"{source} by @{actor.login}"

private def published (repo : String) (pr : Nat) (head : String) (opener : Account) (j : Json) :
    Except String Evidence := do
  unless (← string j "issue_url") == s!"https://api.github.com/repos/{repo}/issues/{pr}" do
    throw "comment from another PR"
  let body ← string j "body"
  let marked := body.startsWith "~~~mitos-review"
  let created ← time j "created_at"
  let updated ← time j "updated_at"
  let bot := (j.getObjVal? "user" >>= (·.getObjValAs? String "type")).toOption == some "Bot"
  let app := (j.getObjVal? "performed_via_github_app" >>= (·.getObjValAs? String "slug")).isOk
  if !marked && (created == updated || bot || app) then return .other
  let source := s!"https://github.com/{repo}/pull/{pr}#issuecomment-{← idOf j}"
  unless created == updated do throw s!"edited issue comment {source}"
  let p ← (ReviewCli.readBody body).mapError fun _ => s!"malformed verdict at {source}"
  unless p.repo == repo && p.pr == pr do throw s!"{source} names another PR"
  if p.result != "pass" then throw s!"{source} declares {p.result}{earlierHead p.head head}"
  if p.head != head then return .stale
  let actor ← publisher j
  let publication := s!"{source} published by @{actor.login} with declared reviewer {p.reviewer}"
  unless (← field j "performed_via_github_app") == .null do throw s!"{publication} is app-attributed"
  unless p.reviewer.toLower == actor.login.toLower do
    throw s!"{publication}. These identifiers cannot establish the actual reviewer."
  candidate opener actor created publication

def placesAfter (reviewedAt : String) (run : Fifo.CheckedAuthorizationRun)
    (words : List (Nat × String)) : List Nat :=
  (words.filter fun w => decide (w.1 ∈ run.commentIds ∧ reviewedAt < w.2)).map Prod.fst

theorem mem_placesAfter {id : Nat} {reviewedAt : String} {run : Fifo.CheckedAuthorizationRun}
    {words : List (Nat × String)} :
    id ∈ placesAfter reviewedAt run words ↔
      id ∈ run.commentIds ∧ ∃ said, (id, said) ∈ words ∧ reviewedAt < said := by
  constructor
  · intro h
    obtain ⟨⟨i, said⟩, hw, rfl⟩ := List.mem_map.mp h
    obtain ⟨hw, hi⟩ := List.mem_filter.mp hw
    exact ⟨(of_decide_eq_true hi).1, said, hw, (of_decide_eq_true hi).2⟩
  · rintro ⟨hi, said, hw, ht⟩
    exact List.mem_map.mpr ⟨(id, said), List.mem_filter.mpr ⟨hw, decide_eq_true ⟨hi, ht⟩⟩, rfl⟩

private def selectRequest (repo : String) (pr : Nat) (head : String) (opener : Account)
    (command : Fifo.CheckedAuthorizationRun) (comments reviews : List Json) :
    Except String ReviewedRequest := do
  unless !opener.login.isEmpty && 0 < opener.id && opener.id < 2^64 && Speech.isSha head.toList do throw "unknown opener or head"
  let reviewIds ← reviews.mapM idOf
  let commentIds ← comments.mapM idOf
  unless reviewIds.Nodup && commentIds.Nodup do throw "duplicate review or comment ID"
  let facts := (← reviews.mapM (submitted repo pr head opener)) ++
    (← comments.mapM (published repo pr head opener))
  let candidates := facts.filterMap fun | .candidate t s => some (t, s) | _ => none
  let [(reviewedAt, source)] := candidates
    | if !candidates.isEmpty then throw "multiple exact-head reviews, clarify which /land refers to"
      else if facts.contains .stale then throw "review is for a different head"
      else throw "no visible exact-head review"
  let words := commentIds.zip (← comments.mapM (time · "created_at"))
  if words.any (fun w => command.commentIds.contains w.1 && w.2 == reviewedAt) then
    throw "review and /land have ambiguous ordering"
  let first :: rest := placesAfter reviewedAt command words
    | throw "exact-head review follows the visible /land requests"
  return .observed ⟨first, rest⟩ s!"manual review: {source}. Confirm actual reviewer independence and exact change."

def reviewedRequest (repo : String) (pr : Nat) (head opener : String) (openerId : Nat)
    (command : Fifo.CheckedAuthorizationRun) (comments reviews : List Json) : ReviewedRequest :=
  match selectRequest repo pr head ⟨opener, openerId⟩ command comments reviews with
  | .ok result => result
  | .error why => .waiting s!"wait: {why}"

end MitosGate.Land.Visible
