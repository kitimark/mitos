import MitosGate.Land.Fifo
import MitosGate.ReviewCli

namespace MitosGate.Land.Visible

open Lean (Json)

inductive Request where
  | absent
  | held (id : Nat)
  | retired (id : Nat)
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

private inductive Kind where
  | land | hold | spoke

private structure Word where
  id : Nat
  atTime : String
  kind : Kind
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
    if Speech.footer (Speech.unbom body.toList) then return none
  let kind := if body == "/hold" then Kind.hold else if command then .land else .spoke
  return some ⟨← idOf j, created, kind, account.id⟩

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
    state := match w.kind, state with
      | .hold, _ => .held w.id
      | .spoke, .lands _ => .retired w.id
      | .spoke, earlier => earlier
      | .land, .lands run => .lands {run with otherValidCommentIds := w.id :: run.otherValidCommentIds}
      | .land, _ => .lands ⟨w.id, []⟩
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
  | stale (source : String)
  | note (source : String)
  | positive (atTime source : String) (review : Except String String)

private def independentAccount (opener actor : Account) (source : String) : Except String String := do
  if actor.login.toLower == opener.login.toLower || actor.id == opener.id then
    throw s!"{source} uses the opener's login or account ID. A shared account cannot establish reviewer independence."
  return source

private def earlierHead (reviewed current : String) : String :=
  if reviewed == current then "" else s!" on earlier head {reviewed}"

private def submitted (repo : String) (pr : Nat) (head : String) (opener : Account) (j : Json) :
    Except String Evidence := do
  unless (← string j "pull_request_url") == s!"https://api.github.com/repos/{repo}/pulls/{pr}" do
    throw "review from another PR"
  let state ← string j "state"
  if state == "PENDING" then return .other
  let source := s!"https://github.com/{repo}/pull/{pr}#pullrequestreview-{← idOf j}"
  if state == "COMMENTED" then
    let login ← string (← field j "user") "login"
    let shared := if login.toLower == opener.login.toLower then " under the opener's login" else ""
    return .note s!"{source} is a COMMENTED review by @{login}{shared}, without a submitted approval"
  unless ["APPROVED", "DISMISSED", "CHANGES_REQUESTED"].contains state do throw "unknown review state"
  let commit ← string j "commit_id"
  unless Speech.isSha commit.toList do throw "unread reviewed head"
  if state != "APPROVED" then throw s!"{source} is {state}{earlierHead commit head}"
  if commit != head then return .stale source
  let submittedAt ← time j "submitted_at"
  if let .ok edited := j.getObjVal? "updated_at" then
    unless edited == .str submittedAt do throw s!"{source} has an edit or unknown edit time"
  return .positive submittedAt source (do
    if (j.getObjVal? "performed_via_github_app").toOption.any (· != .null) then
      throw s!"{source} is app-attributed. Reviewer independence is unknown"
    let actor ← (publisher j).mapError (fun reason => s!"{source}: {reason}")
    independentAccount opener actor s!"{source} by @{actor.login}")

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
  if p.head != head then return .stale source
  return .positive created source (do
    let actor ← (publisher j).mapError (fun reason => s!"{source}: {reason}")
    let publication := s!"{source} published by @{actor.login} with declared reviewer {p.reviewer}"
    unless (← field j "performed_via_github_app") == .null do throw s!"{publication} is app-attributed"
    unless p.reviewer.toLower == actor.login.toLower do
      throw s!"{publication}. These identifiers cannot establish the actual reviewer."
    independentAccount opener actor publication)

private def summaryBody (j : Json) : Except String String := do
  match ← field j "body" with
  | .null => return ""
  | .str body => return body
  | _ => throw "unread review body"

private def ownerPost (owner : String) (j : Json) : Except String Bool := do
  let user ← field j "user"
  let login ← string user "login"
  if login.toLower != owner.toLower then return false
  if (j.getObjVal? "performed_via_github_app").toOption.any (· != .null) then return false
  let _ ← publisher j
  return !Speech.footer (Speech.unbom (← summaryBody j).toList)

private def reviewSpeech (owner repo : String) (pr : Nat) (reviews inlinePosts : List Json) :
    Except String (List (String × String)) := do
  let mut speech := []
  let mut parents := []
  for post in inlinePosts do
    unless (← string post "pull_request_url") == s!"https://api.github.com/repos/{repo}/pulls/{pr}" do
      throw "inline review comment from another PR"
    let parent ← (post.getObjValAs? Nat "pull_request_review_id").mapError fun _ => "unknown inline review"
    let source := s!"https://github.com/{repo}/pull/{pr}#discussion_r{← idOf post}"
    let some review := reviews.find? (fun j => (idOf j).toOption == some parent)
      | throw s!"{source} has no visible parent review"
    unless (← string review "state") != "PENDING" do throw s!"{source} has an unsubmitted parent review"
    let submittedAt ← time review "submitted_at"
    parents := parent :: parents
    if ← ownerPost owner post then
      let created ← time post "created_at"
      let updated ← time post "updated_at"
      unless created ≤ updated do throw s!"{source} has an unknown edit time"
      speech := (max submittedAt updated, source) :: speech
  for review in reviews do
    let state ← string review "state"
    if state == "PENDING" then continue
    unless ← ownerPost owner review do continue
    let id ← idOf review
    let source := s!"https://github.com/{repo}/pull/{pr}#pullrequestreview-{id}"
    let submittedAt ← time review "submitted_at"
    if !(← summaryBody review).isEmpty then
      let .ok updated := time review "updated_at"
        | throw s!"{source} contains owner review text with unknown edit time"
      unless submittedAt ≤ updated do throw s!"{source} has an unknown edit time"
      speech := (updated, source) :: speech
    else if state == "APPROVED" || state == "CHANGES_REQUESTED" then
      speech := (submittedAt, source) :: speech
    else if !parents.contains id then
      throw s!"{source} is an owner {state} review without a visible post or known last speech"
  return speech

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

private def selectRequest (repo owner : String) (pr : Nat) (head : String) (opener : Account)
    (command : Fifo.CheckedAuthorizationRun) (comments reviews inlinePosts : List Json) :
    Except String ReviewedRequest := do
  unless !opener.login.isEmpty && 0 < opener.id && opener.id < 2^64 && Speech.isSha head.toList do throw "unknown opener or head"
  let reviewIds ← reviews.mapM idOf
  let commentIds ← comments.mapM idOf
  unless reviewIds.Nodup && commentIds.Nodup do throw "duplicate review or comment ID"
  let facts := (← reviews.mapM (submitted repo pr head opener)) ++
    (← comments.mapM (published repo pr head opener))
  let words := (commentIds.zip (← comments.mapM (time · "created_at"))).filter
    fun w => command.commentIds.contains w.1
  let some latest := (words.map Prod.snd).max? | throw "missing visible /land"
  let positives := facts.filterMap fun | .positive t link r => some (t, link, r) | _ => none
  let earlier ← (positives.filter (fun p => p.1 < latest)).mapM fun (t, _, r) => do return (t, ← r)
  if let some (_, link, _) := positives.find? (fun p => p.1 == latest) then
    throw s!"review {link} and /land have ambiguous ordering"
  let [(reviewedAt, source)] := earlier
    | if !earlier.isEmpty then
        let examples := String.intercalate ", " ((earlier.take 2).map Prod.snd)
        throw s!"multiple exact-head reviews before /land, clarify which it refers to: {examples}"
      else if let some (_, link, _) := positives.head? then
        throw s!"exact-head review {link} follows the visible /land requests"
      else if let some why := facts.findSome? (fun | .stale s => some s | _ => none) then
        throw s!"{why}: review is for a different head"
      else if let some why := facts.findSome? (fun | .note s => some s | _ => none) then throw why
      else throw "no visible exact-head review"
  let speech ← reviewSpeech owner repo pr reviews inlinePosts
  let mut after := reviewedAt
  for (said, post) in speech do
    if latest ≤ said then throw s!"owner review speech at {post} retires /land or ties it"
    after := max after said
  let first :: rest := placesAfter after command words | throw "no later reviewed /land"
  return .observed ⟨first, rest⟩ s!"manual review: {source}. Confirm actual reviewer independence and exact change."

def reviewedRequest (repo : String) (pr : Nat) (head owner opener : String) (openerId : Nat)
    (command : Fifo.CheckedAuthorizationRun) (comments reviews inlinePosts : List Json) : ReviewedRequest :=
  match selectRequest repo owner pr head ⟨opener, openerId⟩ command comments reviews inlinePosts with
  | .ok result => result
  | .error why => .waiting s!"wait: {why}"

end MitosGate.Land.Visible
