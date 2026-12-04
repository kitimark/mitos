import MitosGate.Land.OwnerCommand
import MitosGate.SnapshotCli
import MitosGate.Watch.Route

namespace MitosGate.LandViewCli

open Lean (Json)
open Land
open SnapshotCli (arr field str nat bool load pages)

private structure DisplayRequest where
  created : Speech.Stamp
  text : String

private abbrev Row := Land.Fifo.CheckedAdmission DisplayRequest String

private def loadPages (dir : System.FilePath) (name : String) : IO (Option (List Json)) := do
  return (← load dir name).bind pages

private def boundGate (protection : Json) : Bool := (do
  unless bool "enabled" protection == some true do none
  let required ← field "required_status_checks" protection
  let contexts ← (field "contexts" required).bind arr
  let [check] ← (field "checks" required).bind arr | none
  guard (contexts == [.str "gate"] && str "context" check == some "gate" &&
    nat "app_id" check == some 15368)
  return () : Option Unit).isSome

private def latestAttempt (run latest : Json) (head : String) : Option (Nat × Nat) := do
  let id ← nat "id" run
  let attempt ← nat "run_attempt" run
  let [lastRun] ← (field "workflow_runs" latest).bind arr | none
  guard ((nat "total_count" latest).any (0 < ·) && nat "id" lastRun == some id &&
    nat "run_attempt" lastRun == some attempt && str "head_sha" lastRun == some head &&
    str "status" lastRun == some "completed" && str "conclusion" lastRun == str "conclusion" run)
  return (id, attempt)

private def ci (dir : System.FilePath) (repo main : String) (n : Nat) (head : String) : IO (Except String String) := do
  unless (← load dir "protection").any boundGate do
    return .ok "wait: required app-bound gate unavailable"
  let result ← SnapshotCli.exactHeadCi dir repo n head main none
  match result with
  | .missing => return .ok "wait: missing exact-head gate"
  | .pending => return .ok "wait: incomplete or pending exact-head CI"
  | _ => pure ()
  let run ← load dir s!"ordinary-run-{n}"
  let latest ← load dir s!"latest-ci-{n}"
  let some (id, attempt) := run.bind (fun r => latest.bind (latestAttempt r · head))
    | return .ok "wait: latest PR workflow run or attempt unavailable, pending or changed"
  let source := s!"https://github.com/{repo}/actions/runs/{id}/attempts/{attempt}"
  match result with
  | .failure => return .error s!"failed exact-head gate or workflow {source}"
  | .cancelled => return .ok s!"wait: cancelled gate {source}"
  | .skipped => return .ok s!"wait: skipped gate {source}"
  | .success => return .ok s!"observed required gate success {source}"
  | .missing | .pending => return .ok "wait: incomplete or pending exact-head CI"

private structure Revision where
  ref : String
  sha : String
  repo : String
  id : Nat
  deriving BEq

private def revision (side : String) (j : Json) : Option Revision := do
  let data ← field side j
  let repo ← field "repo" data
  let sha ← str "sha" data
  guard (Speech.isSha sha.toList && !sha.all (· == '0'))
  return ⟨← str "ref" data, sha, ← str "full_name" repo, ← nat "id" repo⟩

private def row (dir : System.FilePath) (repo main : String) (repository : OwnerCommand.Repository)
    (stacks : Option (List Nat)) (n : Nat) (j : Json) : IO (Option Row) := do
  let url := s!"https://github.com/{repo}/pull/{n}"
  let blocked (why : String) : Option Row := some (.humanBlocked n s!"manual #{n} {url} | {why}")
  let some comments := (← load dir s!"comments-{n}").bind arr | return blocked "incomplete comment read"
  unless comments.all (fun c => str "issue_url" c == some s!"https://api.github.com/repos/{repo}/issues/{n}") do
    return blocked "comment identity unavailable or mismatched"
  match OwnerCommand.request repository.owner url comments with
  | .error why => return blocked why
  | .ok .absent => return none
  | .ok (.held id) => return blocked s!"owner-account /hold {url}#issuecomment-{id}"
  | .ok (.lands words) =>
    unless str "state" j == some "open" do return blocked "unknown PR state"
    unless bool "draft" j == some false do return blocked "draft or unknown state"
    let some head := revision "head" j | return blocked "head moved or unavailable"
    let some base := revision "base" j | return blocked "base moved or unavailable"
    if head.repo != repo then return blocked "fork or unknown head repository"
    if base.ref != "main" || base.repo != repo then return blocked "stack or non-main base"
    let some stacked := stacks | return blocked "unknown stack membership"
    if stacked.contains n then return blocked "stack member"
    let some detail ← load dir s!"pull-{n}" | return blocked "missing current PR detail"
    unless nat "number" detail == some n && str "state" detail == some "open" &&
        bool "merged" detail == some false && bool "draft" detail == some false &&
        revision "head" detail == some head && revision "base" detail == some base &&
        head.id == repository.id && base.id == repository.id do
      return blocked "head, base or state moved or unavailable"
    let some changed := (← load dir s!"activity-{n}").bind (OwnerCommand.sourceUpdate head.ref head.sha)
      | return blocked "missing or mismatched current source activity"
    let events ← load dir s!"lifecycle-{n}"
    let (some reset, some movement) :=
        (events.bind (OwnerCommand.latestEvent "reset"), events.bind (OwnerCommand.latestEvent "movement"))
      | return blocked "incomplete PR lifecycle event history"
    if changed ≤ movement then return blocked "source activity does not postdate visible head movement"
    let some (run, created) := OwnerCommand.currentRun words (max changed reset)
      | return blocked "fresh /land needed after latest source update or PR lifecycle change"
    let evidence := s!"head {head.sha} /land {url}#issuecomment-{run.firstValid}"
    if bool "mergeable" detail == some false || str "mergeable_state" detail == some "dirty" then
      return blocked s!"{evidence} | merge conflict"
    match ← ci dir repo main n head.sha with
    | .error reason => return blocked s!"{evidence} | {reason}"
    | .ok checks =>
      let mergeability :=
        if bool "mergeable" detail == some true && str "mergeable_state" detail == some "clean"
        then "clean mergeability observed"
        else "wait: mergeability unresolved or blocked"
      let line := s!"request #{n} {url} {evidence} | {checks} | {mergeability}"
      return some (.active n run (.waiting ⟨created, line⟩))

private def run (dir : System.FilePath) (repo main : String) (limit : Option Nat) : IO UInt32 := do
  let some repository := Watch.Repo.parse? repo | IO.eprintln "invalid repository"; return 2
  unless Speech.isSha main.toList && !main.all (· == '0') do IO.eprintln "invalid main SHA"; return 2
  let some identity := (← load dir "repo").bind (OwnerCommand.repositoryIdentity repo repository.owner)
    | IO.eprintln "missing or mismatched repository owner identity"; return 1
  let some listing ← loadPages dir "open" | IO.eprintln "incomplete open PR listing"; return 1
  let some ids := listing.mapM (nat "number") | IO.eprintln "unidentified PR in listing"; return 1
  unless ids.Nodup && ids.all (0 < ·) do IO.eprintln "invalid or duplicate PR in listing"; return 1
  let stacks := (← load dir "stacks").bind SnapshotCli.stacksOf
  let mut scanned := 0
  let mut rows := #[]
  for (n, j) in ids.zip listing do
    if ["closed", "merged"].contains ((str "state" j).getD "") || bool "merged" j == some true ||
        ((field "merged_at" j).bind (·.getStr?.toOption)).isSome then continue
    scanned := scanned + 1
    if let some entry ← row dir repo main identity stacks n j then
      rows := rows.push entry
  let selected := Land.Fifo.select rows.toList
  let turns := selected.activeLine
  unless (turns.map (·.firstValidCommentId)).Nodup do
    IO.eprintln "manual: ambiguous request order, duplicate command IDs"
    return 1
  let active := turns.filterMap fun turn => match turn.status with
    | .waiting line => some line
    | .ready => none
  unless (active.zip active.tail).all (fun (a, b) => a.created ≤ b.created) do
    IO.eprintln "manual: visible request timestamps disagree with command ID order"
    return 1
  let others := selected.humanBlocked.mergeSort fun a b => a.1 ≤ b.1
  let lines := active.map (·.text) ++ others.map Prod.snd
  IO.println s!"Owner-command preview at main {main}. Only commands created after {OwnerCommand.previewFence} are considered."
  IO.println "Positions follow the first visible current /land by issue comment ID. CI waits retain their position."
  IO.println "Read-only. Owner merges manually. Accepted heads, deleted history and in-flight operations are unavailable."
  let shown := lines.take (limit.getD lines.length)
  for line in shown do IO.println line
  IO.println s!"scanned {scanned} open PRs; shown {shown.length} of {lines.length} rows ({lines.length - shown.length} omitted)"
  return 0

def cli (args : List String) : IO UInt32 := do
  match args with
  | [dir, repo, main] => run dir repo main none
  | [dir, repo, main, count] =>
    let some n := count.toNat? | IO.eprintln "limit must be a nonnegative integer"; return 2
    run dir repo main (some n)
  | _ => IO.eprintln "usage: mitos-gate land-view DIR REPO MAIN [LIMIT]"; return 2

end MitosGate.LandViewCli
