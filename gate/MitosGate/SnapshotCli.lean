import Lean.Data.Json
import MitosGate.Snapshot
import MitosGate.SpeechCli
import MitosGate.ContentId
import MitosGate.Provenance.Outside
import MitosGate.ReviewAdmission.Ordinary

/-!
# `mitos-gate snapshot`: what GitHub said, as one `land` snapshot

`mitos-gate snapshot <dir>` reads the REST responses that `gate/snapshot-fetch.sh` saved in
`<dir>` and prints one line of JSON, `{"prs": [...], "main": <sha>, "notes": [...]}`, which
`mitos-gate land` reads. `main` is the commit `main` was read at.
A response that is missing (its read failed) or not of its route's shape is a failed read, and
`MitosGate.Snapshot` decides what it does: the pull requests that need it hold. `notes` holds
`Snapshot.note` of each pull request, which says why it holds or is not admitted, and what the
owner's word is once the failed reads succeed.

Two reads have no such fallback, so the command stops with one line on standard error and exit 1:
the repository and the list of open pull requests, and the commit of `main`. A usage error is
exit 2.

The commits come from git in the current clone, which must be the repository read. A commit the
clone lacks is fetched from `origin`. Each content id is `mitos-gate content-id <main> <commit>`
of this build, and a commit that cannot be fetched or measured has none, so nothing carries to or
from it. The replay that `Base.clean` names picks each commit of the branch onto `main` with
`git merge-tree`, so it adds objects and moves no ref.
-/

open Lean (Json)

namespace MitosGate.SnapshotCli

open Snapshot
open Land (Sha Obs Base Gate Word Verdict Teammate Result)
open Speech (Stamp isSha)

def load (dir : System.FilePath) (name : String) : IO (Option Json) := do
  let p := dir / (name ++ ".json")
  unless ← p.pathExists do return none
  try
    return (Json.parse (← IO.FS.readFile p)).toOption
  catch _ => return none

def field (k : String) (j : Json) : Option Json := (j.getObjVal? k).toOption

def str (k : String) (j : Json) : Option String := (field k j).bind (·.getStr?.toOption)

def nat (k : String) (j : Json) : Option Nat := (field k j).bind (·.getNat?.toOption)

def bool (k : String) (j : Json) : Option Bool := (field k j).bind (·.getBool?.toOption)

def arr (j : Json) : Option (List Json) := j.getArr?.toOption.map Array.toList

def strNullAsEmpty (k : String) (j : Json) : Option String :=
  match field k j with
  | some .null => some ""
  | some (.str s) => some s
  | _ => none

def stamp (k : String) (j : Json) : Option Stamp := (str k j).bind (Speech.stamp? ·.toList)

def login (k : String) (j : Json) : Option String :=
  match field k j with
  | some .null => some ""
  | some u => str "login" u
  | none => none

/-- `gh api --paginate --slurp`: a list of one or more pages, each a list. -/
def pages (j : Json) : Option (List Json) := do
  let ps ← arr j
  if ps.isEmpty then none else (ps.mapM arr).map List.flatten

def pull (j : Json) : Option Pull := do
  let head ← field "head" j
  let base ← field "base" j
  let sha ← str "sha" head
  unless isSha sha.toList do none
  let headRepo ← match field "repo" head with
    | some .null => some none
    | some r => (str "full_name" r).map some
    | none => none
  let labels ← (field "labels" j).bind arr >>= (·.mapM (str "name"))
  return { number := ← nat "number" j, state := ← str "state" j, draft := ← bool "draft" j,
           head := sha, headRepo, baseRef := ← str "ref" base,
           baseRepo := ← (field "repo" base).bind (str "full_name"), labels,
           body := ← strNullAsEmpty "body" j }

def protectionOf (j : Json) : Option Protection := do
  let admins ← (field "enforce_admins" j).bind (bool "enabled")
  match field "required_status_checks" j with
  | none => return ⟨admins, false, []⟩
  | some rsc =>
    let strict ← bool "strict" rsc
    let contexts ← (field "contexts" rsc).bind arr >>= (·.mapM (·.getStr?.toOption))
    let checks ← match field "checks" rsc with
      | none => some []
      | some c => arr c >>= (·.mapM (str "context"))
    return ⟨admins, strict, contexts ++ checks⟩

def stacksOf (j : Json) : Option (List Nat) := do
  let stacks ← pages j
  let prs ← stacks.mapM fun s => (field "pull_requests" s).bind arr >>= (·.mapM (nat "number"))
  return prs.flatten

def provenanceIssueOf (owner : String) (j : Json) : Option String := do
  unless str "title" j == some "Provenance record" && login "user" j == some owner &&
      str "state" j == some "open" && (field "pull_request" j).isNone do none
  str "body" j

/-- `repos/{repo}/issues/{n}`, the one route that names the app that opened pull request `n`. -/
def openerOf (owner : String) (n : Nat) : Option Json → Provenance.Outside.Opener
  | none => .unread
  | some j =>
    if nat "number" j != some n then .unread
    else
      match login "user" j, field "performed_via_github_app" j with
      | some u, some a =>
        if u != owner then .stranger
        else
          match a with
          | .null => .hand
          | _ => match str "slug" a with
            | some s => .app s
            | none => .unread
      | _, _ => .unread

def provenanceOf (owner : String) (records : List Provenance.PullRecord)
    (pulls : List (Pull × Reads × Provenance.Outside.Opener)) :
    List Provenance.PullFact × List (Nat × Provenance.Outside.Why) :=
  pulls.foldr (fun (p, r, opener) (fs, ws) =>
    match records.find? (·.number == p.number) with
    | none => (fs, ws)
    | some e =>
      match Provenance.Outside.resolve ⟨owner, opener, r.comments.getD [], (activity p r).getD []⟩ e with
      | .ok f => (f :: fs, ws)
      | .error w => (fs, (p.number, w) :: ws)) ([], [])

def commentsOf (j : Json) : Option (List Speech.Comment) :=
  pages j >>= (·.mapM fun c => (SpeechCli.comment c).toOption)

def reviewCommentsOf (j : Json) : Option (List Post) :=
  pages j >>= (·.mapM fun c => do
    return ⟨← login "user" c, none, ← stamp "created_at" c, ← stamp "updated_at" c,
      ← strNullAsEmpty "body" c, some (← nat "pull_request_review_id" c)⟩)

/-- A pending review is the owner's draft, not yet posted, and has no time. -/
def reviewsOf (j : Json) : Option (List Review) := do
  let vs ← pages j
  let vs := vs.filter fun v => str "state" v != some "PENDING"
  vs.mapM fun v => do
    return ⟨← nat "id" v, ← login "user" v, ← str "state" v,
      ← strNullAsEmpty "commit_id" v, ← stamp "submitted_at" v, ← strNullAsEmpty "body" v⟩

def activityOf (j : Json) : Option (List Carry.Push) :=
  pages j >>= (·.mapM fun a => do
    return ⟨← str "timestamp" a, ← str "activity_type" a, ← login "actor" a, ← str "before" a,
      ← str "after" a⟩)

/-- The route lists at most 3000 files, so a list that long may be cut. -/
def filesOf (j : Json) : Option (List String) := do
  let fs ← pages j
  if 3000 ≤ fs.length then none
  else
    (fs.mapM fun f => do
      let n ← str "filename" f
      match field "previous_filename" f with
      | none => some [n]
      | some (.str o) => some [n, o]
      | some _ => none).map List.flatten

inductive ReviewRoute where
  | ordinary (paths : List String) (reportedBase : Sha)
  | legacy (paths labels : List String) (count : Nat)
  | unavailable

def ReviewRoute.name : ReviewRoute → String
  | .ordinary .. => "ordinary"
  | .legacy .. => "protected"
  | .unavailable => "unavailable"

private def routePin (repo : String) (number : Nat) (head main : Sha) (j : Json) :
    Option (String × Sha × Nat × List String) := do
  let tip ← field "head" j
  let base ← field "base" j
  let ref ← str "ref" tip
  let reportedBase ← str "sha" base
  let labels ← (field "labels" j).bind arr >>= (·.mapM (str "name"))
  unless 0 < number && str "state" j == some "open" && nat "number" j == some number &&
      str "sha" tip == some head && !ref.isEmpty &&
      [head, main, reportedBase].all (fun sha => isSha sha.toList && !sha.all (· == '0')) &&
      (field "repo" tip).bind (str "full_name") == some repo &&
      (field "repo" base).bind (str "full_name") == some repo &&
      str "ref" base == some "main" do none
  return (ref, reportedBase, ← nat "changed_files" j, labels.mergeSort)

private structure ChangedFile where
  path : String
  status : String
  old : Option String
  deriving BEq

private def changedFiles (rows : List Json) : Option (List ChangedFile) := do
  let files ← rows.mapM fun row => do
    let path ← str "filename" row
    let status ← str "status" row
    unless !path.isEmpty do none
    match status, field "previous_filename" row with
    | "renamed", some (.str old) | "copied", some (.str old) =>
      if old.isEmpty then none else some (⟨path, status, some old⟩ : ChangedFile)
    | _, none =>
      if ["added", "modified", "removed", "changed", "unchanged"].contains status then
        some ⟨path, status, none⟩
      else none
    | _, _ => none
  let files := files.mergeSort (fun a b => a.path ≤ b.path)
  unless (files.zip files.tail).all (fun (a, b) => a.path != b.path) do none
  return files

private def listed (repo : String) (number : Nat) (head main : Sha)
    (before pagesJ after : Json) : Option (List ChangedFile × List String × Sha) := do
  let pin ← routePin repo number head main before
  unless (← routePin repo number head main after) == pin do none
  let (_, reportedBase, count, labels) := pin
  let rows ← pages pagesJ
  unless 0 < count && count < 3000 && rows.length == count do none
  return (← changedFiles rows, labels, reportedBase)

private inductive Comparison where
  | complete | capped

private def comparison (repo head main : String) (files : List ChangedFile) (j : Json) :
    Option Comparison := do
  let commits ← (field "commits" j).bind arr
  unless str "url" j == some s!"https://api.github.com/repos/{repo}/compare/{main}...{head}" &&
      (field "base_commit" j).bind (str "sha") == some main &&
      commits.getLast?.bind (str "sha") == some head do none
  let pinned ← (field "files" j).bind arr >>= changedFiles
  if pinned.length < 300 then
    if pinned == files then some .complete else none
  else if pinned.length == 300 && 300 ≤ files.length && pinned.all files.contains then
    some .capped
  else none

private def localPathsAgree (head main : Sha) (paths : List String) : IO Bool := do
  let git := fun args => (ContentId.git (#["--no-lazy-fetch", "--no-replace-objects"] ++ args)).run
  let .ok bases ← git #["merge-base", "--all", main, head] | return false
  let some lines := String.fromUTF8? bases | return false
  let [base, ""] := lines.splitOn "\n" | return false
  unless isSha base.toList do return false
  let .ok diff ← git #["diff", "--name-only", "-z", "--no-ext-diff", "--no-textconv",
    "--no-renames", "--no-relative", "--ignore-submodules=none", base, head, "--"] | return false
  let some names := String.fromUTF8? diff | return false
  let names := names.splitOn "\x00"
  return names.getLast? == some "" && names.dropLast.mergeSort == paths.eraseDups.mergeSort

private def jsonFile (p : System.FilePath) : IO (Option Json) := do
  try return (Json.parse (← IO.FS.readFile p)).toOption catch _ => return none

def requiresRouteLabel (paths labels : List String) : Bool :=
  labels.contains "spec-approved" && !paths.any (fun path => Land.keptPath path || specPath path)

private def routeFromFiles (repo : String) (number : Nat) (head main : Sha)
    (before pages after compare : System.FilePath) : IO ReviewRoute := do
  let some b ← jsonFile before | return .unavailable
  let some f ← jsonFile pages | return .unavailable
  let some a ← jsonFile after | return .unavailable
  let some (files, labels, reportedBase) := listed repo number head main b f a | return .unavailable
  let paths := files.flatMap fun row => row.path :: row.old.toList
  let needsLocal ← if ← compare.pathExists then do
    let some j ← jsonFile compare | return .unavailable
    match comparison repo head main files j with
    | some .complete => pure false
    | some .capped => pure true
    | none => return .unavailable
  else pure true
  if needsLocal then
    unless ← localPathsAgree head main paths do return .unavailable
  return if labels.contains "spec-approved" || paths.any (fun p => Land.keptPath p || specPath p)
    then .legacy paths labels files.length else .ordinary paths reportedBase

def reviewRoute (dir : System.FilePath) (repo : String) (number : Nat) (head main : Sha) :
    IO ReviewRoute :=
  routeFromFiles repo number head main (dir / s!"review-before-{number}.json")
    (dir / s!"review-files-{number}.json") (dir / s!"review-after-{number}.json")
    (dir / s!"review-compare-{number}.json")

def reviewedPull (dir : System.FilePath) (p : Pull) : IO (Option Pull) := do
  let some j ← load dir s!"review-after-{p.number}" | return none
  unless bool "merged" j == some false do return none
  return (pull j).filter (fun current => current.number == p.number && current.head == p.head)

def routeCli (args : List String) : IO UInt32 := do
  let [repo, n, head, main, before, files, after, compare] := args | return 2
  let some number := n.toNat? | return 2
  IO.println (← routeFromFiles repo number head main before files after compare).name
  return 0

private def fullHead (sha : String) : Option OwnerReview.ReviewedHead :=
  if valid : Speech.isSha sha.toList = true then
    if sha.all (· == '0') then none else some ⟨sha, valid⟩
  else none

def ownerAction (pull : OwnerReview.Pull) (j : Json) :
    Option (OwnerReview.AuthenticatedOwnerCommand pull × OwnerReview.ReviewedHead) := do
  let id ← nat "id" j
  let ownerId ← if h : 0 < id then some (⟨id, h⟩ : OwnerReview.CommentId) else none
  let created ← stamp "created_at" j
  let observed ← (str "head_at_creation" j).bind fullHead
  let command ← match (← str "body" j).splitOn " " with
    | ["/land"] => some OwnerReview.Command.bare
    | ["/land", named, review] => do
      let target ← fullHead named
      let n ← review.toNat?
      unless toString n == review do none
      if h : 0 < n then some (.explicit target ⟨n, h⟩) else none
    | _ => none
  return (⟨ownerId, created, command⟩, observed)

private def ownerStop (pull : OwnerReview.Pull) (current : Sha) (j : Json) : Option ReviewHold := do
  if str "body" j == some "/hold" then
    unless (nat "id" j).any (0 < ·) && (stamp "created_at" j).isSome &&
        (field "head_at_creation" j == some .null || ((str "head_at_creation" j).bind fullHead).isSome) do none
    return .ownerHold
  let (owner, observed) ← ownerAction pull j
  let target := match owner.command with
    | .bare => observed
    | .explicit head _ => head
  return if target.val == current then .creationHistory else .staleHead

private def archivedLegacy (repo : String) (pr botId : Nat) (owner : Json) :
    IO (Option OwnerReview.Blocker) := do
  let some heads := field "observed_legacy_heads" owner | return some .unknownStanding
  let (some tip, some atCreation) := (str "observed_tip" owner, str "head_at_creation" owner)
    | return some .unknownStanding
  let raw := Json.mkObj [("heads", heads), ("comments", .arr #[])]
  let .ok saved ← (ReviewCli.fold repo pr botId raw).run | return some .unknownStanding
  unless saved.heads[0]? == some tip && saved.heads.contains atCreation && saved.reviews.isEmpty do
    return some .unknownStanding
  return ReviewAdmission.retained saved

def archiveFloorCli (args : List String) : IO UInt32 := do
  let [repo, number, bot, path] := args | return 2
  let (some pr, some botId) := (number.toNat?, bot.toNat?) | return 2
  unless 0 < pr && 0 < botId do return 2
  let raw ← IO.FS.readFile path
  unless raw.utf8ByteSize ≤ 16777216 do return 1
  let .ok input := Json.parse raw | return 1
  let result ← (ReviewCli.fold repo pr botId input).run
  let floor := match result with
    | .ok folded =>
      if !folded.reviews.isEmpty || field "comments" input != some (.arr #[]) then "unknown"
      else match ReviewAdmission.retained folded with
        | some .standingFail => "fail"
        | some .standingHold => "hold"
        | some _ => "unknown"
        | none => "matched"
    | .error _ => "unknown"
  IO.println (Json.str floor).compress
  return 0

private def holdReason : OwnerReview.Blocker → ReviewHold
  | .standingFail => .fail
  | .standingHold => .hold
  | .unknownStanding => .lineage
  | .noEligibleReview | .unresolvedReview => .independence
  | .ambiguousReview => .ambiguousReview
  | .boundReviewUnavailable => .reviewUnavailable
  | .staleHead => .staleHead
  | .inactiveOwnerCommand | .missingOwnerAuthentication | .wrongCreationEvent => .ownerCapture
  | _ => .creationHistory

private def archivedPrior (f : ReviewCli.Folded) (ownerId : Nat) (atHead : Sha) (j : Json) : Bool :=
  let expected := ((f.reviews.filter fun row => row.id < ownerId && row.receipt.head == atHead).map fun row =>
    let r := row.receipt
    Json.mkObj [("review_id", .num row.id), ("order", .num row.id), ("head", .str r.head),
      ("declared_reviewer", .str r.reviewer), ("result", .str r.result),
      ("created", .num r.created), ("publisher_id", .num r.publisher_id), ("body_sha256", .str r.body_sha256),
      ("url", .str (Ledger.target f.repo f.pr row.id))])
  field "observed_prior_receipts" j == some (.arr expected)

def runNamed (repo : String) (check : Nat) (url : String) : Option Nat :=
  match url.splitOn "/" with
  | ["https:", "", "github.com", o, n, "actions", "runs", run, "job", job] =>
    if s!"{o}/{n}" == repo && job == toString check && !run.isEmpty && run.all Char.isDigit then
      run.toNat?
    else none
  | _ => none

def runOf (repo : String) (j : Json) (check : Nat) : Option Nat := do
  let runs ← ((← arr j).mapM fun p => (field "check_runs" p).bind arr).map List.flatten
  let c ← runs.find? (nat "id" · == some check)
  runNamed repo check (← str "details_url" c)

def jobsOf (attempt : Nat) (j : Json) : Option (List (Nat × String)) := do
  let ps ← arr j
  let total ← nat "total_count" (← ps.head?)
  let jobs ← (ps.mapM fun p => do
    unless nat "total_count" p == some total do none
    (field "jobs" p).bind arr).map List.flatten
  unless jobs.length == total do none
  jobs.mapM fun c => do
    unless nat "run_attempt" c == some attempt do none
    return (← nat "id" c, ← strNullAsEmpty "conclusion" c)

def annotationsOf (j : Json) : Option (List String) :=
  pages j >>= (·.mapM (strNullAsEmpty "message"))

def readGateRun (dir : System.FilePath) (repo k : String) (head : Sha) (checks : Option Json)
    (cs : Option (List Check)) : IO (Option GateRun) := do
  let some c := newest ((cs.getD []).filter (isGate head)) | return none
  let some run := checks.bind (runOf repo · c.id) | return none
  let some j ← load dir s!"gate-run-{k}" | return none
  unless nat "id" j == some run do return none
  let (some sha, some status, some concl, some attempt) :=
    (str "head_sha" j, str "status" j, strNullAsEmpty "conclusion" j, nat "run_attempt" j)
    | return none
  if status != "completed" then return some (.running c.id sha attempt)
  let some jobs := (← load dir s!"gate-jobs-{k}").bind (jobsOf attempt) | return none
  let mut cancelledAnnotations := #[]
  for (id, jc) in jobs do
    if jc == "cancelled" then
      let some ns := (← load dir s!"gate-notes-{k}-{id}").bind annotationsOf | return none
      cancelledAnnotations := cancelledAnnotations ++ ns.toArray
  return some (.completed c.id sha attempt concl (jobs.map (·.1)) cancelledAnnotations.toList)

def checksOf (j : Json) : Option (List Check) := do
  let ps ← arr j
  let first ← ps.head?
  let total ← nat "total_count" first
  let runs ← (ps.mapM fun p => do
    unless nat "total_count" p == some total do none
    (field "check_runs" p).bind arr).map List.flatten
  unless runs.length == total do none
  runs.mapM fun c => do
    let app ← match field "app" c with
      | some .null => some ""
      | some a => str "slug" a
      | none => none
    return ⟨← nat "id" c, ← str "name" c, app, ← str "head_sha" c, ← str "status" c,
      ← strNullAsEmpty "conclusion" c⟩

private def ordinaryRun (repo : String) (number : Nat) (head main : Sha) (replayBase : Option Sha)
    (c : Check) (protection checks run : Json) : Option (Nat × Nat) := do
  let required ← field "required_status_checks" protection
  let requiredApps ← match field "checks" required with
    | none => some []
    | some rows => arr rows
  let rawChecks ← (← arr checks).mapM fun page => (field "check_runs" page).bind arr
  let rawCheck ← rawChecks.flatten.find? (fun row => nat "id" row == some c.id)
  let appId ← ((field "app" rawCheck).bind (nat "id")).filter (0 < ·)
  unless requiredApps.all (fun row => str "context" row == some "gate" &&
    ((field "app_id" row).bind (·.getInt?.toOption)).any (fun id => id == -1 || id == Int.ofNat appId)) do none
  let runId ← runOf repo checks c.id
  let attempt ← nat "run_attempt" run
  unless 0 < c.id && 0 < runId && 0 < attempt && nat "id" run == some runId &&
    str "path" run == some ".github/workflows/ci.yml" && str "event" run == some "pull_request" &&
    str "head_sha" run == some head && (field "repository" run).bind (str "full_name") == some repo &&
    (field "head_repository" run).bind (str "full_name") == some repo do none
  let prs ← (field "pull_requests" run).bind arr
  let [pr] := prs.filter (nat "number" · == some number) | none
  let base ← (field "base" pr).bind (str "sha")
  unless (base == main || replayBase == some base) &&
    (field "head" pr).bind (str "sha") == some head && (field "base" pr).bind (str "ref") == some "main" do none
  return (runId, attempt)

private def ordinaryJobs (runId attempt : Nat) (head : Sha) (c : Check) (j : Json) :
    Option (List (Nat × String)) := do
  let jobs ← jobsOf attempt j
  unless (jobs.map Prod.fst).Nodup && jobs.contains (c.id, c.conclusion) do none
  let rows ← (← arr j).mapM fun page => (field "jobs" page).bind arr
  unless rows.flatten.all (fun row => nat "run_id" row == some runId && str "head_sha" row == some head &&
    str "status" row == some "completed") do none
  let job ← rows.flatten.find? (nat "id" · == some c.id)
  unless str "name" job == some "gate" do none
  return jobs

private def completedConclusion (s : String) : Bool :=
  ["success", "failure", "cancelled", "skipped", "neutral", "timed_out", "stale",
   "action_required", "startup_failure"].contains s

def exactHeadCi (dir : System.FilePath) (repo : String) (number : Nat) (head main : Sha)
    (replayBase : Option Sha) : IO Gate := do
  let k := toString number
  let some checks ← load dir s!"ordinary-checks-{k}" | return .pending
  let some cs := checksOf checks | return .pending
  unless (cs.map (·.id)).Nodup do return .pending
  let some c := newest (cs.filter (isGate head)) | return .missing
  let some protection ← load dir "protection" | return .pending
  let some run ← load dir s!"ordinary-run-{k}" | return .pending
  let some (runId, attempt) := ordinaryRun repo number head main replayBase c protection checks run | return .pending
  unless str "status" run == some "completed" && c.status == "completed" do return .pending
  let some result := str "conclusion" run | return .pending
  unless completedConclusion result && completedConclusion c.conclusion do return .pending
  let some jobs := (← load dir s!"ordinary-jobs-{k}").bind (ordinaryJobs runId attempt head c) | return .pending
  unless jobs.all (fun job => 0 < job.1 && completedConclusion job.2) do return .pending
  if result == "failure" && ["success", "skipped"].contains c.conclusion &&
      jobs.any (fun job => job.1 != c.id && job.2 == "failure") then return .failure
  if c.conclusion == "success" && result != "success" then return .pending
  if result == "success" && ["failure", "cancelled", "timed_out"].contains c.conclusion then return .pending
  let mut notes := #[]
  if result == "cancelled" && attempt < rerunLimit && ["failure", "cancelled"].contains c.conclusion then
    for (id, jc) in jobs do
      if jc == "cancelled" then
        let some rows := (← load dir s!"ordinary-notes-{k}-{id}").bind pages | return .pending
        let some ns := rows.mapM (fun row => (str "message" row).filter (!·.isEmpty)) | return .pending
        notes := notes ++ ns.toArray
  return gateRead head [c] (some (.completed c.id head attempt result (jobs.map Prod.fst) notes.toList))

def ordinaryCi (dir : System.FilePath) (repo : String) (p : Pull) (main : Sha)
    (replayBase : Option Sha) : IO Gate :=
  exactHeadCi dir repo p.number p.head main replayBase

def ordinaryReplayBase (replay : Bool) (head reviewedHead reviewedBase : Sha) : Option Sha :=
  if replay && head == reviewedHead then some reviewedBase else none

def ordinaryProtection (g : Global) : Bool :=
  enforced g && g.protection.any (fun b => b.checks.all (· == "gate"))

def ordinaryRest (g : Global) (p : Pull) (r : Reads) (mark : Land.Mark) : Bool :=
  r.comments.isSome && r.reviewComments.isSome && r.reviews.isSome &&
    (activity p r).isSome && r.files.isSome && rest g p r &&
    !(r.comments.getD []).any (fun c => mark.said < 2 * c.id && Speech.typed (ctx g p r) c) &&
    !spokeInReview g r [.ownerLand mark]

def ordinaryControls (g : Global) (p : Pull) (r : Reads) (mark : Land.Mark)
    (ci : Gate) (current replay : Bool) : Option ReviewHold :=
  if !ordinaryProtection g then some .protections
  else if ci == .failure then some .ciFailed
  else if ci == .cancelled then some .ciCancelled
  else if ci == .skipped then some .ciSkipped
  else if ci != .success then some .ci
  else if !updatable g p || !ordinaryRest g p r mark || !(current || replay) then some .controls
  else none

def splitLines (s : String) : List String := (s.splitOn "\n").filter (!·.isEmpty)

def git (args : Array String) (env : Array (String × Option String) := #[]) :
    IO (UInt32 × String) := do
  flushParentStdoutBeforeChild
  let child ← IO.Process.spawn {
    cmd := "git", args := (ContentId.gitConfig.foldl (fun a c => a ++ #["-c", c]) #["--no-pager"]) ++ args
    env := ContentId.gitEnv ++ env, stdin := .null, stdout := .piped, stderr := .null }
  let out ← child.stdout.readToEnd
  let code ← child.wait
  return (code, out)

def has (sha : Sha) : IO Bool := return (← git #["cat-file", "-e", sha ++ "^{commit}"]).1 == 0

def ensure (sha : Sha) : IO Bool := do
  unless isSha sha.toList do return false
  if ← has sha then return true
  let _ ← git #["fetch", "--no-tags", "--quiet", "origin", sha]
  has sha

def contentId (main sha : Sha) : IO (Option String) := do
  unless ← ensure sha do return none
  try
    match ← (ContentId.compute main sha).run with
    | .ok r => return some r.id
    | .error _ => return none
  catch _ => return none

def gitIn (args : Array String) (env : Array (String × Option String)) (input : ByteArray) :
    IO (UInt32 × String) := do
  flushParentStdoutBeforeChild
  let child ← do
    let (stdin, child) ← (← IO.Process.spawn {
      cmd := "git", args := (ContentId.gitConfig.foldl (fun a c => a ++ #["-c", c]) #["--no-pager"]) ++ args
      env := ContentId.gitEnv ++ env, stdin := .piped, stdout := .piped, stderr := .null }).takeStdin
    stdin.write input
    stdin.flush
    pure child
  let out ← child.stdout.readToEnd
  let code ← child.wait
  return (code, out)

structure Ident where
  name : String
  email : String
  date : String

def digits (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

def identOf? (key line : String) : Option Ident :=
  match line.splitOn "> " with
  | [who, date] =>
    match who.splitOn " <", date.splitOn " " with
    | [keyName, email], [secs, zone] =>
      let k := (key ++ " ").toList
      let name := if keyName == key then some ""
        else if k.isPrefixOf keyName.toList then some (String.ofList (keyName.toList.drop k.length))
        else none
      let zoneOk := zone.length == 5 && (zone.startsWith "+" || zone.startsWith "-") &&
        digits (String.ofList (zone.toList.drop 1))
      if digits secs && zoneOk then name.map fun n => ⟨n, email, s!"{secs} {zone}"⟩ else none
    | _, _ => none
  | _ => none

structure Commit where
  author : Ident
  committer : Ident
  message : ByteArray

def splitAtBlank (b : ByteArray) : Option (ByteArray × ByteArray) := Id.run do
  for i in [0:b.size - 1] do
    if b.get! i == 10 && b.get! (i + 1) == 10 then
      return some (b.extract 0 i, b.extract (i + 2) b.size)
  return none

def utf8CommitOf (sha : Sha) : IO (Option Commit) := do
  let .ok raw ← (ContentId.git #["cat-file", "commit", sha]).run | return none
  let some (head, message) := splitAtBlank raw | return none
  let some text := String.fromUTF8? head | return none
  let ls := text.splitOn "\n"
  let line (k : String) := ls.find? (·.startsWith (k ++ " "))
  if let some e := line "encoding" then
    unless ["encoding utf-8", "encoding utf8"].contains e.toLower do return none
  let some author := (line "author").bind (identOf? "author") | return none
  let some committer := (line "committer").bind (identOf? "committer") | return none
  return some ⟨author, committer, message⟩

def updaterIdentity : String × String := ("mitos-pr-updater", "mitos-pr-updater@users.noreply.github.com")

def replayEnv (author : Ident) (onto : String) : Array (String × Option String) :=
  #[("GIT_AUTHOR_NAME", some author.name), ("GIT_AUTHOR_EMAIL", some author.email),
    ("GIT_AUTHOR_DATE", some s!"@{author.date}"), ("GIT_COMMITTER_NAME", some updaterIdentity.1),
    ("GIT_COMMITTER_EMAIL", some updaterIdentity.2), ("GIT_COMMITTER_DATE", some s!"@{onto}")]

def singleParent? (line : String) : Option (Sha × Sha) :=
  match line.splitOn " " with
  | [commit, parent] => some (commit, parent)
  | _ => none

def baseOf (main head : Sha) (objects : Option System.FilePath := none) : IO Base := do
  unless ← (if objects.isSome then has head else ensure head) do return .unread
  let env := ContentId.objectEnv objects ++ match objects with
    | none => #[]
    | some odb => #[("GIT_DIR", some (odb / "..").toString), ("GIT_WORK_TREE", none),
        ("GIT_CONFIG_NOSYSTEM", some "1"), ("GIT_CONFIG_GLOBAL", some "/dev/null")]
  let git := fun args => SnapshotCli.git args env
  match (← git #["merge-base", "--is-ancestor", head, main]).1 with
  | 0 => return .mergedMain
  | 1 => pure ()
  | _ => return .unread
  match (← git #["merge-base", "--is-ancestor", main, head]).1 with
  | 0 => return .current
  | 1 => pure ()
  | _ => return .unread
  let (c, out) ← git #["merge-base", "--all", main, head]
  let [mb] := splitLines out | return .unread
  unless c == 0 do return .unread
  let (c, out) ← git #["rev-list", "--reverse", "--topo-order", "--parents", s!"{mb}..{head}"]
  unless c == 0 do return .unread
  let some onto ← utf8CommitOf main | return .unread
  let mut cur := main
  for l in splitLines out do
    let some (commit, parent) := singleParent? l | return .unread
    let (c, out) ← git #["merge-tree", "--write-tree", s!"--merge-base={parent}", cur, commit]
    if c == 1 then return .conflict
    let some tree := (splitLines out).head? | return .unread
    unless c == 0 do return .unread
    let some picked ← utf8CommitOf commit | return .unread
    let (c, out) ← gitIn #["commit-tree", "--no-gpg-sign", tree, "-p", cur]
      (env ++ replayEnv picked.author onto.committer.date) picked.message
    let r := trim out
    unless c == 0 && isSha r.toList do return .unread
    cur := r
  return .clean cur

private def kind (k : String) (fields : List (String × Json) := []) : Json :=
  Json.mkObj (("kind", Json.str k) :: fields)

private def n (x : Nat) : Json := Lean.toJson x

def teamJson (t : Teammate) : Json := Json.mkObj [("provider", .str t.provider), ("name", .str t.name)]

def baseJson : Base → Json
  | .current => kind "current"
  | .clean r => kind "clean" [("replay", .str r)]
  | .conflict => kind "conflict"
  | .mergedMain => kind "mergedMain"
  | .unread => kind "unread"

def gateName : Gate → String
  | .success => "success" | .failure => "failure" | .cancelled => "cancelled"
  | .skipped => "skipped" | .pending => "pending" | .missing => "missing"

def resultName : Result → String
  | .pass => "pass" | .fail => "fail" | .hold => "hold" | .wordingOnly => "wordingOnly"

def wordJson : Word → Json
  | .ownerLand m =>
    kind "ownerLand" [("said", n m.said), ("about", .str m.about), ("approves", .bool m.approves)]
  | .ownerHold s => kind "ownerHold" [("said", n s)]
  | .ownerSpoke s => kind "ownerSpoke" [("said", n s)]
  | .agentLand t m => kind "agentLand" [("who", teamJson t), ("said", n m.said), ("about", .str m.about)]

def verdictJson (v : Verdict) : Json :=
  Json.mkObj [("said", n v.said), ("head", .str v.head), ("judge", teamJson v.judge),
    ("model", .str v.model), ("result", .str (resultName v.result))]

def authorModelJson : ModelIdentity.AuthorModel → Json
  | .reported actual => .str actual
  | .absent => .null

theorem reportedAuthorModelJson (actual : String) :
    authorModelJson (.reported actual) = .str actual := rfl

open Lean in
#eval show CoreM Unit from do
  for a in ← collectAxioms ``reportedAuthorModelJson do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "reportedAuthorModelJson depends on the axiom {a}"

private def localGit (args : Array String) : IO (UInt32 × String) :=
  git (#["--no-lazy-fetch", "--no-replace-objects"] ++ args)

private def localCommits (shas : List Sha) : IO Bool := do
  let settings := "^remote[.].*[.]promisor$|^extensions[.]partialclone$"
  unless (← localGit #["config", "--get-regexp", settings]).1 == 1 do return false
  for sha in shas.eraseDups do
    unless isSha sha.toList && (← localGit #["cat-file", "-e", sha ++ "^{commit}"]).1 == 0 do return false
  return true

private def sameReviewContent (oldBase oldHead base target : Sha) (objects : Option System.FilePath) :
    IO Bool := do
  let .ok checked ← (ContentId.compute base oldHead).run | return false
  if oldBase != base then
    let .ok original ← (ContentId.compute oldBase oldHead).run | return false
    unless original.id == checked.id do return false
  let .ok current ← (ContentId.compute base target objects).run | return false
  return checked.id == current.id

def prospectiveReplay (main head : Sha) (originalBase : Option Sha := none) : IO Bool := do
  let oldBase := originalBase.getD main
  unless ← localCommits [oldBase, main, head] do return false
  if originalBase.isSome then
    unless (← localGit #["merge-base", "--is-ancestor", oldBase, main]).1 == 0 &&
        (← localGit #["merge-base", "--is-ancestor", oldBase, head]).1 == 0 do return false
  let (code, location) ← localGit #["rev-parse", "--path-format=absolute", "--git-path", "objects"]
  let [path] := (location.dropEnd 1).toString.splitOn "\n" | return false
  unless code == 0 && location.endsWith "\n" && path.startsWith "/" && !path.contains '\r' do return false
  IO.FS.withTempDir fun scratch => do
    let setup ← git #["--git-dir=" ++ scratch.toString, "init", "--bare", "--template=", "--quiet"]
      #[("GIT_CONFIG_NOSYSTEM", some "1"), ("GIT_CONFIG_GLOBAL", some "/dev/null"), ("GIT_WORK_TREE", none)]
    unless setup.1 == 0 do return false
    let objects := scratch / "objects"
    IO.FS.writeFile (objects / "info" / "alternates") (path ++ "\n")
    let .clean replay ← baseOf main head (some objects) | return false
    sameReviewContent oldBase head main replay (some objects)

private def carryReview (dir : System.FilePath) (pr : Nat) (oldBase oldHead base head : Sha) : IO Bool := do
  if oldHead == head then
    if oldBase == base then return true
    return ← prospectiveReplay base head (some oldBase)
  unless ← localCommits [oldBase, oldHead, base, head] do return false
  unless (← localGit #["merge-base", "--is-ancestor", oldBase, base]).1 == 0 do return false
  let some pushes := (← load dir s!"activity-{pr}").bind activityOf | return false
  unless pushesOk head pushes && Carry.walk oldHead head pushes do return false
  sameReviewContent oldBase oldHead base head none

def ordinaryAdmission (authority : ReviewAdmission.Authority) (dir : System.FilePath) (repo : String)
    (p : Pull) (main reportedBase : Sha) : IO (Except ReviewHold (ReviewAdmission.Pin ⟨repo, p.number⟩)) := do
  let some j ← load dir s!"review-observed-{p.number}" | return .error .history
  unless nat "v" j == some 1 && nat "pr" j == some p.number && str "repo" j == some repo &&
      str "head" j == some p.head && str "base" j == some main &&
      str "reported_base" j == some reportedBase do return .error .history
  let some id := (nat "bot_id" j).filter (0 < ·) | return .error .history
  let ownerJ := field "owner" j
  let owner := ownerJ.bind (ownerStop ⟨repo, p.number⟩ p.head)
  let earlier := str "archive_retention" j
  let old ← match owner, ownerJ with
    | some _, some original => archivedLegacy repo p.number id original
    | _, _ => pure none
  let archived := if owner.isSome then ownerJ.bind (str "receipt_retention") else none
  let current ← match field "evidence" j with
    | some evidence => do
      let result ← (ReviewCli.fold repo p.number id evidence).run
      pure (result.toOption.filter (fun f => f.heads[0]? == some p.head))
    | none => pure none
  let floor := current.bind (ReviewAdmission.retained ·)
  if floor == some .standingFail || old == some .standingFail || archived == some "fail" ||
      earlier == some "fail" then return .error .fail
  if owner == some .ownerHold then return .error .ownerHold
  if floor == some .standingHold || old == some .standingHold || archived == some "hold" ||
      earlier == some "hold" then return .error .hold
  let some folded := current | return .error .history
  if earlier != some "matched" || floor.isSome || old.isSome ||
      (owner.isSome && archived != some "matched") then return .error .history
  unless folded.unreceipted.isEmpty do return .error .pendingReceipt
  let coords : OwnerReview.Pull := ⟨repo, p.number⟩
  let some raw := ownerJ | return .error .ownerCapture
  let some (action, observedHead) := ownerAction coords raw | return .error .ownerCapture
  let some facts ← authority.originals coords | return .error (owner.getD .ownerCapture)
  let some opening := (field "opening" j).bind (Lean.fromJson? (α := ReviewAdmission.Opening) · |>.toOption)
    | return .error .history
  let .ok archive := Lean.fromJson? (α := ReviewAdmission.Archive) raw | return .error .ownerCapture
  let some pubs := (field "publications" j).bind (Lean.fromJson? (α := List ReviewAdmission.PublicationArchive) · |>.toOption)
    | return .error .reviewUnavailable
  let some base := fullHead main | return .error .history
  let some tip := fullHead p.head | return .error .history
  let original : ReviewAdmission.OriginalOwner coords := ⟨archive, action, observedHead⟩
  match ReviewAdmission.bindOriginals authority.cutover facts opening original pubs id folded with
  | .error reason => return .error (holdReason reason)
  | .ok (binding, published) =>
    unless archivedPrior facts.atOwner action.commentId.val observedHead.val raw do return .error .creationHistory
    unless ← carryReview dir p.number facts.atCreation.base.val binding.head.val main p.head do return .error .staleHead
    match ReviewAdmission.recheck binding facts.atCreation.base tip (some action) (some folded) (some facts.current)
        (some (ReviewAdmission.lineageStanding facts.predecessors)) with
    | .error why => return .error (holdReason why)
    | .ok _ => return .ok (← ReviewAdmission.makePin facts binding published base tip)

def obsJson (o : Obs) : Json :=
  Json.mkObj <|
    [("pr", n o.pr), ("updatable", .bool o.updatable), ("enforced", .bool o.enforced),
     ("head", .str o.head),
     ("pushes", .arr (o.pushes.map fun p => Json.mkObj
        [("byUpdater", .bool p.byUpdater), ("before", .str p.before), ("after", .str p.after)]).toArray),
     ("ids", .arr (o.ids.map fun (s, i) => Json.mkObj [("sha", .str s), ("id", .str i)]).toArray),
     ("base", baseJson o.base), ("gate", .str (gateName o.gate)),
     ("verdicts", .arr (o.verdicts.map verdictJson).toArray),
     ("delegates", .arr (o.delegates.map teamJson).toArray),
     ("words", .arr (o.words.map wordJson).toArray), ("rest", .bool o.rest)] ++
    (o.paths.map fun ps => [("paths", Json.arr (ps.map Json.str).toArray)]).getD [] ++
    (o.author.map fun a => [("author", Json.mkObj [("who", teamJson a.who), ("model", authorModelJson a.model)])]).getD []

def unread (g : Global) (p : Pull) (r : Reads) : List String :=
  (unreadOf g p r).map (·.name) ++ if g.provenance.isNone then ["provenance"] else []

def noteJson (pr : Nat) (x : Note) : Json :=
  Json.mkObj <|
    [("pr", n pr), ("unread", .arr (x.unread.map fun u => Json.str u.name).toArray),
     ("unmet", .arr (x.unmet.map fun u => Json.str u.name).toArray),
     ("ownerMayDecide", .bool x.ownerMayDecide)] ++
    (x.ownerWord.map fun w => [("ownerWord", Json.str (ownerWordName w))]).getD []

private def stop (m : String) : IO UInt32 := do
  IO.eprintln (ciLine s!"snapshot: {m}")
  return 1

def run (dir : System.FilePath) (authority : ReviewAdmission.Authority := ReviewAdmission.unavailable)
    (requireQueueGit := false) : IO UInt32 := do
  let some repoJ ← load dir "repo" | stop "the repository read is missing or not JSON"
  let some repo := str "full_name" repoJ | stop "the repository read has no full_name"
  let some owner := (field "owner" repoJ).bind (str "login") | stop "the repository read has no owner"
  let some openJ ← load dir "open" | stop "the list of open pull requests is missing or not JSON"
  let some pulls := (pages openJ).bind (·.mapM pull)
    | stop "the list of open pull requests is not of its route's shape"
  let some mainJ ← load dir "main" | stop "the read of main is missing or not JSON"
  let some main := ((field "commit" mainJ).bind (str "sha")).filter (isSha ·.toList)
    | stop "the read of main has no commit"
  unless (← ensure main) do
    return (← stop s!"main's commit {main} is not in this clone and could not be fetched")
  let mut protectedReads := #[]
  let mut protectedByLabel := #[]
  let mut reads := #[]
  let mut ordinary := #[]
  let mut gateRuns := #[]
  for p in pulls.mergeSort (fun a b => a.number ≤ b.number) do
    let k := toString p.number
    let route ← reviewRoute dir repo p.number p.head main
    let (p, route) ← match route with
      | .legacy _ labels _ => pure ({ p with labels }, route)
      | .ordinary .. => do
        let some current ← reviewedPull dir p | pure (p, ReviewRoute.unavailable)
        pure (current, route)
      | _ => pure (p, route)
    let reviews := (← load dir s!"reviews-{k}").bind reviewsOf
    let reviewComments := (← load dir s!"review-comments-{k}").bind reviewCommentsOf
    let checksJ ← load dir s!"checks-{k}"
    let checks := checksJ.bind checksOf
    let r : Reads :=
      { comments := (← load dir s!"comments-{k}").bind commentsOf,
        reviewComments := do submittedPosts (← reviews) (← reviewComments),
        reviews,
        activity := (← load dir s!"activity-{k}").bind activityOf,
        files := match route with
          | .legacy paths .. | .ordinary paths _ => some paths
          | .unavailable => none,
        checks }
    if let some y ← readGateRun dir repo k p.head checksJ checks then
      gateRuns := gateRuns.push (p.number, y)
    let (hold, mark) ← match route with
      | .legacy paths labels _ => do
        if requiresRouteLabel paths labels then
          protectedByLabel := protectedByLabel.push (n p.number)
        protectedReads := protectedReads.push (p, r, openerOf owner p.number (← load dir s!"opener-{k}"))
        pure (none, none)
      | .unavailable => pure (some ReviewHold.route, none)
      | .ordinary _ reportedBase => do
        match ← ordinaryAdmission authority dir repo p main reportedBase with
        | .error why => pure (some why, none)
        | .ok pin =>
          ordinary := ordinary.push pin.json
          let mark : Land.Mark := ⟨2 * pin.frozen.ownerComment.val, pin.frozen.head.val, false⟩
          pure (none, some (mark, pin.handoff.reviewedBase))
    reads := reads.push (p, r, hold, mark)
  let issue ← if protectedReads.isEmpty then pure none
    else do pure ((← load dir "provenance-issue").bind (provenanceIssueOf owner))
  let resolved := (issue.bind fun body => (Provenance.decode repo body).toOption).map
    (provenanceOf owner · protectedReads.toList)
  let g : Global :=
    { repo, owner, protection := (← load dir "protection").bind protectionOf,
      stacked := (← load dir "stacks").bind stacksOf,
      issueRead := issue.isSome, provenance := resolved.map (·.1), gateRuns := gateRuns.toList }
  let mut out : Array Json := #[]
  let mut notes : Array Json := #[]
  for (p, r, hold, mark) in reads do
    let k := toString p.number
    let cs := r.checks.getD []
    match newest (cs.filter (isGate p.head)) with
    | some c =>
      if c.status == "completed" && (c.conclusion == "cancelled" || c.conclusion == "failure") then
        let y := g.gateRun p.number
        let why := if y.isNone then ", since its run was not read" else ""
        let kind := if c.conclusion == "cancelled" then "cancelled" else "failed"
        IO.eprintln (ciLine
          s!"snapshot: #{k}: the {kind} gate is read from its run as {gateName (gateRead p.head cs y)}{why}")
    | none => pure ()
    if let some why := hold then
      let src := sourceObs g p r ⟨[], .unread⟩
      out := out.push (obsJson {src with rest := false, words := []})
      let unread := (unreadOf g p r).erase .provenanceIssue
      notes := notes.push (noteJson p.number ⟨unread, [.review why], false, none⟩)
      IO.eprintln (ciLine s!"snapshot: #{k} holds: {why.name}")
      continue
    let base ← baseOf main p.head
    if requireQueueGit && base == .unread then return ← stop s!"#{k}: base or replay unavailable"
    if let some (mark, reviewedBase) := mark then
      let mut ids := []
      for s in ([p.head, mark.about] ++ (match base with | .clean replay => [replay] | _ => [])).eraseDups do
        if let some i ← contentId main s then ids := (s, i) :: ids
        else if requireQueueGit then return ← stop s!"#{k}: no content id for {s}"
      let src := sourceObs g p r ⟨ids, base⟩
      let replay := match base with | .clean target => src.keeps target | _ => false
      let ci ← ordinaryCi dir repo p main (ordinaryReplayBase replay p.head mark.about reviewedBase)
      let enforced := ordinaryProtection g
      let o := {src with
        words := [.ownerLand mark]
        delegates := []
        enforced := enforced
        gate := ci
        rest := ordinaryRest g p r mark}
      out := out.push (obsJson o)
      let failed := (ordinaryControls g p r mark ci (base == .current) replay).toList.map Unmet.review
      notes := notes.push (noteJson p.number ⟨(unreadOf g p r).erase .provenanceIssue, failed, false, some .stands⟩)
      continue
    let authorHeads := ((provenanceFact g p.number).map fun f => [f.author.head]).getD []
    let shas := (contentIdCommits (obs g p r ⟨[], base⟩) ++ authorHeads).eraseDups
    let mut ids := #[]
    for s in shas do
      match ← contentId main s with
      | some i => ids := ids.push (s, i)
      | none =>
        if requireQueueGit then return ← stop s!"#{k}: no content id for {s}"
        IO.eprintln (ciLine s!"snapshot: #{k}: no content id for {s}")
    let missing := unread g p r
    unless missing.isEmpty do
      IO.eprintln (ciLine s!"snapshot: #{k} holds: unread {", ".intercalate missing}")
    match (resolved.map (·.2)).bind (·.lookup p.number) with
    | some w => IO.eprintln (ciLine s!"snapshot: #{k} holds: provenance {w.name}")
    | none =>
      unless (provenanceFact g p.number).any (fun f => Provenance.admitted (sourceObs g p r ⟨ids.toList, base⟩) f p.labels) do
        IO.eprintln (ciLine s!"snapshot: #{k} holds: provenance admission incomplete")
    let protectedObs := obs g p r ⟨ids.toList, base⟩
    let words := Land.protectedWordsAfter authority.cutover (r.comments.getD []) protectedObs.words
    out := out.push (obsJson {protectedObs with words})
    notes := notes.push (noteJson p.number (note g p r ⟨ids.toList, base⟩))
  let snapshot := [("prs", Json.arr out), ("main", .str main), ("notes", Json.arr notes)]
  let snapshot := snapshot ++ if protectedByLabel.isEmpty then [] else [("protectedByLabel", Json.arr protectedByLabel)]
  IO.println (Json.mkObj (snapshot ++ if ordinary.isEmpty then [] else [("ordinary", Json.arr ordinary)])).compress
  return 0

def cli (args : List String) (usage : String)
    (authority : ReviewAdmission.Authority := ReviewAdmission.unavailable) : IO UInt32 := do
  let strict := args.head? == some "--require-queue-git"
  match (if strict then args.drop 1 else args) with
  | [dir] =>
    try run dir authority strict
    catch e => stop s!"stopped on an I/O error: {e}"
  | _ =>
    IO.eprintln "snapshot takes [--require-queue-git] and the folder that gate/snapshot-fetch.sh wrote"
    IO.eprintln usage
    return 2

end MitosGate.SnapshotCli
