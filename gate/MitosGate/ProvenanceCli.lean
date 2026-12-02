import MitosGate.Provenance.Decode
import MitosGate.SnapshotCli

namespace MitosGate.ProvenanceCli

open Lean (Json)
open Land (Sha Obs)
open SnapshotCli (load field str arr)

private def read (dir : System.FilePath) (name : String) : IO (Option Json) := do
  if ← (dir / (name ++ ".failed")).pathExists then return none
  load dir name

private def protectedRecords (dir : System.FilePath) (repo owner : String) :
    IO (Option (List Provenance.PullRecord)) := do
  let some issue ← read dir "dash" | return none
  let some body := SnapshotCli.provenanceIssueOf owner issue | return none
  return (Provenance.decode repo body).toOption

private def value (head : Sha) (candidate eligible : Bool) (reason : String) : Json :=
  Json.mkObj [("head", .str head), ("candidate", .bool candidate), ("eligible", .bool eligible),
    ("reason", .str reason)]

private def observation (p : Snapshot.Pull) (paths : List String) (pushes : List Carry.Push)
    (ids : List (Sha × String)) : Obs :=
  { pr := p.number, updatable := false, enforced := false, head := p.head,
    pushes := pushes.map Snapshot.toLand, ids, paths := some paths, base := .unread,
    gate := .missing, author := none, verdicts := [], delegates := [],
    words := [], rest := true }

private def localId (main head : Sha) : IO (Option String) := do
  unless ← SnapshotCli.has head do return none
  try
    match ← (ContentId.compute main head).run with
    | .ok r => return some r.id
    | .error _ => return none
  catch _ => return none

private def finalValue (dir : System.FilePath) (owner : String) (main : Sha) (p : Snapshot.Pull)
    (paths : List String) (e : Provenance.PullRecord) : IO Json := do
  let some activityJ ← read dir s!"activity-{p.number}"
    | return value p.head true false "input-unavailable"
  let some pushes := (SnapshotCli.activityOf activityJ).filter (Snapshot.pushesOk p.head)
    | return value p.head true false "input-unavailable"
  let opener := SnapshotCli.openerOf owner p.number (← read dir s!"opener-{p.number}")
  let comments ← match opener with
    | .app slug =>
      if slug == Apps.claude then pure (some [])
      else pure ((← read dir s!"thread-ic-{p.number}").bind SnapshotCli.commentsOf)
    | _ => pure (some [])
  let some comments := comments | return value p.head true false "input-unavailable"
  let f ← match Provenance.Outside.resolve ⟨owner, opener, comments, pushes⟩ e with
    | .ok f => pure f
    | .error w => return value p.head true false w.name
  let heads := (p.head :: f.author.head :: f.verdicts.map (·.head)).eraseDups
  let mut ids := []
  for head in heads do
    let some id ← localId main head
      | return value p.head true false "local-content-unavailable"
    ids := (head, id) :: ids
  let eligible := Provenance.admitted (observation p paths pushes ids) f p.labels
  return value p.head true eligible (if eligible then "provenance-ready" else "provenance-incomplete")

private def run (dir : System.FilePath) (repo owner : String) (main : Sha)
    (candidates : Bool) : IO UInt32 := do
  let some all := (← read dir "open").bind arr | return 1
  unless all.length ≤ 11 && Speech.isSha main.toList do return 1
  let mut out := []
  let mut facts : Option (Option (List Provenance.PullRecord)) := none
  for raw in all.take 10 do
    let headRepo := (field "head" raw).bind (field "repo") >>= str "full_name"
    unless SnapshotCli.login "user" raw == some owner || headRepo == some repo do continue
    let some p := SnapshotCli.pull raw | return 1
    let key := toString p.number
    if out.any (fun row : String × Json => row.1 == key) then return 1
    let route ← SnapshotCli.reviewRoute dir repo p.number p.head main
    let v ← match route with
      | .ordinary .. => do
        let why ← SnapshotCli.reviewHold dir repo p main
        pure (value p.head false false why.name)
      | .unavailable => pure (value p.head false false Snapshot.ReviewHold.route.name)
      | .legacy paths labels count => do
        if SnapshotCli.login "user" raw != some owner then
          pure (value p.head false false "source-pending")
        else
          if facts.isNone then facts := some (← protectedRecords dir repo owner)
          match facts.join with
          | none => pure (value p.head false false "source-unavailable")
          | some records =>
            match records.find? (·.number == p.number) with
            | none => pure (value p.head false false "source-pending")
            | some entry =>
              if entry.verdicts.isEmpty then pure (value p.head false false "source-pending")
              else if candidates then pure (value p.head true false "source-pending")
              else if 100 ≤ count then pure (value p.head true false "input-unavailable")
              else if !(← SnapshotCli.has main) then pure (value p.head true false "local-content-unavailable")
              else finalValue dir owner main { p with labels } paths entry
    out := (key, v) :: out
  IO.println (Json.mkObj out.reverse).compress
  return 0

def cli (args : List String) (usage : String) : IO UInt32 := do
  match args with
  | ["candidates", dir, repo, owner, main] => run dir repo owner main true
  | ["candidates", dir, repo, owner] =>
    let some j ← read dir "main" | return 1
    let some main := (field "commit" j).bind (str "sha") | return 1
    run dir repo owner main true
  | ["hook", dir, repo, owner, main] => run dir repo owner main false
  | ["render", repo, file] =>
    let payload := (← IO.FS.readFile file).trimAscii.toString
    let .ok j := Json.parse payload | do
      IO.eprintln "provenance: malformed JSON"
      return 1
    unless payload == j.compress do
      IO.eprintln "provenance: expected canonical payload bytes"
      return 1
    let .ok body := Provenance.render repo j | do
      IO.eprintln "provenance: source payload refused"
      return 1
    IO.println body
    return 0
  | _ => IO.eprintln usage; return 2

end MitosGate.ProvenanceCli
