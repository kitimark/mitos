import MitosGate.Ledger.Witness
import MitosGate.SpeechCli

namespace MitosGate.LedgerCli

open Lean (Json toJson)
open Ledger

private def field (j : Json) (k : String) := j.getObjVal? k
private def string (j : Json) (k : String) := j.getObjValAs? String k
private def nat (j : Json) (k : String) := j.getObjValAs? Nat k

private def posted (event : Json) (pushes : List Carry.Push) : Except String Posted := do
  unless (← string event "action") == "created" do throw "expected created comment"
  let repo ← field event "repository"
  let owner ← field repo "owner"
  let issue ← field event "issue"
  let pr ← nat issue "number"
  let _ ← (← field issue "pull_request").getObj?
  let j ← field event "comment"
  let c ← SpeechCli.comment j
  let repository ← string repo "full_name"
  unless (← string j "issue_url") == s!"https://api.github.com/repos/{repository}/issues/{pr}" do
    throw "comment does not belong to the pull"
  return ⟨repository, ← string owner "login", ← nat owner "id", pr,
    ← nat (← field j "user") "id", c, pushes⟩

private def recordIntent (p : Posted) : Bool :=
  let c := p.comment
  let scan := Speech.scan (Speech.unbom c.body.toList)
  if c.slug == none then
    (ownerLine? p).isSome
  else
    (c.slug == some Apps.claude || c.slug.any (fun s => (Apps.find? s).isSome)) &&
      scan.protocol.any fun (_, body) =>
        match (Speech.fields? (Speech.joinLines body)).bind (fun kv => Speech.get kv "kind") with
        | some (.str k) => ["author", "verdict"].contains (String.ofList k)
        | _ => true

private def publication (shadow : Bool) (p : Posted) : Option StatusWrite := do
  let w ← witness p
  guard (shadow || !w.context.startsWith "mitos/review/")
  return w

private def witnessEvent (shadow : Bool) (event : Json) (pushes : List Carry.Push) (sweep : Bool) : Except String Json := do
  let p ← posted event pushes
  if sweep then
    unless p.userId > 0 && !p.comment.login.isEmpty && p.comment.slug.all (!·.isEmpty) &&
        ((p.comment.login == p.owner) == (p.userId == p.ownerId)) do throw "invalid posting identity"
    unless authorizedSource p p.comment.slug do return .null
    if let some word := ownerLine? p then
      unless !pushes.isEmpty && (Speech.stamps pushes).isSome do throw "unread owner-word history"
      match word with
      | .hold | .land [] =>
        unless (Speech.headAt pushes p.comment.created).isSome do throw "unresolved historical head"
      | .land (_ :: _) => pure ()
  match publication shadow p with
  | some w => return toJson w
  | none =>
    if !recordIntent p then return .null
    if sweep then return .str "refused-record"
    throw "record or owner word refused"

private def render (shadow : Bool) (pr : Nat) (app : String) (record : Json) : Except String String := do
  let body := "~~~mitos-protocol\n" ++ record.compress ++ "\n~~~"
  let c : Speech.Comment := ⟨1, "owner", some app, 1, 1, body⟩
  let p : Posted := ⟨"owner/repo", "owner", 1, pr, 1, c, []⟩
  unless (publication shadow p).isSome do throw "invalid record"
  return body

private def readRow (repo : String) (botId : Nat) (j : Json) : Except String Reading := do
  let creator ← field j "creator"
  let login ← string creator "login"
  let id ← nat creator "id"
  if login != Carry.updater || id != botId then return .foreign
  let address ← string j "url"
  let base := s!"https://api.github.com/repos/{repo}/statuses/"
  unless address.startsWith base do throw "wrong repository"
  let rowId ← nat j "id"
  unless 0 < rowId do throw "invalid status id"
  let w : StatusWrite := ⟨(address.drop base.length).toString, ← string j "context",
    ← string j "description", ← string j "state", ← string j "target_url"⟩
  return read repo botId ⟨w, rowId, login, id⟩

private def identity (head provider actor : String) (model : Option String) : List (String × Json) :=
  [("head", toJson head), ("provider", toJson provider), ("actor", toJson actor),
    ("actualModel", toJson model), ("requestedModel", .null)]

private def folded (shadow : Bool) (pr : Nat) (repo : String) (botId : Nat) (rows : Array Json) : Except String Json := do
  unless pr > 0 && botId > 0 && rows.size ≤ 10000 do throw "invalid id or row count"
  let mut facts : List Fact := []
  for j in rows do
    match ← readRow repo botId j with
    | .foreign => continue
    | .malformed => throw "malformed witness status"
    | .fact f =>
      if !shadow then
        if f.claim matches .review .. then throw "review needs the shadow reader"
        if f.pr != pr then continue
      match facts.find? (·.said == f.said) with
      | some previous => unless previous == f do throw "inconsistent rows for one comment"
      | none => facts := f :: facts
  let mut author := []
  let mut verdicts := #[]
  let mut publications := #[]
  let mut legacyWitnesses := #[]
  for f in facts.mergeSort (fun a b => a.said ≤ b.said) do
    if f.pr != pr then continue
    if shadow then
      unless f.claim matches .review .. do
        legacyWitnesses := legacyWitnesses.push (toJson #[toJson f.said, toJson (f.write repo)])
    match f.claim with
    | .review app reviewer digest result =>
      let some provider := reviewProvider app | throw "unknown publisher"
      publications := publications.push (Json.mkObj [
        ("repository", toJson repo), ("pr", toJson pr), ("head", toJson f.head),
        ("comment", toJson f.said), ("app", toJson app), ("publisherProvider", toJson provider),
        ("reviewer", toJson reviewer), ("evidence", toJson digest), ("result", toJson result)])
    | .word _ => continue
    | .author app actor model =>
      let provider := ((Apps.find? app).map Apps.App.provider).getD Apps.claude
      author := [("author", Json.mkObj (identity f.head provider actor model))]
    | .verdict actor model effort result =>
      verdicts := verdicts.push (Json.mkObj (identity f.head Apps.claude actor (some model) ++
        [("effort", toJson effort), ("result", toJson result), ("order", toJson f.said),
         ("evidence", toJson (target repo pr f.said))]))
  let legacy := Json.mkObj ([("number", toJson pr), ("verdicts", Json.arr verdicts)] ++ author)
  if shadow then
    return Json.mkObj [("legacy", legacy), ("legacyWitnesses", Json.arr legacyWitnesses),
      ("publications", Json.arr publications)]
  return legacy

private def command (args : List String) (j : Json) (pushes : List Carry.Push) : Except String String := do
  match args with
  | ["needs-history", _] => return toString (ownerLine? (← posted j [])).isSome
  | ["witness", "--sweep", _] => return (← witnessEvent false j pushes true).compress
  | ["check-write", repo, pr, said, _] =>
    let w : StatusWrite ← Lean.fromJson? j
    let some f := decode repo w | throw "invalid witness output"
    if f.claim matches .review .. then throw "review shadow only"
    unless j == toJson w && toString f.pr == pr && toString f.said == said do
      throw "wrong witness coordinates"
    return "true"
  | [mode, _] =>
    unless mode == "witness" || mode == "shadow-witness" do throw "unknown record command"
    return (← witnessEvent (mode == "shadow-witness") j pushes false).compress
  | [mode, pr, app, _] =>
    unless mode == "render" || mode == "shadow-render" do throw "unknown record command"
    let some n := pr.toNat? | throw "invalid pull number"
    render (mode == "shadow-render") n app j
  | [mode, pr, repo, bot, _] =>
    unless mode == "fold" || mode == "shadow-fold" do throw "unknown record command"
    let some n := pr.toNat? | throw "invalid pull number"
    let some botId := bot.toNat? | throw "invalid witness id"
    return (← folded (mode == "shadow-fold") n repo botId (← j.getArr?)).compress
  | _ => throw "expected witness [--sweep] FILE, check-write REPO PR ID FILE, shadow-witness FILE, (shadow-)render PR APP FILE, or (shadow-)fold PR REPO BOT_ID FILE"

def cli (args : List String) : IO UInt32 := do
  let some path := args.getLast? | IO.eprintln "record needs a file"; return 2
  let mut pushes := []
  if args.head? == some "witness" || args.head? == some "shadow-witness" then
    if let some file ← IO.getEnv "RECORD_PUSHES" then
      match SpeechCli.parsePushes (← IO.FS.readFile file) with
      | .ok ps => pushes := ps
      | .error _ => IO.eprintln "record: invalid push history"; return 1
  let raw ← IO.FS.readFile path
  if raw.utf8ByteSize > 16777216 then IO.eprintln "record: input exceeds bound"; return 1
  match (Json.parse raw).toOption with
  | none => IO.eprintln "record: invalid JSON"; return 1
  | some j =>
    match command args j pushes with
    | .ok out => IO.println out; return 0
    | .error _ => IO.eprintln "record: input refused"; return 1

end MitosGate.LedgerCli
