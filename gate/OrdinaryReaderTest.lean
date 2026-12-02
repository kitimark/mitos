import MitosGate.ProvenanceCli

open Lean (Json)
open MitosGate OwnerReview ReviewAdmission

namespace OrdinaryReaderTest

private def number (n : Nat) : Except String CommentId :=
  if h : 0 < n then .ok ⟨n, h⟩ else .error "invalid event or principal id"

private def head (s : String) : Except String ReviewedHead :=
  if h : Speech.isSha s.toList then
    if s.all (· == '0') then .error "zero head" else .ok ⟨s, h⟩
  else .error "invalid head"

private def date (s : String) : Except String Speech.Stamp := do
  let some t := Speech.stamp? s.toList | throw "invalid fixture timestamp"
  return t

private def diff (p : Pull) (j : Json) : Except String (DiffParticipants p) := do
  let base ← head (← j.getObjValAs? String "base")
  let tip ← head (← j.getObjValAs? String "head")
  let contributors ← (← j.getObjValAs? (List Nat) "contributors").mapM number
  let reviews ← (← j.getObjValAs? (List Json) "reviews").mapM fun r => do
    let reviewId ← number (← r.getObjValAs? Nat "review_id")
    let reviewer ← number (← r.getObjValAs? Nat "reviewer_id")
    return (⟨reviewId, ← head (← r.getObjValAs? String "head"), ⟨reviewer, base, ← r.getObjValAs? String "body_sha256"⟩⟩ : ReviewAttestation p)
  return ⟨base, tip, contributors, reviews⟩

private def readOriginals (p : Pull) (j : Json) : ExceptT String IO (Originals p) := do
  unless p.repo == "example/mitos" && (← j.getObjValAs? String "repo") == p.repo && (← j.getObjValAs? Nat "pr") == p.number do
    throw "fixture pull unavailable"
  let botId ← j.getObjValAs? Nat "bot_id"
  let ownerJ ← j.getObjVal? "owner"
  let some (owner, atHead) := SnapshotCli.ownerAction p ownerJ | throw "missing original owner"
  let atOwner ← ReviewCli.fold p.repo p.number botId (← j.getObjVal? "prefix")
  let lifecycle ← j.getObjValAs? (List Nat) "lifecycle"
  let prior ← (← j.getObjValAs? (List Json) "lineage").mapM fun r => do
    let repo ← r.getObjValAs? String "repo"
    let pr ← r.getObjValAs? Nat "pr"
    let f : Except String ReviewCli.Folded ← (ReviewCli.fold repo pr botId (r.getObjVal? "evidence" |>.toOption |>.getD .null)).run
    return (⟨⟨repo, pr⟩, ← head (← r.getObjValAs? String "head"), f.toOption⟩ : Predecessor)
  return ⟨← date (← j.getObjValAs? String "cutover"), ← date (← j.getObjValAs? String "enrolled"),
    ← j.getObjValAs? Opening "opening", lifecycle, prior, ⟨← Lean.fromJson? ownerJ, owner, atHead⟩,
    ← j.getObjValAs? (List PublicationArchive) "publications", atOwner, ← diff p (← j.getObjVal? "at_creation"),
    ← diff p (← j.getObjVal? "current"), botId⟩

end OrdinaryReaderTest

def main (args : List String) : IO UInt32 := do
  let path :: mode :: rest := args | return 2
  for key in ["GH_TOKEN", "GITHUB_TOKEN", "RECORD_APP_TOKEN", "LAND_APP_TOKEN", "LAND_GIT_TOKEN"] do
    if (← IO.getEnv key).any (!·.isEmpty) then return 2
  let .ok j := Json.parse (← IO.FS.readFile path) | return 1
  unless (j.getObjValAs? String "repo").toOption == some "example/mitos" do return 2
  let fixtureRepo ← match mode, rest with
    | "snapshot", [dir] | "snapshot", ["--require-queue-git", dir] => do
      pure ((← SnapshotCli.load dir "repo").bind (SnapshotCli.str "full_name"))
    | "provenance", [kind, _, repo, _, _] =>
      pure (if kind == "candidates" || kind == "hook" then some repo else none)
    | _, _ => pure none
  unless fixtureRepo == some "example/mitos" do return 2
  let epoch := (j.getObjValAs? String "epoch").toOption.bind (Speech.stamp? ·.toList)
  let source : Authority := ⟨epoch, fun p => do
    let row := match j.getObjVal? "pulls" with
      | .ok pulls => (pulls.getObjVal? (toString p.number)).toOption.getD .null
      | .error _ => j
    return (← (OrdinaryReaderTest.readOriginals p row).run).toOption⟩
  match mode with
  | "snapshot" => SnapshotCli.cli rest "" source
  | "provenance" => ProvenanceCli.cli rest "" source
  | _ => return 2
