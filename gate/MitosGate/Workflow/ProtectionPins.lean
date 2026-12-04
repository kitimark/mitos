import MitosGate.Workflow.PinNode

namespace MitosGate.Workflow.ProtectionPins

open Yaml PinNode

private def readPath : List Seg := [.key "jobs", .key "read"]

private def triggers : Node := .map [
  ("push", .map [("branches", .seq [.text "main"])]),
  ("workflow_run", .map [("workflows", .seq [.text "ci"]),
    ("types", .seq [.text "completed"])]),
  ("issue_comment", .map [("types", .seq [.text "created", .text "edited"])]),
  ("workflow_dispatch", .text "")]

private def steps : Node := .seq [
  .map [
    ("uses", .text "actions/checkout@11d5960a326750d5838078e36cf38b85af677262"),
    ("with", .map [("persist-credentials", .text "false")])],
  .map [
    ("name", .text "Mint an app token that can only read administration"),
    ("id", .text "app"),
    ("uses", .text "actions/create-github-app-token@64ab729a6294000f5aa4a4bc0b73d1f32bc45510"),
    ("with", .map [
      ("app-id", .text "${{ vars.PR_UPDATER_APP_ID }}"),
      ("private-key", .text "${{ secrets.PR_UPDATER_APP_KEY }}"),
      ("permission-administration", .text "read")])],
  .map [
    ("name", .text "Read main's protection"),
    ("env", .map [("GH_TOKEN", .text "${{ steps.app.outputs.token }}")]),
    ("run", .text ".github/scripts/land-protection.sh \"$GITHUB_REPOSITORY\" \"$RUNNER_TEMP/land-protection\"")],
  .map [
    ("uses", .text "actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"),
    ("with", .map [
      ("name", .text "land-protection-${{ github.run_id }}-${{ github.run_attempt }}"),
      ("path", .text "${{ runner.temp }}/land-protection/read.json"),
      ("if-no-files-found", .text "error"),
      ("retention-days", .text "1")])]]

private def contains (needle value : String) : Bool :=
  Base.Text.hasSub needle.toList value.toList

private def keyMatches (p : List Seg) (test : String → Bool) : Bool :=
  p.any fun | .key k => test k | .idx _ => false

private def readerReferencesOk (leaf : Leaf) : Bool :=
  let forbidden := ["github.token", "GITHUB_TOKEN", "id-token", "write", "skip-token-revoke"]
  let keysOk := !keyMatches leaf.path fun k =>
    k == "owner" || k == "repositories" || hasIdentifierCI "secrets" k || forbidden.any (contains · k)
  keysOk && match leaf.value with
    | .text value =>
      !forbidden.any (contains · value) &&
      (!hasIdentifierCI "secrets" value ||
        (leaf.path == readPath ++ [.key "steps", .idx 1, .key "with", .key "private-key"] &&
          value == "${{ secrets.PR_UPDATER_APP_KEY }}")) &&
      (!contains "steps.app.outputs.token" value ||
        (leaf.path == readPath ++ [.key "steps", .idx 2, .key "env", .key "GH_TOKEN"] &&
          value == "${{ steps.app.outputs.token }}")) &&
      !(contains "${{" value && contains "github.event" value)
    | _ => true

private def environment (protection : Doc) : Bool :=
  decide (protection.scalarAt? (readPath ++ [.key "environment"]) = some (.text "trusted"))

private def topology (protection : Doc) : Bool :=
  keysAt protection [] ["name", "on", "permissions", "jobs"] &&
    nodeAt protection [.key "name"] (.text "land-protection") &&
    keysAt protection [.key "jobs"] ["read"] &&
    keysAt protection readPath ["if", "runs-on", "timeout-minutes", "environment", "permissions", "steps"]

private def permissions (protection : Doc) : Bool :=
  nodeAt protection [.key "permissions"] (.map []) &&
    nodeAt protection (readPath ++ [.key "permissions"]) (.map [("contents", .text "read")])

private def execution (protection : Doc) : Bool :=
  nodeAt protection (readPath ++ [.key "runs-on"]) (.text "ubuntu-24.04") &&
    nodeAt protection (readPath ++ [.key "timeout-minutes"]) (.text "5") &&
    nodeAt protection (readPath ++ [.key "steps"]) steps

private def readIf : String :=
  "github.ref == 'refs/heads/main' && (\n  github.event_name == 'push' || github.event_name == 'workflow_dispatch' ||\n  (github.event_name == 'workflow_run' &&\n    github.event.workflow_run.event == 'pull_request' &&\n    github.event.workflow_run.head_repository.full_name == github.repository) ||\n  (github.event_name == 'issue_comment' && github.event.issue.pull_request &&\n    github.event.comment.user.login == github.repository_owner))"

def holds (protection : Doc) : Prop :=
  protection.scalarAt? (readPath ++ [.key "environment"]) = some (.text "trusted") ∧
    topology protection = true ∧ permissions protection = true ∧ execution protection = true ∧
    protection.leaves.all readerReferencesOk = true ∧ nodeAt protection [.key "on"] triggers = true ∧
    textAt? protection (readPath ++ [.key "if"]) = some readIf

def check (protection : Doc) : Except String Unit :=
  if !environment protection then .error "protection.environment"
  else if !topology protection then .error "protection.jobs"
  else if !permissions protection then .error "protection.permissions"
  else if !execution protection then .error "protection.steps"
  else if !protection.leaves.all readerReferencesOk then .error "protection.references"
  else if !nodeAt protection [.key "on"] triggers then .error "protection.triggers"
  else if textAt? protection (readPath ++ [.key "if"]) != some readIf then .error "protection.condition"
  else .ok ()

theorem check_sound (h : check protection = .ok ()) : holds protection := by
  unfold check at h
  repeat' split at h <;> simp_all [holds, environment]

theorem environment_of_check (h : check protection = .ok ()) :
    protection.scalarAt? [.key "jobs", .key "read", .key "environment"] =
      some (.text "trusted") := (check_sound h).1

private def fixtureRoot (environment : Node := .text "trusted") (stepNodes : Node := steps)
    (condition : String := readIf) : Node :=
  .map [("name", .text "land-protection"), ("on", triggers), ("permissions", .map []),
    ("jobs", .map [("read", .map [
      ("if", .text condition), ("runs-on", .text "ubuntu-24.04"), ("timeout-minutes", .text "5"),
      ("environment", environment), ("permissions", .map [("contents", .text "read")]),
      ("steps", stepNodes)])])]

private def refusal? (n : Node) : Option String :=
  match Doc.ofNode n with
  | .error _ => some "reader"
  | .ok d => match check d with
    | .ok () => none
    | .error reason => some reason

example : refusal? fixtureRoot = none := by decide +kernel
example : refusal? (fixtureRoot (.map [("name", .text "trusted")])) =
    some "protection.environment" := by decide +kernel
example : refusal? (fixtureRoot (.text "trusted") (.seq [])) =
    some "protection.steps" := by decide +kernel
example : refusal? (fixtureRoot (condition := "github.token")) =
    some "protection.references" := by decide +kernel
example : refusal? (fixtureRoot (condition := "${{ SeCrEtS['KEY'] }}")) =
    some "protection.references" := by decide +kernel
example : refusal? (fixtureRoot (condition := "${{ toJSON(secrets) }}")) =
    some "protection.references" := by decide +kernel

end MitosGate.Workflow.ProtectionPins
