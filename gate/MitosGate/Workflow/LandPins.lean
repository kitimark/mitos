import MitosGate.Workflow.PinNode
import MitosGate.Workflow.Placement

namespace MitosGate.Workflow.LandPins

open Yaml PinNode

private def jp (job : String) (path : List Seg := []) : List Seg :=
  [.key "jobs", .key job] ++ path

private def sp (job : String) (index : Nat) (path : List Seg := []) : List Seg :=
  jp job ([.key "steps", .idx index] ++ path)

private def has (needle value : String) : Bool := Base.Text.hasSub needle.toList value.toList

private def onlyRefs (d : Doc) (mentions : String → Bool) (paths : List (List Seg)) : Bool :=
  let found := d.leaves.filter fun leaf => match leaf.value with
    | .text value => mentions value
    | _ => false
  found.length == paths.length && found.all (fun leaf => paths.contains leaf.path)

private def wordChar (c : Char) : Bool := c.isAlphanum || c == '_'

private def callsGh (value : String) : Bool := go false value.toList
where
  go : Bool → List Char → Bool
    | _, [] => false
    | previous, 'g' :: 'h' :: rest =>
      (!previous && !(rest.head?.map wordChar |>.getD false)) || go true ('h' :: rest)
    | _, c :: rest => go (wordChar c) rest

private def forbidden (d : Doc) (job : String) (tokens : List String) : Bool :=
  d.leaves.all fun leaf => !((jp job).isPrefixOf leaf.path) ||
    !(tokens.any fun token =>
      leaf.path.any (fun | .key key => has token key | _ => false) ||
      match leaf.value with | .text value => has token value | _ => false)

private def keyless (d : Doc) (job : String) : Bool :=
  d.leaves.all fun leaf => !((jp job).isPrefixOf leaf.path) ||
    (!leaf.path.any (fun | .key key => hasIdentifierCI "secrets" key | _ => false) &&
      match leaf.value with | .text value => !hasIdentifierCI "secrets" value | _ => true)

def applyPath : List Seg := [.key "jobs", .key "apply", .key "if"]

def applyIf : String :=
  "github.ref == 'refs/heads/main' && github.run_attempt == '1' && needs.decide.outputs.plan != ''"

private def decideIf : String :=
  "github.ref == 'refs/heads/main' && (\n  github.event_name == 'push' || github.event_name == 'workflow_dispatch' ||\n  (github.event_name == 'workflow_run' &&\n    github.event.workflow_run.event == 'pull_request' &&\n    github.event.workflow_run.head_repository.full_name == github.repository) ||\n  (github.event_name == 'issue_comment' && github.event.issue.pull_request &&\n    github.event.comment.user.login == github.repository_owner))"

def groupPath : List Seg := [.key "concurrency", .key "group"]

def group : String :=
  "${{ (" ++ decideIf ++ ") && 'land' ||\n  format('land-ignored-{0}', github.run_id) }}"

private def checkout : Node := .map [
  ("uses", .text "actions/checkout@11d5960a326750d5838078e36cf38b85af677262"),
  ("with", .map [("sparse-checkout", .text ".github/scripts"), ("persist-credentials", .text "false")])]

private def permissions (names : List String) : Node :=
  .map (names.map fun name => (name, .text "read"))

private def host (d : Doc) (job minutes : String) : Bool :=
  nodeAt d (jp job [.key "runs-on"]) (.text "ubuntu-24.04") &&
  nodeAt d (jp job [.key "timeout-minutes"]) (.text minutes)

private def elanKey : String :=
  "elan-${{ hashFiles('.github/scripts/install-elan.sh', 'eval/diff/lean-toolchain', 'eval/mutants/lean-toolchain', 'eval/score/lean-toolchain', 'examples/acme/lean-toolchain', 'lean-toolchain', 'run/lean-toolchain') }}"

private def lakePrefix : String :=
  "lake-${{ hashFiles('core/lake-manifest.json', 'eval/diff/lake-manifest.json', 'eval/diff/lean-toolchain', 'eval/mutants/lake-manifest.json', 'eval/mutants/lean-toolchain', 'eval/score/lake-manifest.json', 'eval/score/lean-toolchain', 'examples/acme/lake-manifest.json', 'examples/acme/lean-toolchain', 'lake-manifest.json', 'lean-toolchain', 'run/lake-manifest.json', 'run/lean-toolchain') }}-"

private def elanInputs : Node := .map [
  ("path", .text "~/.elan"), ("key", .text elanKey)]

private def lakeInputs : Node := .map [
  ("path", .text ".lake\ncore/.lake\nexamples/acme/.lake\neval/score/.lake\neval/mutants/.lake\n"),
  ("key", .text (lakePrefix ++ "${{ github.sha }}")), ("restore-keys", .text lakePrefix)]

private def topology (d : Doc) : Bool :=
  keysAt d [] ["name", "on", "permissions", "concurrency", "env", "jobs"] &&
  nodeAt d [.key "name"] (.text "land") &&
  keysAt d [.key "jobs"] ["decide", "apply", "report"] &&
  nodeAt d [.key "permissions"] (.map []) &&
  nodeAt d [.key "concurrency"] (.map [("group", .text group), ("cancel-in-progress", .text "false")]) &&
  keysAt d (jp "decide") ["if", "runs-on", "timeout-minutes", "permissions", "env", "outputs", "steps"] &&
  keysAt d (jp "apply") ["needs", "if", "runs-on", "timeout-minutes", "environment", "permissions", "env", "outputs", "steps"] &&
  keysAt d (jp "report") ["needs", "if", "runs-on", "timeout-minutes", "permissions", "steps"]

private def decideJob (d : Doc) : Bool :=
  host d "decide" "15" &&
  nodeAt d (jp "decide" [.key "if"]) (.text decideIf) &&
  keysAt d (jp "decide" [.key "env"]) ["LAND_PROVENANCE_ISSUE", "LAKE_NO_CACHE"] &&
  (match textAt? d (jp "decide" [.key "env", .key "LAND_PROVENANCE_ISSUE"]) with
    | some value => !has "${{" value
    | none => false) &&
  nodeAt d (jp "decide" [.key "env", .key "LAKE_NO_CACHE"]) (.text "1") &&
  nodeAt d (jp "decide" [.key "outputs"]) (.map (
    ["pr", "head", "approval", "digest", "requires_spec", "answers", "closes", "plan"].map fun name =>
      (name, .text ("${{ steps.decide.outputs." ++ name ++ " }}")))) &&
  nodeAt d (jp "decide" [.key "permissions"])
    (permissions ["contents", "pull-requests", "issues", "checks", "statuses", "actions"]) &&
  keyless d "decide" &&
  forbidden d "decide" ["write", "environment", "github-app-token", "app-id", "private-key", "id-token"] &&
  (match seqAt? d (jp "decide" [.key "steps"]) with
    | some steps => steps.length == 11
    | none => false) &&
  nodeAt d (sp "decide" 0) (.map [("id", .text "t0"), ("run", .text "echo \"at=$(date +%s)\" >> \"$GITHUB_OUTPUT\"")]) &&
  nodeAt d (sp "decide" 1) (.map [
    ("uses", .text "actions/checkout@11d5960a326750d5838078e36cf38b85af677262"),
    ("with", .map [("fetch-depth", .text "0"), ("persist-credentials", .text "false")])]) &&
  keysAt d (sp "decide" 2) ["uses", "with"] &&
  nodeAt d (sp "decide" 2 [.key "uses"]) (.text "actions/cache/restore@0057852bfaa89a56745cba8c7296529d2fc39830") &&
  nodeAt d (sp "decide" 2 [.key "with"]) elanInputs &&
  keysAt d (sp "decide" 3) ["uses", "with"] &&
  nodeAt d (sp "decide" 3 [.key "uses"]) (.text "actions/cache/restore@0057852bfaa89a56745cba8c7296529d2fc39830") &&
  nodeAt d (sp "decide" 3 [.key "with"]) lakeInputs &&
  nodeAt d (sp "decide" 4) (.map [("run", .text ".github/scripts/install-elan.sh")]) &&
  nodeAt d (sp "decide" 5) (.map [("run", .text ".github/scripts/install-toolchains.sh")]) &&
  nodeAt d (sp "decide" 6) (.map [("run", .text "lake build mitos-gate")]) &&
  nodeAt d (sp "decide" 7) (.map [
    ("name", .text "Decide"), ("id", .text "decide"),
    ("env", .map [("GH_TOKEN", .text "${{ github.token }}"),
      ("LAND_RECEIPT_BOT_ID", .text "${{ vars.LAND_RECEIPT_BOT_ID }}"),
      ("LAND_OWNER_APP_SLUG", .text "${{ vars.LAND_OWNER_APP_SLUG }}"),
      ("LAND_OWNER_APP_ID", .text "${{ vars.LAND_OWNER_APP_ID }}"),
      ("LAND_T0", .text "${{ steps.t0.outputs.at }}"),
      ("LAND_EVENT", .text "${{ github.event_name }}"),
      ("LAND_EVENT_HEAD", .text "${{ github.event.workflow_run.head_sha }}"),
      ("LAND_EVENT_CONCLUSION", .text "${{ github.event.workflow_run.conclusion }}"),
      ("LAND_EVENT_PR", .text "${{ github.event.issue.number }}"),
      ("LAND_EVENT_COMMENT", .text "${{ github.event.comment.id }}")]),
    ("run", .text ".github/scripts/land-decide.sh \"$GITHUB_REPOSITORY\" \"$LAND_PROVENANCE_ISSUE\" \"$RUNNER_TEMP/land\"")]) &&
  nodeAt d (sp "decide" 8) (.map [
    ("if", .text "always()"),
    ("uses", .text "actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"),
    ("with", .map [("name", .text "land-record-${{ github.run_id }}-${{ github.run_attempt }}"),
      ("path", .text "${{ runner.temp }}/land/record.json"), ("retention-days", .text "90")])]) &&
  nodeAt d (sp "decide" 9) (.map [
    ("if", .text "always()"),
    ("uses", .text "actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"),
    ("with", .map [("name", .text "land-reads-${{ github.run_id }}-${{ github.run_attempt }}"),
      ("path", .text "${{ runner.temp }}/land/reads"), ("retention-days", .text "7")])]) &&
  nodeAt d (sp "decide" 10) (.map [
    ("uses", .text "actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"),
    ("with", .map [("name", .text "land-replay-${{ github.run_id }}-${{ github.run_attempt }}"),
      ("path", .text "${{ runner.temp }}/land/replay.bundle"), ("retention-days", .text "1"),
      ("if-no-files-found", .text "ignore")])])

private def apply (d : Doc) : Bool :=
  host d "apply" "5" &&
  nodeAt d (jp "apply" [.key "needs"]) (.text "decide") &&
  nodeAt d (jp "apply" [.key "environment"]) (.text "trusted") &&
  nodeAt d (jp "apply" [.key "permissions"]) (.map [("contents", .text "read"),
    ("pull-requests", .text "read"), ("issues", .text "read"), ("actions", .text "write")]) &&
  nodeAt d (jp "apply" [.key "env"])
    (.map [("LAND_PLAN", .text "${{ needs.decide.outputs.plan }}")]) &&
  nodeAt d (jp "apply" [.key "outputs"])
    (.map [("outcome", .text "${{ steps.apply.outputs.outcome }}")]) &&
  nodeAt d (jp "apply" [.key "steps"]) (.seq [checkout,
    .map [("name", .text "Mint an app token that can push and merge"), ("id", .text "app"),
      ("if", .text "env.LAND_MERGE == 'on'"),
      ("uses", .text "actions/create-github-app-token@64ab729a6294000f5aa4a4bc0b73d1f32bc45510"),
      ("with", .map [("app-id", .text "${{ vars.PR_UPDATER_APP_ID }}"),
        ("private-key", .text "${{ secrets.PR_UPDATER_APP_KEY }}"),
        ("permission-contents", .text "write"), ("permission-workflows", .text "write")])],
    .map [("name", .text "Take the replay that decide built"),
      ("if", .text "fromJSON(env.LAND_PLAN).kind == 'push'"),
      ("uses", .text "actions/download-artifact@d3f86a106a0bac45b974a628896c90dbdf5c8093"),
      ("with", .map [("name", .text "land-replay-${{ github.run_id }}-${{ github.run_attempt }}"),
        ("path", .text "${{ runner.temp }}/land-replay")])],
    .map [("name", .text "Read the pull request again, then make the one pinned write the plan names"),
      ("id", .text "apply"), ("env", .map [
        ("GH_TOKEN", .text "${{ github.token }}"),
        ("LAND_APP_TOKEN", .text "${{ steps.app.outputs.token }}"),
        ("LAND_PR", .text "${{ needs.decide.outputs.pr }}"),
        ("LAND_HEAD", .text "${{ needs.decide.outputs.head }}"),
        ("LAND_APPROVAL", .text "${{ needs.decide.outputs.approval }}"),
        ("LAND_DIGEST", .text "${{ needs.decide.outputs.digest }}"),
        ("LAND_REQUIRES_SPEC", .text "${{ needs.decide.outputs.requires_spec }}")]),
      ("run", .text ".github/scripts/land-apply.sh \"$GITHUB_REPOSITORY\" \"$RUNNER_TEMP/land-apply\" \"$RUNNER_TEMP/land-replay\"")]]) &&
  forbidden d "apply" ["lake", "install-", "cache", "github.event", "concurrency"]

private def report (d : Doc) : Bool :=
  host d "report" "5" &&
  nodeAt d (jp "report" [.key "needs"]) (.seq [.text "decide", .text "apply"]) &&
  nodeAt d (jp "report" [.key "if"])
    (.text "always() && github.ref == 'refs/heads/main' && needs.decide.result == 'success' && ((needs.decide.outputs.answers != '' && needs.decide.outputs.answers != '[]') ||\n  needs.decide.outputs.pr != '')") &&
  nodeAt d (jp "report" [.key "permissions"])
    (.map [("contents", .text "read"), ("pull-requests", .text "write"), ("issues", .text "write")]) &&
  nodeAt d (jp "report" [.key "steps"]) (.seq [checkout,
    .map [("name", .text "Answer each owner word whose answer changed, and close the issues a merge closes"),
      ("env", .map [("GH_TOKEN", .text "${{ github.token }}"),
        ("LAND_ANSWERS", .text "${{ needs.decide.outputs.answers }}"),
        ("LAND_PR", .text "${{ needs.decide.outputs.pr }}"),
        ("LAND_HEAD", .text "${{ needs.decide.outputs.head }}"),
        ("LAND_CLOSES", .text "${{ needs.decide.outputs.closes }}"),
        ("LAND_APPLY_RESULT", .text "${{ needs.apply.result }}"),
        ("LAND_APPLIED", .text "${{ needs.apply.outputs.outcome }}")]),
      ("run", .text ".github/scripts/land-report.sh \"$GITHUB_REPOSITORY\"")]]) &&
  keyless d "report" &&
  forbidden d "report" ["environment", "github-app-token", "app-id", "private-key", "concurrency"]

private def globalScope (d : Doc) : Bool :=
  nodeAt d [.key "env"] (.map [("LAND_MERGE", .text "on")]) &&
  onlyRefs d (has "github.token") [sp "decide" 7 [.key "env", .key "GH_TOKEN"],
    sp "apply" 3 [.key "env", .key "GH_TOKEN"], sp "report" 1 [.key "env", .key "GH_TOKEN"]] &&
  onlyRefs d (has "steps.app.outputs.token") [sp "apply" 3 [.key "env", .key "LAND_APP_TOKEN"]] &&
  onlyRefs d (hasIdentifierCI "secrets") [sp "apply" 1 [.key "with", .key "private-key"]] &&
  d.leaves.all (fun leaf =>
    !leaf.path.any (fun | .key key => hasIdentifierCI "secrets" key | _ => false)) &&
  d.leaves.all (fun leaf => !leaf.path.contains (.key "LAND_MERGE") ||
    leaf.path == [.key "env", .key "LAND_MERGE"] && leaf.value == .text "on") &&
  nodeAt d [.key "env", .key "LAND_MERGE"] (.text "on") &&
  d.leaves.all (fun leaf => match leaf.path, leaf.value with
    | [.key "jobs", .key _, .key "steps", .idx _, .key "run"], .text value =>
      !has "\n" value && !has "${{" value
    | [.key "jobs", .key _, .key "steps", .idx _, .key "run"], _ => false
    | _, _ => true) &&
  d.leaves.all (fun leaf => match leaf.value with
    | .text value => !callsGh value &&
      (!(has "${{" value && has "github.event." value) ||
        [sp "decide" 7 [.key "env", .key "LAND_EVENT_HEAD"],
         sp "decide" 7 [.key "env", .key "LAND_EVENT_CONCLUSION"],
         sp "decide" 7 [.key "env", .key "LAND_EVENT_PR"],
         sp "decide" 7 [.key "env", .key "LAND_EVENT_COMMENT"], groupPath].contains leaf.path)
    | _ => true) && Workflow.placementOk d

def applyCondition (d : Doc) : Bool := decide (d.scalarAt? applyPath = some (.text applyIf))

def oneGroup (d : Doc) : Bool := decide (d.scalarAt? groupPath = some (.text group))

def holds (d : Doc) : Prop :=
  d.scalarAt? applyPath = some (.text applyIf) ∧ d.scalarAt? groupPath = some (.text group) ∧
    topology d = true ∧ decideJob d = true ∧ apply d = true ∧ report d = true ∧ globalScope d = true

def check (d : Doc) : Except String Unit :=
  if !applyCondition d then .error "land.apply-condition"
  else if !oneGroup d then .error "land.group"
  else if !topology d then .error "land.shape"
  else if !decideJob d then .error "land.decide"
  else if !apply d then .error "land.apply"
  else if !report d then .error "land.report"
  else if !globalScope d then .error "land.scope"
  else .ok ()

theorem check_sound (h : check d = .ok ()) : holds d := by
  unfold check at h
  repeat' split at h <;> simp_all [holds, applyCondition, oneGroup]

theorem check_apply_condition (h : check d = .ok ()) :
    d.scalarAt? applyPath = some (.text applyIf) := (check_sound h).1

theorem check_one_group (h : check d = .ok ()) :
    d.scalarAt? groupPath = some (.text group) := (check_sound h).2.1

example : callsGh "gh" = true := by decide +kernel
example : callsGh "echo;gh;exit" = true := by decide +kernel
example : callsGh "weight github.token" = false := by decide +kernel

example : applyCondition ⟨.map [("jobs", .map [("apply", .map [
    ("if", .map [("nested", .text applyIf)])])])], by decide +kernel⟩ = false := by decide +kernel

end MitosGate.Workflow.LandPins
