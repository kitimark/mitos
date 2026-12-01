import MitosGate.Workflow.PinNode

namespace MitosGate.Workflow.RecordPins

open Yaml PinNode

private def checkout (inputs : List (String × Node)) : Node := .map [
  ("uses", .text "actions/checkout@11d5960a326750d5838078e36cf38b85af677262"),
  ("with", .map (("persist-credentials", .text "false") :: inputs))]

private def firstAttempt := "github.ref == 'refs/heads/main' && github.run_attempt == '1'"

private def readJob : Node := .map [
  ("if", .text firstAttempt), ("runs-on", .text "ubuntu-24.04"), ("timeout-minutes", .text "20"),
  ("permissions", .map (["actions", "contents", "issues", "pull-requests", "statuses"].map (·, .text "read"))),
  ("env", .map [("LAKE_NO_CACHE", .text "1")]),
  ("outputs", .map [("plan", .text "${{ steps.read.outputs.plan }}")]),
  ("steps", .seq [checkout [],
    .map [("env", .map [("GH_TOKEN", .text "${{ github.token }}")]),
      ("run", .text "python3 -I .github/scripts/record-read.py capture")],
    .map [("uses", .text "./.github/actions/setup"), ("with", .map [("save", .text "false")])],
    .map [("run", .text "lake build mitos-gate")],
    .map [("id", .text "read"), ("env", .map [("GH_TOKEN", .text "${{ github.token }}")]),
      ("run", .text "python3 -I .github/scripts/record-read.py")]])]

private def writeJob : Node := .map [
  ("needs", .text "read"),
  ("if", .text (firstAttempt ++ " && needs.read.outputs.plan != '[]'")),
  ("runs-on", .text "ubuntu-24.04"), ("timeout-minutes", .text "15"),
  ("environment", .text "trusted"), ("permissions", .map [("contents", .text "read")]),
  ("steps", .seq [checkout [("sparse-checkout", .text ".github/scripts")],
    .map [("id", .text "app"),
      ("uses", .text "actions/create-github-app-token@64ab729a6294000f5aa4a4bc0b73d1f32bc45510"),
      ("with", .map [("app-id", .text "${{ vars.PR_UPDATER_APP_ID }}"),
        ("private-key", .text "${{ secrets.PR_UPDATER_APP_KEY }}"), ("permission-statuses", .text "write")])],
    .map [("env", .map [("RECORD_APP_TOKEN", .text "${{ steps.app.outputs.token }}"),
      ("RECORD_PLAN", .text "${{ needs.read.outputs.plan }}")]),
      ("run", .text ".github/scripts/record-write.sh")]])]

def root : Node := .map [
  ("name", .text "record"),
  ("on", .map [("issue_comment", .map [("types", .seq [.text "created"])]),
    ("workflow_dispatch", .map [("inputs", .map [("comment", .map [
      ("description", .text "Issue comment ID"), ("type", .text "string"), ("required", .text "true")])])]),
    ("schedule", .seq [.map [("cron", .text "17 * * * *")]])]),
  ("permissions", .map []), ("jobs", .map [("read", readJob), ("write", writeJob)])]

def holds (d : Doc) : Bool := same d.root root

end MitosGate.Workflow.RecordPins
