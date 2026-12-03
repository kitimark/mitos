import MitosGate.Workflow.PinNode

namespace MitosGate.Workflow.RecordPins

open Yaml PinNode

private def checkout (inputs : List (String × Node)) : Node := .map [
  ("uses", .text "actions/checkout@11d5960a326750d5838078e36cf38b85af677262"),
  ("with", .map (("persist-credentials", .text "false") :: inputs))]

private def firstAttempt := "github.ref == 'refs/heads/main' && github.run_attempt == '1'"

private def readOnly : Node := .map (["actions", "contents", "issues", "pull-requests", "statuses"].map (·, .text "read"))
private def buildEnv : Node := .map [("LAKE_NO_CACHE", .text "1")]
private def setup : Node := .map [("uses", .text "./.github/actions/setup"), ("with", .map [("save", .text "false")])]
private def build : Node := .map [("run", .text "lake build mitos-gate")]
private def appInputs : Node := .map [("app-id", .text "${{ vars.PR_UPDATER_APP_ID }}"),
  ("private-key", .text "${{ secrets.PR_UPDATER_APP_KEY }}"), ("permission-statuses", .text "write")]
private def app (conditions : List (String × Node)) : Node := .map ([
  ("id", .text "app"),
  ("uses", .text "actions/create-github-app-token@64ab729a6294000f5aa4a4bc0b73d1f32bc45510"),
  ("with", appInputs)] ++ conditions)

private def readJob : Node := .map [
  ("if", .text (firstAttempt ++ " && github.event_name != 'pull_request_target'")), ("runs-on", .text "ubuntu-24.04"), ("timeout-minutes", .text "20"),
  ("permissions", readOnly),
  ("env", buildEnv),
  ("outputs", .map [("plan", .text "${{ steps.read.outputs.plan }}")]),
  ("steps", .seq [checkout [],
    .map [("env", .map [("GH_TOKEN", .text "${{ github.token }}")]),
      ("run", .text "python3 -I .github/scripts/record-read.py capture")],
    setup, build,
    .map [("id", .text "read"), ("env", .map [("GH_TOKEN", .text "${{ github.token }}")]),
      ("run", .text "python3 -I .github/scripts/record-read.py")]])]

private def writeJob : Node := .map [
  ("needs", .text "read"),
  ("if", .text (firstAttempt ++ " && needs.read.outputs.plan != '[]'")),
  ("runs-on", .text "ubuntu-24.04"), ("timeout-minutes", .text "15"),
  ("environment", .text "trusted"), ("permissions", .map [("contents", .text "read")]),
  ("steps", .seq [checkout [("sparse-checkout", .text ".github/scripts")],
    app [],
    .map [("env", .map [("RECORD_APP_TOKEN", .text "${{ steps.app.outputs.token }}"),
      ("RECORD_PLAN", .text "${{ needs.read.outputs.plan }}")]),
      ("run", .text ".github/scripts/record-write.sh")]])]

private def checkoutMain := checkout [("ref", .text "${{ github.sha }}")]

private def upload (name file : String) : Node := .map [
  ("uses", .text "actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"),
  ("with", .map [("name", .text name), ("path", .text ("${{ runner.temp }}/" ++ file)),
    ("if-no-files-found", .text "error")])]

private def fetchOpeningProducer : Node := .map [
  ("env", .map [("GH_TOKEN", .text "${{ github.token }}")]),
  ("run", .text ("set -o pipefail\nulimit -f 64\n" ++
    "gh api --hostname github.com \"repos/$GITHUB_REPOSITORY/contents/gate/record_opening.py?ref=$GITHUB_WORKFLOW_SHA\" " ++
    "--jq 'select(.type == \"file\" and .encoding == \"base64\") | .content' |\n" ++
    "  base64 --decode > \"$RUNNER_TEMP/record_opening.py\"\n" ++
    "test -s \"$RUNNER_TEMP/record_opening.py\"\n"))]

private def signOpening : Node := .map [
  ("id", .text "attest"), ("uses", .text "actions/attest@1e69f48acb82d1966a394da916b4c1698aa569d6"),
  ("with", .map [("subject-path", .text "${{ runner.temp }}/opening.json")])]

private def saveBundle : Node := .map [
  ("env", .map [("BUNDLE_PATH", .text "${{ steps.attest.outputs.bundle-path }}")]),
  ("run", .text ("test -s \"$BUNDLE_PATH\"\n" ++
    "test \"$(stat -c %s -- \"$BUNDLE_PATH\")\" -le 262144\n" ++
    "cp -- \"$BUNDLE_PATH\" \"$RUNNER_TEMP/opening.sigstore.json\"\n"))]

private def openingJob : Node := .map [
  ("if", .text (firstAttempt ++ " && github.event_name == 'pull_request_target' && " ++
    "github.event.pull_request.head.repo.id == github.event.repository.id")),
  ("runs-on", .text "ubuntu-24.04"), ("timeout-minutes", .text "5"),
  ("permissions", .map [("contents", .text "read"), ("id-token", .text "write"), ("attestations", .text "write")]),
  ("steps", .seq [fetchOpeningProducer,
    .map [("run", .text "python3 -ISB \"$RUNNER_TEMP/record_opening.py\" \"$RUNNER_TEMP/opening.json\"")],
    signOpening, saveBundle,
    upload "land-opening-${{ github.event.number }}" "opening.json\n${{ runner.temp }}/opening.sigstore.json\n"])]

private def review := "startsWith(github.event.comment.body, '~~~mitos-review')"

private def captureJob : Node := .map [
  ("if", .text (firstAttempt ++ " && github.event_name == 'issue_comment' && github.event.issue.pull_request && (" ++
    review ++ " || (github.event.comment.user.id == github.event.repository.owner.id && " ++
    "(startsWith(github.event.comment.body, '/land') || github.event.comment.body == '/hold')))")),
  ("concurrency", .map [("group", .text "mitos-review-receipts"), ("queue", .text "max")]),
  ("runs-on", .text "ubuntu-24.04"), ("timeout-minutes", .text "25"), ("environment", .text "trusted"),
  ("permissions", readOnly), ("env", buildEnv),
  ("steps", .seq [checkoutMain, setup, build, app [("if", .text review)],
    .map [("env", .map [("GH_TOKEN", .text "${{ github.token }}"),
      ("RECORD_APP_TOKEN", .text "${{ steps.app.outputs.token }}"),
      ("LAND_RECEIPT_BOT_ID", .text "${{ vars.LAND_RECEIPT_BOT_ID }}"),
      ("LAND_OWNER_APP_SLUG", .text "${{ vars.LAND_OWNER_APP_SLUG }}"),
      ("LAND_OWNER_APP_ID", .text "${{ vars.LAND_OWNER_APP_ID }}")]),
      ("run", .text "python3 -IB gate/land_capture.py created \"$RUNNER_TEMP/capture.json\"")],
    upload "land-capture-${{ github.event.issue.number }}-${{ github.event.comment.id }}" "capture.json"])]

def root : Node := .map [
  ("name", .text "record"),
  ("on", .map [("pull_request_target", .map [("types", .seq [.text "opened"]), ("branches", .seq [.text "main"])]),
    ("issue_comment", .map [("types", .seq [.text "created"])]),
    ("workflow_dispatch", .map [("inputs", .map [("comment", .map [
      ("description", .text "Issue comment ID"), ("type", .text "string"), ("required", .text "true")])])]),
    ("schedule", .seq [.map [("cron", .text "17 * * * *")]])]),
  ("permissions", .map []), ("jobs", .map [("read", readJob), ("write", writeJob),
    ("opening", openingJob), ("capture", captureJob)])]

def holds (d : Doc) : Bool := same d.root root

end MitosGate.Workflow.RecordPins
