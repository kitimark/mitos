module

public import MitosGate.Workflow.PinNode

@[expose] public section

namespace MitosGate.Workflow.LandCommandPins

open Yaml PinNode

private def needsPush := "steps.prepare.outputs.push == 'true'"

private def runStep (name phase : String) (extra env : List (String × Node)) : Node :=
  .map ([("name", .text name), ("env", .map ([("GH_TOKEN", .text "${{ github.token }}")] ++ env)),
    ("run", .text ("python3 -IB .github/scripts/land-command/land.py " ++ phase))] ++ extra)

private def steps : Node := .seq [
  .map [("uses", .text "actions/checkout@11d5960a326750d5838078e36cf38b85af677262"),
    ("with", .map [("ref", .text "${{ github.sha }}"), ("persist-credentials", .text "false")])],
  runStep "Prepare the candidate" "prepare" [("id", .text "prepare")] [],
  .map [("name", .text "Mint the Mitos source-push token"), ("id", .text "app"), ("if", .text needsPush),
    ("uses", .text "actions/create-github-app-token@64ab729a6294000f5aa4a4bc0b73d1f32bc45510"),
    ("with", .map [("app-id", .text "${{ vars.PR_UPDATER_APP_ID }}"),
      ("private-key", .text "${{ secrets.PR_UPDATER_APP_KEY }}"), ("permission-contents", .text "write"),
      ("permission-workflows", .text "write")])],
  runStep "Publish the leased source" "publish" [("if", .text needsPush)]
    [("LAND_PUSH_TOKEN", .text "${{ steps.app.outputs.token }}")],
  runStep "Wait for required checks and land" "merge" [] [],
  .map [("name", .text "Report a terminal Land failure"), ("if", .text "failure() && !cancelled()"),
    ("env", .map [("GH_TOKEN", .text "${{ github.token }}"), ("MINT_OUTCOME", .text "${{ steps.app.outcome }}")]),
    ("run", .text "python3 -IB .github/scripts/land-command/report.py")]]

private def root : Node := .map [
  ("name", .text "Land"), ("run-name", .text "Land PR ${{ github.event.issue.number }}"),
  ("on", .map [("issue_comment", .map [("types", .seq [.text "created"])])]), ("permissions", .map []),
  ("jobs", .map [("land", .map [
    ("if", .text ("github.repository == 'kitimark/mitos' && github.repository_id == '1448527965' && " ++
      "github.ref == 'refs/heads/main' && github.run_attempt == 1 && " ++
      "github.actor_id == '31288625' && github.event.issue.pull_request && " ++
      "!github.event.comment.performed_via_github_app && contains(github.event.comment.body, '/land')")),
    ("environment", .text "trusted"), ("concurrency", .map [("group", .text "land-owner-commands"), ("queue", .text "max")]),
    ("runs-on", .text "ubuntu-24.04"), ("timeout-minutes", .text "45"),
    ("permissions", .map [("contents", .text "write"), ("pull-requests", .text "write"),
      ("issues", .text "write"), ("actions", .text "read"), ("checks", .text "read")]), ("steps", steps)])])]

@[no_expose]
def holds (d : Doc) : Bool := same d.root root

end MitosGate.Workflow.LandCommandPins
