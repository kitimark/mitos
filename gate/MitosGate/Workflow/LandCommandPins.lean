module

public import MitosGate.Workflow.PinNode

@[expose] public section

namespace MitosGate.Workflow.LandCommandPins

open Yaml PinNode

private def needsPush := "steps.prepare.outputs.push == 'true'"

private def runStep (phase : String) (extra env : List (String × Node)) : Node :=
  .map ([("env", .map ([("GH_TOKEN", .text "${{ github.token }}")] ++ env)),
    ("run", .text ("python3 -IB .github/scripts/land-command/land.py " ++ phase))] ++ extra)

private def checkout : Node :=
  .map [("uses", .text "actions/checkout@11d5960a326750d5838078e36cf38b85af677262"),
    ("with", .map [("ref", .text "${{ github.sha }}"), ("persist-credentials", .text "false")])]

private def guard (word : String) : String :=
  "github.repository == 'kitimark/mitos' && github.repository_id == '1448527965' && " ++
    "github.ref == 'refs/heads/main' && github.run_attempt == 1 && " ++
    "github.actor_id == '31288625' && ((github.event.issue.pull_request && " ++
    "!github.event.comment.performed_via_github_app && contains(github.event.comment.body, '" ++ word ++ "')) || " ++
    "(github.event.workflow_run.event == 'pull_request_review' && " ++
    "contains(github.event.workflow_run.display_title, '" ++ word ++ "')))"

private def steps : Node := .seq [
  checkout,
  .map [("continue-on-error", .text "true"),
    ("timeout-minutes", .text "1"), ("env", .map [("GH_TOKEN", .text "${{ github.token }}")]),
    ("run", .text "python3 -IB .github/scripts/land-command/label.py now")],
  runStep "prepare" [("id", .text "prepare")] [],
  .map [("id", .text "app"), ("if", .text needsPush),
    ("uses", .text "actions/create-github-app-token@64ab729a6294000f5aa4a4bc0b73d1f32bc45510"),
    ("with", .map [("app-id", .text "${{ vars.PR_UPDATER_APP_ID }}"),
      ("private-key", .text "${{ secrets.PR_UPDATER_APP_KEY }}"), ("permission-contents", .text "write"),
      ("permission-workflows", .text "write")])],
  runStep "publish" [("if", .text needsPush)]
    [("LAND_PUSH_TOKEN", .text "${{ steps.app.outputs.token }}")],
  runStep "merge" [] [],
  .map [("if", .text "failure() && !cancelled()"),
    ("env", .map [("GH_TOKEN", .text "${{ github.token }}"), ("MINT_OUTCOME", .text "${{ steps.app.outcome }}")]),
    ("run", .text "python3 -IB .github/scripts/land-command/report.py")]]

/-- The job that can push to main, exactly, but for the names of its steps. -/
private def land : Node := .map [
  ("if", .text (guard "/land")),
  ("environment", .text "trusted"), ("concurrency", .map [("group", .text "land-owner-commands"), ("queue", .text "max")]),
  ("runs-on", .text "ubuntu-24.04"), ("timeout-minutes", .text "120"),
  ("outputs", .map [("conflict", .text "${{ steps.prepare.outputs.conflict }}")]),
  ("permissions", .map [("contents", .text "write"), ("pull-requests", .text "write"),
    ("issues", .text "write"), ("actions", .text "read"), ("checks", .text "read")]), ("steps", steps)]

private def unnamedSteps : Node → Node
  | .map job => .map (job.map fun
    | ("steps", .seq steps) => ("steps", .seq (steps.map fun
      | .map step => .map (step.filter (·.1 != "name"))
      | step => step))
    | entry => entry)
  | job => job

private def ownerOnly (condition : Node) : Bool :=
  match condition with
  | .text text => [guard "/land", guard "/hold", "always() && " ++ guard "/land",
      "always() && " ++ guard "/hold"].contains text
  | _ => false

/-- Any other job, such as one that shows a label, is free in what it runs, but only for the owner's
command, on main's own files, outside Land's queue and the trusted environment, with no secret and no
token that can push. -/
private def harmless (job : Node) : Bool :=
  match job with
  | .map entries =>
    (entries.lookup "if").any ownerOnly &&
    (entries.lookup "permissions").any (same · (.map [("contents", .text "read"),
      ("pull-requests", .text "write"), ("actions", .text "read")])) &&
    entries.all (["if", "needs", "continue-on-error", "runs-on", "timeout-minutes", "permissions",
      "outputs", "env", "steps"].contains ·.1) &&
    !job.leaves.any (fun leaf => match leaf.value with
      | .text text => hasIdentifierCI "secrets" text
      | _ => false) &&
    match entries.lookup "steps" with
    | some (.seq steps) => steps.all fun step => same step checkout || match step with
        | .map keys => keys.all (["id", "name", "if", "continue-on-error", "timeout-minutes", "env",
            "run"].contains ·.1)
        | _ => false
    | _ => false
  | _ => false

/-- A comment starts Land, and so does the end of `land-review.yml`, which says that a review was submitted.
Both run main's own copy of this workflow. An event that runs a PR's copy, such as
`pull_request_review`, never starts it. -/
private def trigger : Node := .map [("issue_comment", .map [("types", .seq [.text "created"])]),
  ("workflow_run", .map [("workflows", .seq [.text "Land review"]), ("types", .seq [.text "completed"])])]

@[no_expose]
def holds (d : Doc) : Bool :=
  keysAt d [] ["name", "run-name", "on", "permissions", "jobs"] && nodeAt d [.key "name"] (.text "Land") &&
  nodeAt d [.key "on"] trigger && nodeAt d [.key "permissions"] (.map []) &&
  match mapAt? d [.key "jobs"] with
  | some jobs => (jobs.lookup "land").any (fun job => same (unnamedSteps job) land) &&
      jobs.all fun (name, job) => name == "land" || harmless job
  | none => false

end MitosGate.Workflow.LandCommandPins
