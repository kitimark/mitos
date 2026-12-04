import hashlib
from pathlib import Path

from land_github_api import Refused
from land_local_git import valid_commit_id
from land_worker import Checks, positive_id


WORKFLOW = ".github/workflows/land-candidate.yml"
TEMPLATE = Path(__file__).resolve().parents[1] / "labs/land/candidate.yml"
GATE = "land-lab-gate"


def require(condition):
    if not condition:
        raise ValueError("unconfirmed lab check")


def same_id(actual, expected):
    return positive_id(actual) and actual == expected


def single(page, field):
    rows = page[field]
    require(type(page["total_count"]) is int and page["total_count"] == 1 and isinstance(rows, list) and len(rows) == 1)
    return rows[0]


def workflow_blob():
    content = TEMPLATE.read_bytes()
    return hashlib.sha1(f"blob {len(content)}\0".encode() + content).hexdigest()


def pinned_tree(lab, revision, blob):
    commit = lab.get(f"git/commits/{revision}")
    require(commit["sha"] == revision)
    tree = commit["tree"]["sha"]
    require(valid_commit_id(tree))
    listing = lab.get(f"git/trees/{tree}?recursive=1")
    require(listing["sha"] == tree and listing["truncated"] is False)
    entries = [e for e in listing["tree"] if e["path"] == WORKFLOW]
    require(len(entries) == 1 and entries[0]["type"] == "blob" and entries[0]["mode"] == "100644"
            and entries[0]["sha"] == blob)
    return tree


def associated(row, lab, pull):
    refs = row["pull_requests"]
    if not isinstance(refs, list) or len(refs) != 1:
        return False
    pr = refs[0]
    return (same_id(pr["number"], pull.pr)
            and pr["head"]["ref"] == pull.ref and pr["head"]["sha"] == pull.head
            and same_id(pr["head"]["repo"]["id"], lab.id) and same_id(pr["base"]["repo"]["id"], lab.id)
            and pr["base"]["sha"] == pull.base and pr["base"]["ref"] == "main")


def latest(lab, pull, workflow_id):
    path = f"actions/workflows/{workflow_id}/runs?event=pull_request&head_sha={pull.head}&per_page=1"
    page = lab.get(path)
    rows = page["workflow_runs"]
    require(positive_id(page["total_count"]) and isinstance(rows, list) and len(rows) == 1)
    run = rows[0]
    require(same_id(run["workflow_id"], workflow_id) and run["path"] == WORKFLOW and run["event"] == "pull_request"
            and same_id(run["repository"]["id"], lab.id) and same_id(run["head_repository"]["id"], lab.id)
            and run["head_sha"] == pull.head and run["head_branch"] == pull.ref and associated(run, lab, pull)
            and run["status"] == "completed" and run["conclusion"] in ("success", "failure")
            and all(positive_id(run[k]) for k in ("id", "run_attempt", "check_suite_id")))
    return run["id"], run["run_attempt"], run["check_suite_id"], run["conclusion"]


def tested_workflow(job, pull, conclusion):
    prefix = f"Bind {pull.pr} {pull.base} {pull.head} "
    steps = job["steps"]
    checkouts = [s for s in steps if s["name"] == "Check out the candidate"]
    bindings = [s for s in steps if s["name"].startswith(prefix)]
    tests = [s for s in steps if s["name"] == "Test sample.txt"]
    require(len(checkouts) == len(bindings) == len(tests) == 1)
    checkout, binding, test = checkouts[0], bindings[0], tests[0]
    require(checkout["status"] == binding["status"] == test["status"] == "completed"
            and checkout["conclusion"] == binding["conclusion"] == "success" and test["conclusion"] == conclusion
            and positive_id(checkout["number"]) and same_id(binding["number"], checkout["number"] + 1)
            and same_id(test["number"], binding["number"] + 1))
    revision = binding["name"][len(prefix):]
    require(valid_commit_id(revision))
    return revision


def read_checks(lab, pull):
    pending = Checks(pull.pr, pull.base, pull.head, "", "pending")
    try:
        require(valid_commit_id(pull.head) and valid_commit_id(pull.base) and positive_id(pull.pr))
        flow = lab.get("actions/workflows/land-candidate.yml")
        require(flow["path"] == WORKFLOW and flow["state"] == "active" and positive_id(flow["id"]))
        observation = latest(lab, pull, flow["id"])
        run_id, attempt, suite, result = observation
        job = single(lab.get(f"actions/runs/{run_id}/attempts/{attempt}/jobs?per_page=2"), "jobs")
        check = single(lab.get(f"commits/{pull.head}/check-runs?check_name={GATE}&filter=latest&per_page=2"), "check_runs")
        require(job["name"] == check["name"] == GATE and positive_id(job["id"]) and same_id(check["id"], job["id"])
                and same_id(job["run_id"], run_id) and same_id(job["run_attempt"], attempt) and job["head_branch"] == pull.ref
                and job["labels"] == ["ubuntu-24.04"] and type(job["runner_group_id"]) is int
                and job["runner_group_id"] == 0 and job["runner_group_name"] == "GitHub Actions"
                and job["head_sha"] == check["head_sha"] == pull.head
                and job["status"] == check["status"] == "completed" and job["conclusion"] == check["conclusion"] == result
                and same_id(check["app"]["id"], 15368) and check["app"]["slug"] == "github-actions"
                and same_id(check["check_suite"]["id"], suite) and associated(check, lab, pull)
                and check["details_url"] == f"https://github.com/{lab.repo}/actions/runs/{run_id}/job/{job['id']}")
        workflow_revision = tested_workflow(job, pull, result)
        blob = workflow_blob()
        candidate_tree = pinned_tree(lab, pull.head, blob)
        pinned_tree(lab, pull.base, blob)
        if workflow_revision != pull.head:
            merge = lab.get(f"git/commits/{workflow_revision}")
            require(merge["sha"] == workflow_revision and merge["tree"]["sha"] == candidate_tree
                    and [p["sha"] for p in merge["parents"]] == [pull.base, pull.head])
        delta = lab.get(f"compare/{pull.base}...{pull.head}?per_page=1")
        require(delta["status"] == "ahead" and delta["merge_base_commit"]["sha"] == pull.base)
        require(lab.pull(pull.pr) == pull and latest(lab, pull, flow["id"]) == observation)
        return Checks(pull.pr, pull.base, pull.head, pull.head, result)
    except (KeyError, TypeError, ValueError, AttributeError, Refused):
        return pending
