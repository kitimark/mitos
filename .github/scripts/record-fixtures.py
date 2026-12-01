#!/usr/bin/env python3
import json
import os
import shlex
import subprocess
import sys
import tempfile
from pathlib import Path
from urllib.parse import parse_qs, urlsplit


ROOT = Path(__file__).resolve().parents[2]
GATE = ROOT / ".lake/build/bin/mitos-gate"
REPO = "fixture/ledger"
SHA = "abcdef0123" * 4
BOT = {"id": 42, "login": "mitos-pr-updater[bot]", "type": "Bot"}
OWNER = {"id": 17, "login": "fixture", "type": "User"}
ISSUE = {"number": 7, "pull_request": {"url": "fixture"}}
REPOSITORY = {"full_name": REPO, "owner": OWNER}
STAMP = "2026-11-30T11:00:00Z"
STATUS_URL = f"https://api.github.com/repos/{REPO}/statuses/{SHA}"
ISSUE_URL = f"https://api.github.com/repos/{REPO}/issues/7"


def dump(path, obj):
    path.write_text(json.dumps(obj))


def load(path):
    return json.loads(path.read_text())


def fake_gh():
    args = sys.argv[1:]
    assert args[:2] == ["api", "--method"]
    method, route = args[2:4]
    tmp = Path(os.environ["RUNNER_TEMP"])
    url = urlsplit(route)
    if url.path == "users/mitos-pr-updater%5Bbot%5D":
        assert method == "GET" and os.environ["GH_TOKEN"] in ("fixture-read", "fixture-writer")
        response = BOT
    elif url.path.endswith("/statuses") or method == "POST":
        assert os.environ["GH_TOKEN"] == ("fixture-read" if os.environ.get("GITHUB_EVENT_NAME") == "schedule" else "fixture-writer")
        statuses = load(tmp / "statuses")
        if method == "GET":
            assert url.path == f"repos/{REPO}/commits/{SHA}/statuses"
            query = parse_qs(url.query)
            assert query["per_page"] == ["100"]
            offset = (int(query["page"][0]) - 1) * 100
            response = statuses[offset:offset + 100]
        else:
            assert url.path == f"repos/{REPO}/statuses/{SHA}" and args[4:] == ["--input", "-"]
            payload = json.load(sys.stdin)
            response = dict(payload, url=STATUS_URL, id=len(statuses) + 1, creator=BOT)
            statuses.insert(0, response)
            dump(tmp / "statuses", statuses)
    else:
        assert os.environ["GH_TOKEN"] == "fixture-read" and method == "GET"
        if url.path.endswith("actions/workflows/record.yml/runs"):
            response = load(tmp / "runs")
        elif url.path.endswith("/issues/comments/99"):
            response = load(tmp / "current")
        elif url.path.endswith("/issues/7"):
            response = ISSUE
        elif url.path.endswith("/issues/7/comments"):
            comments = load(tmp / "comments") if (tmp / "comments").exists() else [load(tmp / "current")]
            offset = (int(parse_qs(url.query)["page"][0]) - 1) * 100
            response = comments[offset:offset + 100]
        elif url.path.endswith("/pulls"):
            response = [dict(number=7, url="fixture")]
        elif url.path.endswith("/pulls/7"):
            response = dict(number=7, base=dict(repo=REPOSITORY), head=dict(repo=REPOSITORY, sha=SHA, ref="test"))
        elif url.path.endswith("/activity"):
            assert not (tmp / "no-activity").exists()
            response = [dict(timestamp="2026-11-29T00:00:00Z", activity_type="push", before="0"*40,
                             after=SHA, ref="refs/heads/test", actor=OWNER)]
        else:
            raise AssertionError("unexpected fixture request")
    print(json.dumps(response))


def test(tmp):
    (tmp / "gh").symlink_to(Path(__file__).resolve())
    (tmp / "python3").symlink_to(sys.executable)
    (tmp / "bash").symlink_to("/bin/bash")
    event = tmp / "event"
    out = tmp / "out"
    statuses = tmp / "statuses"
    record = tmp / "record"
    writer = ROOT / ".github/scripts/record-write.sh"
    reader = ROOT / ".github/scripts/record-read.py"
    env = {"PATH": str(tmp), "GITHUB_EVENT_NAME": "issue_comment",
           "GITHUB_REPOSITORY": REPO, "GITHUB_REF": "refs/heads/main", "GITHUB_RUN_ATTEMPT": "1",
           "GITHUB_RUN_NUMBER": "1", "GITHUB_RUN_ID": "100", "GITHUB_REPOSITORY_OWNER": OWNER["login"],
           "GITHUB_REPOSITORY_OWNER_ID": str(OWNER["id"]), "GITHUB_OUTPUT": str(out),
           "GITHUB_EVENT_PATH": str(event), "GH_TOKEN": "fixture-read", "RUNNER_TEMP": str(tmp),
           "RECORD_APP_TOKEN": "fixture-writer"}
    checks = 0

    def run(args, ok=True, cwd=ROOT, **settings):
        nonlocal checks
        r = subprocess.run(args, cwd=cwd, capture_output=True, text=True, timeout=30, env=env | settings)
        assert (r.returncode == 0) == ok, (Path(args[0]).name, r.returncode, r.stderr)
        checks += 1
        return r.stdout.strip()

    def visit(c, name="issue_comment", ok=True, after_capture=None, event_data=None,
              cwd=ROOT, expected_log=None, **settings):
        out.write_text("")
        if event_data is None:
            if name == "schedule":
                event_data = {"schedule":"17 * * * *"}
            elif name == "workflow_dispatch":
                event_data = dict(repository=REPOSITORY, inputs={"comment":"99"})
            else:
                event_data = dict(repository=REPOSITORY, issue=ISSUE, action="created", comment=c)
        dump(event, event_data)
        run([sys.executable, "-I", reader, "capture"], GITHUB_EVENT_NAME=name, **settings)
        if after_capture:
            after_capture()
        log = run([sys.executable, "-I", reader], ok=ok, cwd=cwd, GITHUB_EVENT_NAME=name, **settings)
        if expected_log is not None:
            assert log.splitlines() == expected_log
        if ok:
            return json.loads(out.read_text().removeprefix("plan="))
        assert out.read_text() == ""

    def post(app, body):
        return dict(id=99, created_at=STAMP, updated_at=STAMP, body=body, user=OWNER,
                    performed_via_github_app={"slug": app} if app else None, issue_url=ISSUE_URL)

    dump(statuses, [])
    wire_cases = []
    verdict = dict(v=1, task=7, head=SHA, kind="verdict", actor="fixture-reviewer",
                   model="claude-opus-5-5", effort="xhigh", result="pass")
    for result, state in [("pass","success"), ("fail","failure"), ("hold","error"), ("wordingOnly","success")]:
        dump(record, dict(verdict, result=result))
        fence = run([GATE, "record", "render", "7", "claude", record])
        row = visit(post("claude", fence))[0]
        assert row["state"] == state
        wire_cases.append(row)
    dump(record, dict(v=1, task=7, head=SHA, kind="author", actor="fixture-builder", model=verdict["model"]))
    author = visit(post("claude", run([GATE, "record", "render", "7", "claude", record])))[0]
    assert author["context"] == "mitos/author/claude"
    wire_cases.append(author)
    dump(record, dict(v=1, task=7, head=SHA, kind="author"))
    codex = "chatgpt-codex-connector"
    outside = visit(post(codex, run([GATE, "record", "render", "7", codex, record])))[0]
    assert outside["context"] == "mitos/author/" + codex
    wire_cases.append(outside)
    run([GATE, "record", "render", "8", codex, record], ok=False)
    sample = dict(v=1, task=7, head=SHA, kind="author", model="model-1")
    overhead = len(json.dumps({"a":codex, "m":""}, separators=(",",":")))
    model = "m1" + "x" * (140 - overhead - 2)
    dump(record, sample | {"model":model})
    edge = visit(post(codex, run([GATE, "record", "render", "7", codex, record])))[0]
    assert len(edge["description"]) == 140
    dump(record, sample | {"model":model + "x"})
    run([GATE, "record", "render", "7", codex, record], ok=False)
    assert visit(post(None, "Thanks")) == []
    (tmp / "no-activity").touch()
    assert visit(post(None, "See https://example.com/notes")) == []
    (tmp / "no-activity").unlink()
    for word in ["land","hold"]:
        row = visit(post(None, "/" + word))[0]
        assert row["sha"] == SHA and row["context"] == "mitos/word/" + word
        wire_cases.append(row)
    dump(record, verdict)
    c = post("claude", run([GATE, "record", "render", "7", "claude", record]))
    assert visit(post(None, c["body"])) == []
    expected = visit(c)
    w = expected[0]
    dump(record, w)
    assert run([GATE, "record", "check-write", REPO, "7", "99", record]) == "true"
    run([GATE, "record", "check-write", REPO, "7", "98", record], ok=False)
    run([GATE, "record", "check-write", REPO, "8", "99", record], ok=False)
    dump(record, w | {"extra":True})
    run([GATE, "record", "check-write", REPO, "7", "99", record], ok=False)
    dump(tmp / "current", c)
    missing_app = {k:v for k,v in c.items() if k != "performed_via_github_app"}
    assert visit(missing_app, after_capture=(tmp / "current").unlink) == expected
    dump(tmp / "current", c)
    assert visit(c, "workflow_dispatch") == expected
    assert visit(c, "schedule") == expected
    assert visit(c, "schedule", event_data={"schedule":"17 * * * *", "repository":REPOSITORY}) == expected
    for settings in ({"GITHUB_REPOSITORY_OWNER":""}, {"GITHUB_REPOSITORY_OWNER_ID":"0"},
                     {"GITHUB_REPOSITORY":"ledger"}):
        visit(c, "schedule", ok=False, **settings)
    visit(c, "schedule", ok=False, event_data={"schedule":"17 * * * *", "repository":{}})
    visit(c, ok=False, event_data=dict(issue=ISSUE, action="created", comment=c))
    visit(c, "workflow_dispatch", ok=False, event_data={"inputs":{"comment":"99"}})
    incomplete = json.dumps(dict(v=1, task=7, head=SHA, kind="author"))
    refused = post("claude", "~~~mitos-protocol\n" + incomplete + "\n~~~")
    visit(refused, ok=False)
    dump(tmp / "current", refused)
    visit(refused, "workflow_dispatch", ok=False)
    comments = tmp / "comments"
    dump(comments, [refused | {"id":98}, c])
    assert visit(c, "schedule", expected_log=["Skipped refused record on PR 7, comment 98"]) == expected
    dump(comments, [c, missing_app | {"id":100}])
    visit(c, "schedule", ok=False)
    dump(comments, [c, c | {"user":{"login":"fixture"}, "id":100}])
    visit(c, "schedule", ok=False)
    dump(comments, [c, post(None, "/hold") | {"id":100}])
    (tmp / "no-activity").touch()
    visit(c, "schedule", ok=False)
    (tmp / "no-activity").unlink()
    earlier = "2026-11-28T11:00:00Z"
    dump(comments, [c, post(None, "/hold") | {"id":100, "created_at":earlier, "updated_at":earlier}])
    visit(c, "schedule", ok=False)
    dump(comments, [post(None, "/land " + SHA)])
    assert visit(c, "schedule")[0]["sha"] == SHA
    comments.unlink()
    (tmp / "current").unlink()
    visit(c, "schedule", ok=False)
    dump(tmp / "current", c)
    stub_dir = tmp / "gate-fixture"
    stub = stub_dir / ".lake/build/bin/mitos-gate"
    stub.parent.mkdir(parents=True)
    visit(c, "schedule", cwd=stub_dir, ok=False)
    wrong_state = shlex.quote(json.dumps(w | {"state":"pending"}))
    for script in ["""echo '"refused-record"'; exit 1""", "echo incomplete",
                   """echo '{"sha":"unused"}'""", "echo " + wrong_state]:
        stub.write_text('#!/bin/bash\nif [[ "$2" != witness ]]; then exec ' + shlex.quote(str(GATE))
                        + ' "$@"; fi\n' + script + "\n")
        stub.chmod(0o700)
        visit(c, "schedule", cwd=stub_dir, ok=False)
    dump(tmp / "current", c | {"updated_at":"2026-12-01T11:00:00Z"})
    visit(c, "workflow_dispatch", ok=False)
    assert visit(c, "schedule") == []
    run_no = dict(run_number=2, id=100, status="in_progress")
    predecessor = dict(run_number=1, id=90, status="completed", conclusion="success", run_attempt=1,
                       head_branch="main", event="issue_comment", path=".github/workflows/record.yml")
    dump(tmp / "runs", {"workflow_runs":[run_no, predecessor]})
    assert visit(c, GITHUB_RUN_NUMBER="2") == expected
    dump(tmp / "runs", {"workflow_runs":[run_no]})
    visit(c, ok=False, GITHUB_RUN_NUMBER="2")

    def write(plan, ok=True, path=writer):
        run(["bash", path], RECORD_PLAN=json.dumps(plan), ok=ok)

    dump(statuses, [])
    write(expected)
    write(expected)
    [saved] = load(statuses)
    for wcase in wire_cases:
        dump(statuses, [])
        write([wcase])
        [stored] = load(statuses)
        assert stored["url"] == STATUS_URL and stored["creator"] == BOT
        assert all(stored[k] == v for k,v in wcase.items() if k != "sha")
    backlog = [c | {"id":i} for i in range(1, 130)]
    dump(tmp / "comments", backlog)
    seed = [saved | {"id":i, "target_url":w["target_url"].rsplit("-", 1)[0] + f"-{i}"} for i in range(1, 129)]
    dump(statuses, seed)
    [missing] = visit(c, "schedule")
    assert missing["target_url"].endswith("issuecomment-129")
    dump(statuses, [])
    assert len(visit(c, "schedule")) == 128
    (tmp / "comments").unlink()
    assert all(saved[k] == w[k] for k in ("context","state","target_url","description"))
    foreign = {"creator":{"login":"fixture-ci","id":12}, "description":None, "target_url":None}
    def fold(items, ok=True):
        dump(tmp / "rows", items)
        result = run([GATE, "record", "fold", "7", REPO, "42", tmp / "rows"], ok=ok)
        return json.loads(result) if ok else None

    assert fold([foreign]) == {"number":7,"verdicts":[]}
    assert fold([saved,saved,foreign])["verdicts"][0]["order"] == 99
    fold([saved | {"state":"pending"}], ok=False)
    def prior(n, context):
        return [dict(id=i+1, url=STATUS_URL, context=context, creator={"id":12,"login":"fixture-ci"},
                     target_url=None) for i in range(n)]

    dump(statuses, prior(899, w["context"].upper()) + [dict(id=900, url=STATUS_URL, context="ci")])
    write(expected)
    assert len(load(statuses)) == 901
    dump(statuses, prior(900, w["context"]))
    write(expected, ok=False)
    assert len(load(statuses)) == 900
    write([w | {"description":"x"*141}], ok=False)
    write([w | {"state":"pending"}], ok=False)
    dump(statuses, [])
    valid = writer.read_text()
    changes = [("credential", 'export GH_TOKEN="$RECORD_APP_TOKEN"', ':'),
               ("count", 'if s["context"].lower() == row["context"].lower():', 'if True:'),
               ("description", 'payload = {k:v for k,v in row.items() if k != "sha"}',
                'payload = {k:v for k,v in row.items() if k != "sha"}\n        payload["description"] = payload["description"][:-1]')]
    for name, before, after in changes:
        assert valid.count(before) == 1
        copy = tmp / ("mutant-" + name)
        copy.write_text(valid.replace(before, after))
        dump(statuses, prior(900, "ci") if name == "count" else [])
        write(expected, path=copy, ok=name == "description")
        if name == "description":
            assert load(statuses)[0]["description"] != w["description"]
    print(f"{checks} fixture commands passed, including three isolated writer mutations")


if __name__ == "__main__":
    if Path(sys.argv[0]).name == "gh":
        fake_gh()
    else:
        with tempfile.TemporaryDirectory(prefix="record-fixtures-") as scratch:
            test(Path(scratch))
