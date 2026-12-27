#!/usr/bin/env python3
"""Gives fresh agents the same question with different tools, and counts their tokens.

    agents.py <bench folder> <out.jsonl> <runs>

The bench folder holds `argo-cd/`, `mitos/`, `tools-today/mitos` and `tools-new/mitos`. An agent has a
one-line system prompt and Bash, no settings, skills or MCP servers. Only the line about the tool differs.
"""
import concurrent.futures as F, json, os, subprocess, sys

bench, out, runs = sys.argv[1], sys.argv[2], int(sys.argv[3])
TAIL = " Your final answer must be only the list, one per line, with no other text."
QUESTIONS = {
    "get": ("argo-cd", "I am about to change the gRPC server method `Server.Get` in server/application/application.go (line 792). "
            "List every production call site whose gRPC call is answered by that method, as path:line. Leave out _test.go files, "
            "test/, mocks and generated files (*.pb.go, *.pb.gw.go)." + TAIL),
    "manifest": ("argo-cd", "I am about to change the gRPC server method `Service.GenerateManifest` in reposerver/repository/repository.go "
                 "(line 652). List every production call site whose gRPC call is answered by that method, as path:line. Leave out _test.go "
                 "files, test/, mocks and generated files (*.pb.go, *.pb.gw.go)." + TAIL),
    "resolve": ("mitos", "I am about to change `Mitos.Impl.Rules.resolve` in core/Mitos/Impl/Rules/Resolve.lean. List the fully qualified "
                "name of every declaration under core/ and run/ whose statement, body or proof directly uses that constant, also when a "
                "proof uses it without naming it." + TAIL),
}
BASE = "You investigate a code base, read-only, in the current folder. Stay in it. Do not build, change files or use the network."
ARMS = {
    "search": "",
    "today": " Besides the usual commands you have `mitos trace <path>:<line>:<name>` (the gRPC operation of the call of <name> at this "
             "line, and what serves it) and `mitos impact <path>` (the Lean modules that depend on this file).",
    "new": " Besides the usual commands you have `mitos callers <path>:<line>` (the gRPC calls that reach the method defined there), "
           "`mitos handler <path>:<line>` (the method that answers the gRPC call there) and `mitos uses <path>:<line>` or "
           "`mitos uses <full name>` (the uses of a definition).",
}


def run(job):
    n, q, arm = job
    repo, text = QUESTIONS[q]
    path = os.environ["PATH"] + (f":{bench}/tools-{arm}" if ARMS[arm] else "")
    r = subprocess.run(["claude", "-p", text, "--system-prompt", BASE + ARMS[arm], "--tools", "Bash", "--allowedTools", "Bash",
                        "--strict-mcp-config", "--setting-sources", "", "--disable-slash-commands", "--no-session-persistence",
                        "--output-format", "stream-json", "--verbose"], cwd=f"{bench}/{repo}", env={**os.environ, "PATH": path},
                       stdin=subprocess.DEVNULL, text=True, capture_output=True, timeout=600)
    calls, tools, end = {}, [], {}
    for l in r.stdout.split("\n"):
        if not l.startswith("{"):
            continue
        m = json.loads(l)
        if m["type"] == "assistant":
            u = m["message"]["usage"]
            calls[m["message"]["id"]] = u["input_tokens"] + u["cache_read_input_tokens"] + u["cache_creation_input_tokens"]
            tools += [b["input"].get("command", "") for b in m["message"]["content"] if b["type"] == "tool_use"]
        elif m["type"] == "result":
            end = m
    c = list(calls.values()) or [0]
    return {"q": q, "arm": arm, "run": n, "start": c[0], "end": c[-1], "input_sum": sum(c),
            "output": end.get("usage", {}).get("output_tokens"), "tools": tools, "ms": end.get("duration_ms"),
            "usd": end.get("total_cost_usd"), "models": list(end.get("modelUsage", {})), "answer": end.get("result"),
            "error": r.stderr[-300:]}


jobs = [(n, q, a) for n in range(runs) for q in QUESTIONS for a in ARMS]
with F.ThreadPoolExecutor(4) as p, open(out, "a") as f:
    for x in p.map(run, jobs):
        f.write(json.dumps(x) + "\n")
        f.flush()
