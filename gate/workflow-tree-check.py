import json
import pathlib
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import workflow_tree

ROOT = pathlib.Path(__file__).resolve().parent.parent
FIXTURES = ROOT / "gate/workflow-fixtures"
BIN = pathlib.Path(sys.argv[1]).resolve()


def flatten(node):
    pending, result = [(node, [])], []
    while pending:
        node, path = pending.pop()
        if type(node) is str:
            result.append({"path": path, "value": node})
        elif not node:
            result.append({"path": path, "value": type(node)()})
        else:
            items = list(node.items() if type(node) is dict else enumerate(node))
            pending.extend((child, path + [key]) for key, child in reversed(items))
    return result


def workflows(root):
    folder = root / ".github/workflows"
    return sorted(folder.glob("*.yml")) + sorted(folder.glob("*.yaml"))


def refused(file):
    try:
        workflow_tree.load(file, BIN)
    except workflow_tree.Refused:
        return True
    return False


def invoke(verb, file):
    out = subprocess.run([str(BIN), "workflow", verb, str(file)], capture_output=True,
                         text=True, timeout=20)
    assert "PANIC" not in out.stderr, (file, out.stderr)
    return out


cases = json.loads((FIXTURES / "cases.json").read_text())
with tempfile.TemporaryDirectory(prefix="workflow-tree-fixtures-") as tmp:
    tmp = pathlib.Path(tmp)
    for case in cases:
        file = FIXTURES / case["file"] if "file" in case else tmp / (case["name"] + ".yml")
        if "source" in case:
            file.write_text(case["source"])
        if "leaves" in case:
            assert flatten(workflow_tree.load(file, BIN)) == case["leaves"], (case["name"], "tree")
        else:
            assert refused(file), (case["name"], "tree")
for leaves in [
    [{"path": ["a"], "value": "x"}, {"path": ["a"], "value": "y"}],
    [{"path": ["a"], "value": "x"}, {"path": ["a", "b"], "value": "y"}],
    [{"path": ["a"], "value": []}, {"path": ["a", 0], "value": "y"}],
    [{"path": ["a", 1], "value": "x"}],
    [{"path": ["a", 0], "value": "x"}, {"path": ["a", 0], "value": "y"}],
    [{"path": ["a", 0], "value": "x"}, {"path": ["a", "k"], "value": "y"}],
    [{"path": [0], "value": "x"}],
    [{"path": [], "value": "x"}],
    [{"path": [], "value": []}],
    [{"path": ["a"], "value": "x"}, {"path": [], "value": {}}],
    [{"path": [], "value": {}}, {"path": ["a"], "value": "x"}],
    [{"path": ["a"], "value": 1}],
    [{"path": ["a"], "value": {"b": "c"}}],
    [{"path": ["a"], "value": {}}, {"path": ["a", "b"], "value": "y"}],
    [{"path": [], "value": {}}, {"path": [], "value": {}}],
    [{"path": ["a"], "value": 0}],
    [{"path": ["a"], "value": None}],
]:
    try:
        workflow_tree.tree(leaves)
    except ValueError:
        continue
    raise AssertionError(("malformed leaves built a tree", leaves))
assert workflow_tree.tree([{"path": [], "value": {}}]) == {}
with tempfile.TemporaryDirectory(prefix="workflow-tree-") as tmp:
    tmp = pathlib.Path(tmp)
    source = tmp / "source.yml"
    source.write_text("a: x\n")
    assert workflow_tree.load(source, BIN) == {"a": "x"}
    for name, body in [("warns", 'echo \'{"path":["a"],"value":"x"}\'; echo warning >&2'),
                       ("fails", 'echo \'{"path":["a"],"value":"x"}\'; exit 3')]:
        stub = tmp / name
        stub.write_text("#!/bin/sh\n" + body + "\n")
        stub.chmod(0o755)
        try:
            workflow_tree.load(source, stub)
        except workflow_tree.Refused:
            continue
        raise AssertionError((name, "stub reader output was accepted"))
    rootless = tmp / "rootless"
    rootless.write_text("#!/bin/sh\necho '{\"path\":[],\"value\":\"x\"}'\n")
    rootless.chmod(0o755)
    for script, extra in [("workflow-differential.py", []),
                          ("workflow-resource-benchmark.py",
                           ["--output", str(tmp / "benchmark"), "--family", "plain-scalar"])]:
        out = subprocess.run([sys.executable, "-I", str(ROOT / "gate" / script), "--bin", str(rootless), *extra],
                             capture_output=True, text=True, timeout=60)
        assert out.returncode != 0 and "root is not a mapping" in out.stderr, (script, out)
    sandbox = tmp / "discovery"
    (sandbox / ".github/workflows").mkdir(parents=True)
    (sandbox / ".github/workflows/two.yaml").write_text("a: x\n")
    assert [file.name for file in workflows(sandbox)] == ["two.yaml"]
    (sandbox / ".github/workflows/one.yml").write_text("a: x\n")
    assert [file.name for file in workflows(sandbox)] == ["one.yml", "two.yaml"]
live = workflows(ROOT)
for file in live + [ROOT / ".github/actions/setup/action.yml"]:
    dumped = invoke("leaves", file)
    assert dumped.returncode == 0 and not dumped.stderr, (file.name, dumped.stderr)
    expected = [json.loads(line) for line in dumped.stdout.splitlines()]
    assert flatten(workflow_tree.load(file, BIN)) == expected, (file.name, "tree")
    print(f"workflow {file.name}: {len(expected)} leaves, tree equal")
print(f"workflow_tree tests passed ({len(cases)} fixtures, the malformed lists, the stub readers, "
      f"{len(live) + 1} live files)")
