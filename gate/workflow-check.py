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


def check(case, file):
    parsed = invoke("parse", file)
    dumped = invoke("leaves", file)
    assert not parsed.stdout, (case["name"], parsed.stdout)
    if "leaves" in case:
        assert parsed.returncode == dumped.returncode == 0, (case["name"], parsed.stderr, dumped.stderr)
        assert not parsed.stderr and not dumped.stderr, (case["name"], parsed.stderr, dumped.stderr)
        actual = [json.loads(line) for line in dumped.stdout.splitlines()]
        assert actual == case["leaves"], (case["name"], actual, case["leaves"])
        assert flatten(workflow_tree.load(file, BIN)) == actual, (case["name"], "tree")
    else:
        assert parsed.returncode == dumped.returncode == 1, (case["name"], parsed.returncode,
                                                            parsed.stderr, dumped.returncode, dumped.stderr)
        assert not dumped.stdout, (case["name"], dumped.stdout)
        assert parsed.stderr == dumped.stderr, (case["name"], parsed.stderr, dumped.stderr)
        if "refusal" in case:
            assert parsed.stderr == str(file) + case["refusal"] + "\n", (case["name"], parsed.stderr)
        else:
            assert case["refusal_contains"] in parsed.stderr, (case["name"], parsed.stderr)
        assert refused(file), (case["name"], "tree")


cases = json.loads((FIXTURES / "cases.json").read_text())
with tempfile.TemporaryDirectory(prefix="workflow-test-") as tmp:
    tmp = pathlib.Path(tmp)
    for case in cases:
        file = FIXTURES / case["file"] if "file" in case else tmp / (case["name"] + ".yml")
        if "source" in case:
            file.write_text(case["source"])
        check(case, file)
    ci = (ROOT / ".github/workflows/ci.yml").read_text()
    for char in ["\r", "\t", "\x85", "\u2028", "\u2029"]:
        file = tmp / "control.yml"
        file.write_bytes((ci + "\n# control" + char + "\n").encode())
        check({"name": "copied-control", "refusal_contains": "outside LF and printable ASCII"}, file)
    file = tmp / "copied-block.yml"
    file.write_text(ci + "\n# x: |\nshapeA: plain\nshapeB:\n  - name: |\n    run: echo ok\n")
    check({"name": "copied-block", "refusal_contains": "empty block scalar"}, file)
    file = tmp / "copied-escape.yml"
    file.write_text(ci + 'run: "echo ${{ \\x6eeeds.decide.outputs.pr }}"\n')
    parsed = invoke("parse", file)
    assert parsed.returncode == 0 and not parsed.stdout and not parsed.stderr, parsed
    dumped = invoke("leaves", file)
    assert dumped.returncode == 0 and not dumped.stderr, dumped
    assert {"path": ["run"], "value": "echo ${{ needs.decide.outputs.pr }}"} in [
        json.loads(line) for line in dumped.stdout.splitlines()]
    for verb in ["parse", "leaves"]:
        missing = invoke(verb, tmp / "missing.yml")
        assert missing.returncode == 2 and not missing.stdout and "workflow: cannot read" in missing.stderr
        invalid = tmp / "invalid-utf8.yml"
        invalid.write_bytes(b"a: \xff\n")
        out = invoke(verb, invalid)
        assert out.returncode == 2 and not out.stdout and "workflow: cannot read" in out.stderr
    for args in [[], ["parse"], ["leaves"], ["other", "missing"], ["parse", "one", "two"]]:
        out = subprocess.run([str(BIN), "workflow", *args], capture_output=True, text=True, timeout=20)
        assert out.returncode == 2 and not out.stdout and "usage:" in out.stderr, (args, out)
        assert "PANIC" not in out.stderr, (args, out.stderr)
    cap = tmp / "cap.yml"
    cap.write_text("a: " + "x" * 65533)
    parsed = invoke("parse", cap)
    assert parsed.returncode == 0 and not parsed.stdout and not parsed.stderr, parsed
    cap.write_text('a: "' + "[" * 1024 + '"\n')
    parsed = invoke("parse", cap)
    assert parsed.returncode == 0 and not parsed.stdout and not parsed.stderr, parsed
    structure_cases = [
        ("compact-at-budget", "a:\n" + "- " * 2047 + "x\n",
         {"leaves": [{"path": ["a"] + [0] * 2047, "value": "x"}]}),
        ("compact-over-budget", "a:\n" + "- " * 2048 + "x\n",
         {"refusal": ": refused: 2049 structural characters exceeds 2048"}),
        ("compact-under-byte-cap", "a:\n" + "- " * 32765 + "x\n",
         {"refusal": ": refused: 32766 structural characters exceeds 2048"}),
        ("compact-over-byte-cap", "a:\n" + "- " * 32766 + "x\n",
         {"refusal": ": refused: 65537 bytes exceeds 65536"}),
        ("flat-flow-at-budget", "a: [" + ",".join(["x"] * 2047) + "]\n",
         {"leaves": [{"path": ["a", i], "value": "x"} for i in range(2047)]}),
        ("flat-flow-over-budget", "a: [" + ",".join(["x"] * 2048) + "]\n",
         {"refusal": ": refused: 2049 structural characters exceeds 2048"}),
        ("mixed-structure-over-budget", "a:\n" + "- " * 1024 + "[" * 1024 + "x" + "]" * 1024,
         {"refusal": ": refused: 2049 structural characters exceeds 2048"}),
        ("mixed-structure-at-budget", "a:\n" + "- " * 2046 + "[x]\n",
         {"leaves": [{"path": ["a"] + [0] * 2047, "value": "x"}]}),
        ("multiline-sequence-over-budget", "a:\n" + "- x\n" * 2048,
         {"refusal": ": refused: 2049 structural characters exceeds 2048"}),
        ("multiline-mapping-over-budget", "".join(f"k{i}: x\n" for i in range(2049)),
         {"refusal": ": refused: 2049 structural characters exceeds 2048"}),
        ("multiline-explicit-keys-over-budget", "? x\n" * 2049,
         {"refusal": ": refused: 2049 structural characters exceeds 2048"}),
        ("structure-before-parse", "- " * 2049 + "'",
         {"refusal": ": refused: 2049 structural characters exceeds 2048"}),
        ("char-before-structure", "a:\n\t" + "- " * 2049,
         {"refusal": ":2: refused: character U+0009 outside LF and printable ASCII"}),
        ("openers-before-structure", "[" * 1025 + "-" * 2049,
         {"refusal": ": refused: 1025 opening brackets exceeds 1024"}),
        ("directive-before-structure", "%FOO\na: " + "-" * 2049,
         {"refusal": ": refused: directive"}),
    ]
    for marker in "-?:,":
        for prefix, suffix in [('a: "', '"\n'), ("a: '", "'\n"), ("a: |\n  ", "\n"), ("a: x\n# ", "\n")]:
            structure_cases.append(("raw-punctuation-data", prefix + marker * 2048 + suffix,
                                    {"refusal": ": refused: 2049 structural characters exceeds 2048"}))
        structure_cases.append(("quoted-punctuation-at-budget", 'a: "' + marker * 2047 + '"\n',
                                {"leaves": [{"path": ["a"], "value": marker * 2047}]}))
    assert len(structure_cases[2][1].encode()) == 65535
    for name, source, expected in structure_cases:
        file = tmp / (name + ".yml")
        file.write_text(source)
        check({"name": name, **expected}, file)
    def work(source):
        return sum(i for i, byte in enumerate(source.encode(), 1) if byte == 10)

    def work_refusal(source):
        return {"refusal": f": refused: cumulative line-prefix bytes {work(source)} exceeds 16777216"}

    work_cases = []
    for delta in [-1, 0, 1]:
        source = "a: x\n" + "\n" * 5786 + "#" + "x" * (697 + delta) + "\n"
        assert work(source) == 16777216 + delta
        expected = {"leaves": [{"path": ["a"], "value": "x"}]} if delta <= 0 else work_refusal(source)
        work_cases.append((f"work-boundary-{delta}", source, expected))
    for name, source in [
        ("blank", "a: x\n" + "\n" * 6000),
        ("comments", "# x\n" * 3000 + "a: x\n"),
        ("plain", "a: " + "x" * 50000 + "\n" + " x\n" * 400),
        ("single", "a: '" + "x" * 50000 + "\n" + " x\n" * 400 + " x'\n"),
        ("double", 'a: "' + "x" * 50000 + "\n" + " x\n" * 400 + ' x"\n'),
        ("escaped", 'a: "' + "x" * 50000 + "\\\n" + " x\\\n" * 400 + ' x"\n'),
        ("literal", "a: |\n " + "x" * 50000 + "\n" + " x\n" * 400),
        ("folded", "a: >\n " + "x" * 50000 + "\n" + " x\n" * 400),
        ("multiple-scalars", "a: " + "x" * 25000 + "\n" + " x\n" * 225 + "b: " + "x" * 25000 + "\n" + " x\n" * 225),
        ("root", "x\n" * 4096),
        ("root-single", "'" + "x\n" * 4095 + "x'\n"),
        ("root-double", '"' + "x\n" * 4095 + 'x"\n'),
        ("document-ends", "...\n" * 3000),
        ("compact-and-ends", "a:\n" + "- " * 2047 + "x\n" + "...\n" * 2500),
        ("malformed", "a: '" + "x" * 50000 + "\n" + " x\n" * 400),
        ("anchor", "a: &x b\n" + "\n" * 6000),
        ("duplicate", "a: x\na: y\n" + "\n" * 6000),
        ("comment-expression", "a: x # ${{ x }}\n" + "\n" * 6000),
        ("created-expression", 'a: "\\x24{{"\n' + "\n" * 6000),
    ]:
        assert work(source) > 16777216 and len(source.encode()) <= 65536, name
        work_cases.append(("work-over-" + name, source, work_refusal(source)))
    over = "a: x\n" + "\n" * 5786 + "#" + "x" * 698 + "\n"
    work_cases.extend([
        ("work-short-many-lines", "a: x\n" + "\n" * 1024,
         {"leaves": [{"path": ["a"], "value": "x"}]}),
        ("work-unterminated-last-line", "a: x\n" + "\n" * 1024 + "# tail",
         {"leaves": [{"path": ["a"], "value": "x"}]}),
        ("work-root-last", "x\n" * 4095, {"refusal": ": refused: root is not a mapping"}),
        ("work-blanks-last", "\n" * 5792, {"refusal": ": refused: expected one document, found 0"}),
        ("work-blanks-first", "\n" * 5793, work_refusal("\n" * 5793)),
        ("bytes-before-work", over + "x" * (65537 - len(over)),
         {"refusal": ": refused: 65537 bytes exceeds 65536"}),
        ("char-before-work", over + "\t",
         {"refusal": ":5789: refused: character U+0009 outside LF and printable ASCII"}),
        ("openers-before-work", 'a: "' + "[" * 1025 + '"\n' + over,
         {"refusal": ": refused: 1025 opening brackets exceeds 1024"}),
        ("directive-before-work", "%FOO\n" + over, {"refusal": ": refused: directive"}),
        ("structure-before-work", "a: " + "-" * 2048 + "\n" * 6000,
         {"refusal": ": refused: 2049 structural characters exceeds 2048"}),
        ("work-within-anchor", "a: &x b\n" + "\n" * 1024, {"refusal": ": refused at a: anchor"}),
        ("work-within-duplicate", "a: x\na: y\n" + "\n" * 1024,
         {"refusal": ": refused at a: duplicate key a (ignoring ASCII case)"}),
        ("work-within-comment-expression", "a: x # ${{ x }}\n" + "\n" * 1024,
         {"refusal": ":1: refused: ${{ in a comment"}),
        ("work-within-created-expression", 'a: "\\x24{{"\n' + "\n" * 1024,
         {"refusal": ": refused: expression count differs (text 0, leaves 1)"}),
        ("work-within-preserved-expression", "a: ${{ x }}\n" + "\n" * 1024,
         {"leaves": [{"path": ["a"], "value": "${{ x }}"}]}),
    ])
    for name, source, expected in work_cases:
        file = tmp / (name + ".yml")
        file.write_text(source)
        check({"name": name, **expected}, file)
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
assert {"ci.yml", "nightly.yml", "clear-needs-rebase.yml", "land-protection.yml", "record.yml",
        "update-prs.yml", "owner-ping.yml", "land-command.yml"} <= {file.name for file in live}
for file in live + [ROOT / ".github/actions/setup/action.yml"]:
    parsed = invoke("parse", file)
    dumped = invoke("leaves", file)
    assert parsed.returncode == dumped.returncode == 0, (file.name, parsed.stderr, dumped.stderr)
    assert not parsed.stdout and not parsed.stderr and not dumped.stderr, (file.name, parsed, dumped.stderr)
    expected = [json.loads(line) for line in dumped.stdout.splitlines()]
    assert flatten(workflow_tree.load(file, BIN)) == expected, (file.name, "tree")
    print(f"workflow {file.name}: {len(expected)} leaves, tree equal")
print(f"workflow tests passed ({len(cases)} fixtures, {len(structure_cases)} structure cases, {len(work_cases)} line-work cases, both verbs, boundaries and live workflows)")
