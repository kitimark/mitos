"""Offline IO probes. A real subprocess supplies bogus but well-formed evidence."""
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import sys
import tempfile
import tomllib

observe = runpy.run_path("tools/Bench/observe.py")
measure, sandbox, scan = [observe[k] for k in ("measure", "sandbox", "scan")]
plugins = json.loads(sys.argv[1])
observe["check_plugins"](Path.cwd(), plugins)
manifest = Path("tools/Bench/sample.tsv").read_bytes()
assert len(manifest.splitlines()) == 192
assert hashlib.sha256(manifest).hexdigest() == "0bee1fdff5b9a60505c217bcefb923dd85cb8d8a51b281e12a9246f346846fd3"


def record(name, cmd, limit):
    result, raw = measure(cmd, limit)
    assert not result["status"], raw
    return result, raw


def refuse_drift(root):
    try:
        observe["check_plugins"](root, plugins)
    except ValueError as error:
        assert "plugins changed" in str(error)
    else:
        raise AssertionError("missed a changed plugin list")


with tempfile.TemporaryDirectory() as temp:
    root = Path(temp)
    for package in [root, root / "core", root / "run"]:
        package.mkdir(exist_ok=True)
        (package / "lakefile.toml").write_text('name = "fixture"\n[leanOptions]\nwarningAsError = true\n')
    observe["configure_build"](root)
    for config in root.rglob("lakefile.toml"):
        assert tomllib.loads(config.read_text()) == dict(
            name="fixture", moreLeanArgs=["--tstack=65536"], leanOptions=dict(warningAsError=True))
    observe["checkpoint"](root, "base-gate exited 1")
    for forged in ["bad\n::error::forged", "@mention", "x" * 97]:
        try:
            observe["checkpoint"](root, forged)
        except ValueError:
            pass
        else:
            raise AssertionError("unsafe stage")
    assert (root / "stage").read_bytes() == b"base-gate exited 1\n"
    source = Path("examples/acme/Plugins")
    shutil.copytree(source, root / source)
    observe["check_plugins"](root, plugins)
    changed = root / source / "GoMod.lean"
    changed.unlink()
    refuse_drift(root)
    shutil.copy(source / "GoMod.lean", changed)
    for folder in ["GoMod", "Shared"]:
        (root / source / folder).mkdir(exist_ok=True)
    observe["check_plugins"](root, plugins)
    (root / source / "Extra").mkdir()
    refuse_drift(root)
    (root / source / "Extra").rmdir()
    shutil.copy(changed, root / source / "Extra.lean")
    refuse_drift(root)

    (root / "clones").mkdir()
    (root / "repos.tsv").write_text("input\n")
    runner = root / "src/run/.lake/build/bin/mitos-run"
    runner.parent.mkdir(parents=True)
    runner.write_text("""#!/usr/bin/python3 -I
import os, sys
from pathlib import Path
assert "OUTSIDE" not in os.environ
assert not Path("/src/.git").exists()
if sys.argv[1:] == ["providers", "/out/graph/snapshot.jsonl"]:
    print("the answers")
    sys.exit()
assert sys.argv[1:] == ["graph", "--out", "/out/graph", "--clones", "/clones", "--repos", "/repos.tsv",
                        "--worker-cache", "workers", "--jobs", "4"]
assert Path("/repos.tsv").read_text() == "input\\n"
try:
    Path("/repos.tsv").write_text("replace")
except OSError:
    pass
else:
    raise RuntimeError("writable inputs")
out = Path("/out/graph")
out.mkdir()
(out / "snapshot.jsonl").write_text('{"kind":"snapshot"}\\n')
for phase in ["fetch", "read blobs", "assemble", "write"] + [
        f"{k} {p}" for k in ["select", "run"] for p in [
            "DeployBinding", "GhaUses", "GoEnv", "GoGrpcClient", "GoGrpcConn", "GoGrpcServer", "GoGrpcStub",
            "GoImport", "GoMod", "LeanImport", "ProtoRpc", "ToyRequire"]]:
    print(f"mitos-run: phase {phase}: 1 ms")
print("mitos-run: 0 files, 0 failed, 0 skipped, 0 excluded, 0 observations, 0 edges, 0 unresolved, exit 0")
""")
    runner.chmod(0o755)
    mounts = [(root / "src", "/src", False)]
    job = dict(mode="first", pair=1, side="base")
    row = scan(Path("/usr"), mounts, root, job, False, plugins, record)
    assert len(row["phasesMs"]) == 28
    assert row["evidence"]["answersSha256"] == hashlib.sha256(b"the answers\n").hexdigest()

    def refuse(rows, log, why):
        out = root / "out"
        (out / "graph").mkdir(parents=True)
        (out / "graph/snapshot.jsonl").write_text("".join(json.dumps(row) + "\n" for row in [{}, *rows]))
        (out / "graph/answers.txt").write_text("")
        try:
            observe["report"](out, log)
        except ValueError as error:
            assert str(error) == why, error
        else:
            raise AssertionError("accepted a bad summary")
        shutil.rmtree(out)

    said = "mitos-run: {} files, 0 failed, 0 skipped, 0 excluded, {} observations, 0 edges, 0 unresolved, exit 0\n"
    given = dict(kind="file", extractor="GoMod", end="read", blob="0", found=[{}])
    refuse([given], "", "incomplete summary")
    refuse([given], said.format(1, 1) * 2, "incomplete summary")
    for files, facts in [(0, 1), (1, 0)]:
        refuse([given], said.format(files, facts), "the summary is not that of the snapshot")
    box = sandbox(Path("/usr"), mounts)
    assert "--as=17179869184:17179869184" in box
    result, _ = measure(box + ["sh", "-c", "exit 17"], 10)
    assert result["status"] == 17
    (root / "graph").symlink_to("src")
    try:
        observe["report"](root, "")
    except NotADirectoryError:
        pass
    else:
        raise AssertionError("followed a linked output directory")
    print(json.dumps(dict(**row, programSha256="fixture")))
