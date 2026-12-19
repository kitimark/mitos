"""Offline IO probes. A real subprocess supplies bogus but well-formed evidence."""
import hashlib
import json
from pathlib import Path
import runpy
import tempfile

observe = runpy.run_path("tools/Bench/observe.py")
measure, sandbox, scan = [observe[k] for k in ("measure", "sandbox", "scan")]
plugins = ["GhaUses", "GoEnv", "GoImport", "GoMod", "ToyRequire"]
manifest = Path("tools/Bench/sample.tsv").read_bytes()
assert len(manifest.splitlines()) == 192
assert hashlib.sha256(manifest).hexdigest() == "0bee1fdff5b9a60505c217bcefb923dd85cb8d8a51b281e12a9246f346846fd3"


def record(name, cmd, limit):
    result, raw = measure(cmd, limit)
    assert not result["status"], raw
    return result, raw


with tempfile.TemporaryDirectory() as temp:
    root = Path(temp)
    (root / "clones").mkdir()
    (root / "repos.tsv").write_text("input\n")
    runner = root / "src/run/.lake/build/bin/mitos-run"
    runner.parent.mkdir(parents=True)
    runner.write_text("""#!/usr/bin/python3 -I
import os, sys
from pathlib import Path
assert "OUTSIDE" not in os.environ
assert not Path("/src/.git").exists()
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
(out / "graph.json").write_text('{"files":[],"facts":[],"edges":[],"unresolved":[],"skipped":[],"refused":[]}')
(out / "graph.md").write_text("not the reference")
for phase in ["fetch", "read blobs", "assemble", "write"] + [
        f"{k} {p}" for k in ["select", "run"] for p in ["GhaUses", "GoEnv", "GoImport", "GoMod", "ToyRequire"]]:
    print(f"mitos-run: phase {phase}: 1 ms")
""")
    runner.chmod(0o755)
    mounts = [(root / "src", "/src", False)]
    job = dict(mode="first", pair=1, side="base")
    row = scan(Path("/usr"), mounts, root, job, False, plugins, record)
    assert len(row["phasesMs"]) == 14
    box = sandbox(Path("/usr"), mounts)
    result, _ = measure(box + ["sh", "-c", "exit 17"], 10)
    assert result["status"] == 17
    (root / "graph").symlink_to("src")
    try:
        observe["report"](root)
    except NotADirectoryError:
        pass
    else:
        raise AssertionError("followed a linked report directory")
    print(json.dumps(dict(**row, programSha256="fixture")))
