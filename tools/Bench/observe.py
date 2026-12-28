"""Linux IO for Bench.Compare. Only the trusted launcher constructs the plan and verdict."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import stat
import subprocess
import sys
import tempfile
import time

# Never inherit Git helpers, user configuration, credentials, Lean paths or open FDs.
ENV = dict(PATH="/usr/bin:/bin", HOME="/nonexistent", GIT_TERMINAL_PROMPT="0",
           GIT_NO_REPLACE_OBJECTS="1", GIT_CONFIG_NOSYSTEM="1", GIT_NO_LAZY_FETCH="1",
           LC_ALL="C")
ROOT = Path.cwd()
PACKAGES = ROOT / "core/.lake/packages"


def git(*args, cwd=ROOT, **extra):
    return subprocess.check_output(["git", *args], cwd=cwd, env=ENV | extra,
                                   stdin=subprocess.DEVNULL)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def snapshot(dest, rev, paths):
    """Only ordinary blobs. No checkout filters, .git, export rules, links or submodules."""
    digest = hashlib.sha256()
    files = git("ls-tree", "-rz", rev, "--", *paths).split(b"\0")[:-1]
    with subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, env=ENV) as proc:
        for line in files:
            meta, name = line.split(b"\t", 1)
            mode, kind, oid = meta.split()
            path = Path(name.decode())
            if (kind != b"blob" or mode not in (b"100644", b"100755") or
                    path.is_absolute() or set(path.parts) & {"..", ".git", ".lake"}):
                raise ValueError("unsafe source tree")
            proc.stdin.write(oid + b"\n")
            proc.stdin.flush()
            found, _, size = proc.stdout.readline().split()
            if found != oid or int(size) > 128 << 20:
                raise ValueError("bad source blob")
            target = dest / path
            target.parent.mkdir(parents=True, exist_ok=True)
            contents = proc.stdout.read(int(size))
            with target.open("xb") as stream:
                stream.write(contents)
            if path.suffix == ".lean":
                digest.update(name + b"\0" + hashlib.sha256(contents).digest())
            if proc.stdout.read(1) != b"\n":
                raise ValueError("short source blob")
        proc.stdin.close()
        if proc.wait():
            raise ValueError("source export failed")
    return digest.hexdigest()


# Reap orphaned worker launchers in the sandbox so wait4 sees their CPU and
# max RSS as well. The direct command supplies the status. The caller enforces
# the wall-time budget from outside this PID namespace.
REAPER = """
import os, sys
child = os.fork()
if child == 0:
    os.execvp(sys.argv[1], sys.argv[1:])
while True:
    try:
        pid, status = os.wait()
    except ChildProcessError:
        break
    if pid == child:
        result = os.waitstatus_to_exitcode(status)
sys.exit(result if result >= 0 else 128 - result)
"""


def sandbox(toolchain, mounts):
    # Only trusted system files, the pinned compiler, prebuilt public libraries and
    # the listed mounts. Workers still enter their own per-file gate sandboxes.
    cmd = ["bwrap", "--die-with-parent", "--new-session", "--unshare-all", "--as-pid-1",
           "--cap-drop", "ALL", "--clearenv", "--proc", "/proc", "--dev", "/dev",
           "--tmpfs", "/tmp", "--dir", "/tmp/home", "--dir", "/var", "--dir", "/root",
           "--dir", "/run/user", "--ro-bind", "/usr", "/usr", "--ro-bind", toolchain, "/lean"]
    for p in ["/bin", "/sbin", "/lib", "/lib64"]:
        if os.path.islink(p):
            cmd += ["--symlink", os.readlink(p), p]
        elif os.path.isdir(p):
            cmd += ["--ro-bind", p, p]
    for source, target, writable in mounts:
        cmd += ["--bind" if writable else "--ro-bind", source, target]
    cmd += ["--setenv", "PATH", "/lean/bin:/usr/bin:/bin", "--setenv", "HOME", "/tmp/home",
            "--setenv", "LAKE_NO_CACHE", "1", "--setenv", "LEAN_NUM_THREADS", "2",
            "--remount-ro", "/", "--chdir", "/src", "--", "prlimit",
            "--core=0:0", "--nproc=4096:4096", "--as=17179869184:17179869184",
            "--fsize=1073741824:1073741824", "--", "/usr/bin/python3", "-I", "-c", REAPER]
    return cmd


def measure(command, limit):
    start = time.monotonic_ns()
    load = os.getloadavg()
    with tempfile.TemporaryFile() as log, subprocess.Popen(
            command, stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT,
            env=ENV, close_fds=True) as child:
        while True:
            done, status, usage = os.wait4(child.pid, os.WNOHANG)
            if done:
                break
            if time.monotonic_ns() - start > limit * 10**9:
                child.kill()
                raise TimeoutError("benchmark command exceeded its budget")
            time.sleep(0.01)
        child.returncode = os.waitstatus_to_exitcode(status)
        wall = (time.monotonic_ns() - start) // 10**6
        log.seek(0)
        data = log.read((16 << 20) + 1)
        if len(data) > 16 << 20:
            raise ValueError("oversized log")
    metrics = dict(status=child.returncode, wallMs=wall, load=load,
                   cpuMs=round((usage.ru_utime + usage.ru_stime) * 1000),
                   peakKiB=usage.ru_maxrss, logSha256=sha(data))
    return metrics, data


def configure_build(src):
    # Match the gate's compiler stack budget (Accept.lean, #673). Dedicated
    # tasks reserve a stack each even with LEAN_NUM_THREADS=2. Only these
    # private copies of the trusted package configurations change.
    for name in ("lakefile.toml", "core/lakefile.toml", "run/lakefile.toml"):
        config = src / name
        config.write_bytes(b'moreLeanArgs = ["--tstack=65536"]\n' + config.read_bytes())


def sources(folder, rev, harness):
    try:
        found = git("rev-parse", "--quiet", "--verify", rev + "^{commit}").strip().decode()
    except subprocess.CalledProcessError:
        raise ValueError(f"{rev} is not a local commit. Fetch it before comparing.") from None
    if found != rev:
        raise ValueError("expected a commit object")
    src = folder / "src"
    # The operator supplies the measured gate and runner revisions, never the
    # toolchain, workspace, packages, benchmark code or workload.
    pins = ["core", "examples/acme", "lean-toolchain", "lake-manifest.json",
            "run/lean-toolchain", "run/lake-manifest.json", "run/repos.tsv"]
    if git("diff-tree", "--no-commit-id", "-r", "--name-only", harness, rev, "--", *pins):
        raise ValueError("revision changes pinned inputs")
    snapshot(src, harness, [*pins, "lakefile.toml", "run/lakefile.toml"])
    configure_build(src)
    program = snapshot(src, rev, ["gate", "run/Product.lean", "run/MitosRun", "run/MitosRun.lean",
                                   # What a scan reads below the root. An older revision has fewer.
                                   "run/lakefile-reviewed.tsv", "run/test-files-reviewed.tsv",
                                   "run/releases-reviewed.tsv"])
    mounts = [(src, "/src", False)]
    for subdir in [".lake", "core/.lake/build", "core/.lake/config", "run/.lake", "workers"]:
        path = folder / subdir
        path.mkdir(parents=True)
        (src / subdir).mkdir(parents=True)
        mounts.append((path, "/src/" + subdir, True))
    (src / "core/.lake/packages").mkdir()
    mounts.append((PACKAGES, "/src/core/.lake/packages", False))
    for package in json.loads((src / "lake-manifest.json").read_bytes())["packages"]:
        if package["type"] != "git":
            continue
        name = package["name"]
        if git("rev-parse", "HEAD", cwd=PACKAGES / name).decode().strip() != package["rev"]:
            raise ValueError("wrong package revision")
        # Never expose a local origin URL or a persisted authentication header.
        config = folder / (name + ".config")
        config.write_text('[remote "origin"]\n  url = ' + package["url"] + '\n')
        mounts.append((config, f"/src/core/.lake/packages/{name}/.git/config", False))
    return mounts, program


def check_plugins(root, expected):
    """List the exported harness plugins, before fetching inputs or running either arm."""
    entries = list((root / "examples/acme/Plugins").iterdir())
    folders = {entry.name for entry in entries if entry.is_dir()}
    files = sorted(entry.name for entry in entries if not entry.is_dir())
    if files != [name + ".lean" for name in expected] or not folders <= {*expected, "Shared"}:
        raise ValueError("the workspace's plugins changed: refresh the benchmark's list and counts")


def build(toolchain, mounts, plugins, record):
    box = sandbox(toolchain, mounts)
    record("gate", box + ["lake", "build", "mitos-gate"], 1800)
    record("runner", box + ["lake", "-d", "run", "build", "mitos"], 1800)
    for plugin in plugins:
        record("worker-" + plugin, box + [".lake/build/bin/mitos-gate", "extract", "select",
               "--plugin", plugin, "--mitos-root", ".", "--workspace", "examples/acme",
               "--cache", "workers", "--", "go.mod"], 1800)


def sample(folder, table, origins):
    dest = folder / "sample"
    dest.mkdir()
    paths = table.decode().splitlines()
    if len(paths) != 192:
        raise ValueError("sample must have 192 source blobs")
    for i, line in enumerate(paths):
        target, name, rev, source, oid = line.split("\t")
        repo = origins / (name + ".git")
        found = git("rev-parse", "--verify", rev + ":" + source, cwd=repo).decode().strip()
        if target != f"f{i:03}.go" or found != oid:
            raise ValueError("sample provenance mismatch")
        (dest / target).write_bytes(git("cat-file", "blob", oid, cwd=repo))
    (dest / "extra.go").write_bytes(b'package app\nimport "example.com/sdk"\n')
    (dest / "go.mod").write_bytes(b"module example.com/sample\nrequire example.com/sdk v1.0.0\n")
    (dest / "deps.toy").write_bytes(b"require left-pad\n")
    workflow = dest / ".github/workflows/test.yml"
    workflow.parent.mkdir(parents=True)
    workflow.write_bytes(b"jobs:\n  test:\n    steps:\n      - uses: actions/checkout@v4\n")
    sdk = folder / "sdk"
    sdk.mkdir()
    (sdk / "go.mod").write_bytes(b"module example.com/sdk\n\ngo 1.22\n")
    lines = ["# name\turl\tcommit\tlicence (SPDX)\n"]
    for repo in [sdk, dest]:
        git("init", "-q", "--object-format=sha1", cwd=repo)
        git("add", ".", cwd=repo)
        stamp = "1000000000 +0000"
        git("-c", "user.name=bench", "-c", "user.email=bench@localhost", "commit", "-qm", "v1",
            cwd=repo, GIT_AUTHOR_DATE=stamp, GIT_COMMITTER_DATE=stamp)
        commit = git("rev-parse", "HEAD", cwd=repo).decode().strip()
        git("clone", "-q", "--bare", repo, folder / "clones" / (repo.name + ".git"))
        lines.append(f"{repo.name}\tfile:///inputs/{repo.name}\t{commit}\tMIT\n")
    return "".join(lines).encode()


def prepare(folder, harness, full, mirror, record):
    repos = git("show", harness + ":run/repos.tsv")
    table = git("show", harness + ":tools/Bench/sample.tsv")
    origins = folder / ("clones" if full else "origins")
    origins.mkdir()
    for line in repos.decode().splitlines():
        if line.startswith("#"):
            continue
        name, url, rev, _ = line.split("\t")
        repo = origins / (name + ".git")
        git("init", "-q", "--bare", repo)
        remote = (Path(mirror).resolve() / repo.name).as_uri() if mirror else url
        record("clone-" + name, ["git", "-C", repo, "-c", "fetch.fsckObjects=true",
               "fetch", "-q", "--no-tags", "--depth=1", "--", remote, rev], 600)
        git("update-ref", "refs/mitos/pin", rev, cwd=repo)
    workload = repos if full else sample(folder, table, origins)
    (folder / "repos.tsv").write_bytes(workload)
    return dict(repos=sha(repos), sample=sha(table), workload=sha(workload))


SUMMARY = re.compile(r"^mitos: (\d+) files, (\d+) failed, (\d+) skipped, (\d+) excluded, "
                     r"(\d+) observations, (\d+) edges, (\d+) unresolved, exit \d+$", re.M)


def report(out, log):
    """The children have exited. Never follow their directories, links or special files.
    The snapshot gives every count but those of the edges and the unresolved observations, which the
    runner derives from it and prints."""
    def read(directory, name):
        fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=directory)
        with os.fdopen(fd, "rb") as stream:
            st = os.fstat(fd)
            if not stat.S_ISREG(st.st_mode) or st.st_size > 128 << 20:
                raise ValueError("invalid output")
            return stream.read()
    directory = os.open(out / "graph", os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        data = read(directory, "snapshot.jsonl")
        answers = read(directory, "answers.txt")
    finally:
        os.close(directory)
    rows = [row for row in map(json.loads, data.splitlines()[1:]) if row["kind"] == "file"]
    given = [row for row in rows if "blob" in row]
    # The snapshot holds observations, and the pinned counts call them facts.
    counts = dict(files=len(given), failed=sum(row["end"] != "read" for row in given),
                  skipped=sum(row["end"] == "skipped" for row in rows),
                  facts=sum(len(row.get("found", [])) for row in given))
    said = [tuple(map(int, found)) for found in SUMMARY.findall(log)]
    if len(said) != 1:
        raise ValueError("incomplete summary")
    [(files, failed, skipped, _, facts, edges, unresolved)] = said
    if counts != dict(files=files, failed=failed, skipped=skipped, facts=facts):
        raise ValueError("the summary is not that of the snapshot")
    return {row["extractor"] for row in given}, dict(
        snapshotSha256=sha(data), answersSha256=sha(answers), edges=edges, unresolved=unresolved, **counts)


def scan(toolchain, mounts, folder, job, full, plugins, record):
    mode = job["mode"]
    box = [(src, target, False) for src, target, _ in mounts]
    box += [(folder / "clones", "/clones", False), (folder / "repos.tsv", "/repos.tsv", False)]
    cmd = ["run/.lake/build/bin/mitos", "scan", "--out", "/out/graph",
           "--clones", "/clones", "--repos", "/repos.tsv", "--worker-cache", "workers", "--jobs", "4"]
    if mode != "first":
        cache = folder / ("results-" + job["side"])
        if mode == "prime":
            cache.mkdir()
        box.append((cache, "/results", True))
        cmd += ["--result-cache", "/results"]
    with tempfile.TemporaryDirectory(dir=folder) as tmp:
        box.append((tmp, "/out", True))
        label = f"{mode}-{job['pair']}-{job['side']}"
        metrics, raw = record(label, sandbox(toolchain, box) + cmd, 7200 if full else 600)
        # What the arm derives from its snapshot, outside the measured scan: every edge with its evidence
        # and every unresolved observation.
        record(label + "-answers", sandbox(toolchain, box) + ["sh", "-c",
               "exec run/.lake/build/bin/mitos graph --snapshot /out/graph/snapshot.jsonl "
               "> /out/graph/answers.txt"], 600)
        text = raw.decode()
        selected, evidence = report(Path(tmp), text)
    phases = [(name, int(ms)) for name, ms in re.findall(r"^mitos: phase (.+): (\d+) ms$", text, re.M)]
    required = ["fetch", "read blobs", "assemble", "write"] + [
        phase + " " + plugin for phase in ["select", "run"] for plugin in plugins]
    if any(sum(key == name for key, _ in phases) != 1 for name in required):
        raise ValueError("incomplete phase log")
    cache = re.findall(r"^mitos: (\w+): (\d+) reused, (\d+) fresh$", text, re.M)
    # ResultCache.run returns immediately on an empty selection. Full has no
    # ToyRequire inputs, but must still contain its select and run phases.
    expected = [] if mode == "first" else [name for name in plugins if name in selected]
    if [name for name, _, _ in cache] != expected:
        raise ValueError("incomplete cache log")
    if cache and sum(int(h) + int(m) for _, h, m in cache) != evidence["files"]:
        raise ValueError("cache size mismatch")
    hits = sum(int(h) for _, h, _ in cache)
    shared = sum(map(int, re.findall(r"^mitos: \w+: (\d+) duplicate inputs shared$", text, re.M)))
    return dict(**metrics, job=job, evidence=evidence, phasesMs=phases, cacheHits=hits,
                cacheByPlugin={k: dict(reused=int(h), fresh=int(m)) for k, h, m in cache},
                duplicateInputs=shared, launches=evidence["files"] - hits - shared)


def checkpoint(dest, stage):
    # The sandbox never mounts dest. Only harness labels and integer statuses
    # go into this single line, never subprocess output or exception messages.
    if not re.fullmatch(r"[A-Za-z0-9 -]{1,96}", stage):
        raise ValueError("invalid benchmark stage")
    tmp = dest / "stage.tmp"
    tmp.write_text(stage + "\n")
    tmp.replace(dest / "stage")


def run(plan, toolchain, dest):
    if os.getuid() == 0:
        raise ValueError("use an unprivileged account")
    harness = git("rev-parse", "HEAD").decode().strip()
    lean = subprocess.check_output([toolchain / "bin/lean", "--githash"], env=ENV).decode().strip()
    if lean != plan["compiler"]:
        raise ValueError("unexpected Lean build")
    if git("diff", "--name-only", harness, "--", "tools/Bench", "lean-toolchain",
           "lakefile.toml", "lake-manifest.json"):
        raise ValueError("use a clean trusted benchmark checkout")
    data = dict(schema="mitos-bench/1", harness=harness, plan=plan,
                host=dict(kernel=platform.release(), machine=platform.machine(),
                          cpus=os.cpu_count(), affinityCpus=len(os.sched_getaffinity(0))),
                steps=[], rows=[])
    dest.mkdir(mode=0o700)

    def save():
        tmp = dest / "observations.tmp"
        tmp.write_text(json.dumps(data, indent=2) + "\n")
        tmp.replace(dest / "observations.json")

    def record(stage, command, limit):
        print(stage, file=sys.stderr, flush=True)
        checkpoint(dest, stage)
        try:
            metrics, log = measure(command, limit)
        except TimeoutError:
            checkpoint(dest, f"{stage} timed out after {limit} seconds")
            raise
        checkpoint(dest, f"{stage} exited {metrics['status']}")
        data["steps"].append(dict(stage=stage, limitSeconds=limit, **metrics))
        save()
        if metrics["status"]:
            # Do not echo arbitrary child output or GitHub command strings.
            raise RuntimeError(f"{stage} failed ({metrics['status']})")
        return metrics, log

    checkpoint(dest, "verify pinned inputs and export sources")
    save()
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp).resolve()
        for path, key in [("run/repos.tsv", "repos"),
                          ("tools/Bench/sample.tsv", "sample")]:
            if sha(git("show", harness + ":" + path)) != plan[key]:
                raise ValueError("unexpected benchmark inputs")
        request = plan["request"]
        full = request["full"]
        arms = {side: sources(folder / side, request[side], harness) for side in ["base", "head"]}
        for side in arms:
            check_plugins(folder / side / "src", plan["plugins"])
        data["toolchain"] = (folder / "base/src/lean-toolchain").read_text().strip()
        start = time.monotonic_ns()
        data["inputs"] = prepare(folder, harness, full, os.getenv("MITOS_BENCH_MIRROR"), record)
        data["prepareMs"] = (time.monotonic_ns() - start) // 10**6
        if data["inputs"]["workload"] != plan["workload"]:
            raise ValueError("unexpected constructed workload")
        for side, (mounts, _) in arms.items():
            build(toolchain, mounts, plan["plugins"],
                  lambda name, *args: record(side + "-" + name, *args))
            # A cache publication failure is normally non-fatal to extraction.
            # Do not silently charge a worker build to the first scan.
            entries = sorted(item.name for item in (folder / side / "workers").iterdir()
                             if re.fullmatch("[0-9a-f]{64}", item.name))
            if len(entries) != len(plan["plugins"]):
                raise ValueError("missing compiled worker cache entries")
            data.setdefault("workerInputs", {})[side] = entries
        for job in plan["schedule"]:
            mounts, program = arms[job["side"]]
            row = scan(toolchain, mounts, folder, job, full, plan["plugins"], record)
            row["programSha256"] = program
            data["rows"].append(row)
            save()
    checkpoint(dest, "check scan evidence in Lean")
    print(json.dumps(data))


if __name__ == "__main__":
    try:
        run(json.loads(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]))
    except (OSError, RuntimeError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"mitos-bench: {error}")
