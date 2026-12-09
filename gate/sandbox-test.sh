#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
lake build mitos-gate >/dev/null
# ---- Layer 2, part 1: the launch checks of the printed command's front step, run under the real
# tools, and the checks of the `gate/author-sandbox.sh` wrapper. The printed command's text, the
# printer's refusals and the file-system refusals are the cases of `Suite.SandboxArgv` in
# `lake test` (#932). The enforcement probes are the `SandboxProbes` suite of `lake test`; part 2,
# below, is only the end-to-end accept.
python3 -I - <<'PY'
import os
import pty
from pathlib import Path
import shutil
import subprocess
import tempfile

root = Path.cwd()
gate = root / ".lake/build/bin/mitos-gate"
prefix = [gate, "sandbox", "argv"]
passed = 0

def check(name, condition, detail=""):
    global passed
    if not condition:
        raise SystemExit(f"FAIL {name}: {detail}")
    passed += 1
    print(f"ok {name}")

def call(args, **kwargs):
    return subprocess.run(args, capture_output=True, timeout=15, env={}, **kwargs)

def printed(arguments):
    r = call([*prefix, *arguments])
    if r.returncode != 0 or r.stderr or not r.stdout.endswith(b"\x00"):
        raise SystemExit(f"FAIL printed vector: {r.returncode} {r.stderr}")
    return r.stdout[:-1].decode().split("\x00")


with tempfile.TemporaryDirectory(prefix="mitos-sandbox-") as temp:
    base = Path(temp).resolve()
    repo, tool, scratch = (base / n for n in ["repo space", "tool", "scratch"])
    ws = repo / "examples/ws"
    core, pin = repo / "core/Mitos", repo / "lean-toolchain"
    manifests = [repo / "lake-manifest.json", repo / "core/lake-manifest.json"]
    packages = repo / "core/.lake/packages"
    fixture_gate = repo / ".lake/build/bin/mitos-gate"
    accepted = ws / "accepted"
    for d in [core, packages, accepted, tool, scratch, fixture_gate.parent]:
        d.mkdir(parents=True, exist_ok=True)
    for f in [pin, *manifests]:
        f.touch()
    fixture_gate.touch()
    program = base / "program"
    program.touch()
    tail = ["", "with space", "two\nlines", "--seconds", "5", "*"]
    worker = printed(["worker", "--", program, *tail])
    author_vec = printed(["author", "--repo", repo, "--toolchain", tool, "--workspace", ws,
                          "--scratch", scratch, "--", fixture_gate, "accept", *tail])

    if os.geteuid() != 0:
        for label, vector in [("author", author_vec), ("worker", worker)]:
            for fd in range(3):
                with tempfile.TemporaryFile() as file:
                    streams = [subprocess.DEVNULL, subprocess.PIPE, subprocess.PIPE]
                    streams[fd] = file
                    r = subprocess.run(vector, stdin=streams[0], stdout=streams[1], stderr=streams[2],
                                       env={}, timeout=15)
                    file.seek(0)
                    diagnostic = file.read() if fd == 2 else r.stderr
                check(f"{label} regular fd {fd}", r.returncode == 125 and
                      diagnostic.startswith(f"sandbox: descriptor {fd} ".encode()), diagnostic)
            for fd in [0, 2]:
                def close_fd():
                    os.close(fd)
                r = call(vector, stdin=subprocess.DEVNULL, preexec_fn=close_fd)
                diagnostic = b"sandbox: descriptor 0 " if fd == 0 else b""
                check(f"{label} closed fd {fd}", r.returncode == 125 and not r.stdout and
                      (r.stderr.startswith(diagnostic) if diagnostic else r.stderr == b""), r.stderr)
            master, terminal = pty.openpty()
            try:
                r = call(vector, stdin=terminal)
            finally:
                os.close(terminal)
                os.close(master)
            check(label + " terminal stdin", r.returncode == 125 and not r.stdout
                  and r.stderr.startswith(b"sandbox: descriptor 0 "), r.stderr)
    else:
        r = call(worker, stdin=subprocess.DEVNULL)
        check("root launch refused", r.returncode == 125 and b"normal user" in r.stderr)

    wrapper = repo/"gate/author-sandbox.sh"
    wrapper.parent.mkdir(exist_ok=True)
    shutil.copy2(root/"gate/author-sandbox.sh", wrapper)
    stub_bin = base/"fixture-bin"
    stub_bin.mkdir()
    for name, script in [("lake", 'test "$*" = "build mitos-gate"'),
                         ("lean", 'test "$*" = "--print-prefix" && printf "%s\\n" "$FIXTURE_TOOL"')]:
        stub = stub_bin/name
        stub.write_text("#!/bin/sh\n" + script + "\n")
        stub.chmod(0o755)
    fixture_gate.unlink()
    try:
        os.link(gate, fixture_gate)
    except OSError:
        shutil.copy2(gate, fixture_gate)
    def wrapped(*args, tool_prefix=tool):
        return subprocess.run([wrapper, *args], cwd=base, capture_output=True, timeout=15,
                              env={"PATH": f"{stub_bin}:/usr/bin:/bin", "FIXTURE_TOOL": str(tool_prefix),
                                   "TMPDIR": temp})
    if os.geteuid() == 0:
        r = wrapped("accept", "--workspace", ws)
        check("wrapper root refusal", r.returncode == 2 and b"normal user" in r.stderr)
    else:
        for args, reason in [([], b"usage:"), (["--scratch"], b"usage:"),
                             (["--scratch", base/"absent"], b"scratch directory"),
                             (["accept", "--workspace", base/"absent"], b"workspace directory"),
                             (["accept", "--workspace", ws, "--workspace", ws], b"twice")]:
            r = wrapped(*args)
            check("wrapper " + reason.decode(), r.returncode == 2 and not r.stdout
                  and reason in r.stderr)
        invalid = base / "scratch\n"
        invalid.mkdir()
        r = wrapped("--scratch", invalid, "accept", "--workspace", ws)
        check("wrapper preserves the path for validation", r.returncode == 2 and not r.stdout
              and b"sandbox: invalid path" in r.stderr, r.stderr[:512])
        invalid_tool = base / "tool\n"
        invalid_tool.mkdir()
        r = wrapped("--scratch", scratch, "accept", "--workspace", ws, tool_prefix=invalid_tool)
        check("wrapper preserves toolchain prefix", r.returncode == 2 and not r.stdout
              and b"sandbox: invalid path" in r.stderr, r.stderr[:512])
        accepted.rmdir()
        r = wrapped("--scratch", scratch, "accept", "--workspace", "examples/ws")
        check("wrapper propagates real printer refusal", r.returncode == 2 and not r.stdout
              and b"sandbox:" in r.stderr and b"accepted" in r.stderr, r.stderr[:512])
        decoy = base / "cdpath-decoy"
        (decoy / "gate").mkdir(parents=True)
        r = subprocess.run(["gate/author-sandbox.sh", "--scratch", scratch, "accept", "--workspace",
                            "examples/ws"], cwd=repo, capture_output=True, timeout=15,
                           env={"PATH": f"{stub_bin}:/usr/bin:/bin", "FIXTURE_TOOL": str(tool),
                                "TMPDIR": temp, "CDPATH": str(decoy)})
        check("wrapper ignores CDPATH", r.returncode == 2 and not r.stdout and b"accepted" in r.stderr,
              r.stderr[:512])
        r = wrapped("accept", "--workspace", "examples/ws")
        kept = list(base.glob("mitos-author.*"))
        check("wrapper default scratch kept after refusal", r.returncode == 2 and not r.stdout
              and len(kept) == 1 and kept[0].is_dir() and bytes(kept[0]) in r.stderr, r.stderr[:512])

        fixture_gate.unlink()
        fixture_gate.write_text("#!/bin/sh\nexit 0\n")
        fixture_gate.chmod(0o755)
        r = wrapped("--scratch", scratch, "accept", "--workspace", ws)
        check("wrapper refuses empty printer output", r.returncode == 2 and not r.stdout
              and b"empty command" in r.stderr, r.stderr[:512])

print(f"sandbox launch and wrapper checks: {passed} passed, 0 failed")
PY

# ---- Layer 2: the end-to-end accept (P3-003, #664) ---------------------------------------------
# The enforcement probes (every attack under each policy, its removal variants, the probe builds of
# `lean` and the printer's missing-tool refusals) are the `SandboxProbes` suite of `lake test`
# (`gate-test/MitosGateTest/Suite/SandboxProbes.lean`). This section stays because it runs the
# wrapper `gate/author-sandbox.sh`, which no suite of `lake test` runs yet.
python3 -I - <<'PY'
import os
import re
import shutil
import subprocess
import tempfile
import threading
from pathlib import Path

root = Path.cwd()
counts = {"ok": 0, "bad": 0, "skip": 0}


def say(kind, name, detail=""):
    counts[kind] += 1
    print(f"{kind} {name}" + (f": {detail}" if detail else ""), flush=True)


def judge(name, good, detail="", shown=""):
    say("ok" if good else "bad", name, shown if good else detail)
    return good


if os.geteuid() == 0:
    print("skip end to end: a root caller is refused by the printed command's front step")
    raise SystemExit(0)
base = Path(tempfile.mkdtemp(prefix="mitos-probes-")).resolve()


def end_to_end():
    """ToyRequire through the wrapper, under the author policy: accepted with the Lean kernel
    only and again with --paranoid, the judging directory kept under scratch, no record changed.
    A sampler on the host side records the peak address space of each Lean process."""
    wrapper = root / "gate/author-sandbox.sh"

    def status():
        return subprocess.run(["git", "status", "--porcelain", "--", "examples/acme"], cwd=root,
                              capture_output=True, timeout=60).stdout
    before = status()
    for paranoid in (False, True):
        label = "--paranoid" if paranoid else "default"
        keep = base / f"e2e-scratch-{label.strip('-')}"
        keep.mkdir()
        peaks, reads, largest, stop = {}, {}, [0], threading.Event()

        def sample():
            while not stop.is_set():
                for entry in os.listdir("/proc"):
                    if not entry.isdigit():
                        continue
                    try:
                        text = Path(f"/proc/{entry}/status").read_text()
                    except OSError:
                        continue
                    name = re.search(r"^Name:\t(\S+)", text, re.M)
                    peak = re.search(r"^VmPeak:\s+(\d+) kB", text, re.M)
                    if name and peak and name.group(1) in ("lean", "lake", "leanchecker", "lean4export", "mitos-gate"):
                        peaks[name.group(1)] = max(peaks.get(name.group(1), 0), int(peak.group(1)))
                        reads[name.group(1)] = reads.get(name.group(1), 0) + 1
                for dirpath, _, files in os.walk(keep / "tmp"):
                    for f in files:
                        try:
                            largest[0] = max(largest[0], os.lstat(os.path.join(dirpath, f)).st_size)
                        except OSError:
                            pass
                stop.wait(0.2)
        sampler = threading.Thread(target=sample)
        sampler.start()
        try:
            r = subprocess.run([wrapper, "--scratch", keep, "accept", "--workspace", "examples/acme",
                                "--plugin", "ToyRequire", "--model", "Models.ToyRequire.model", "--keep",
                                *(["--paranoid"] if paranoid else [])],
                               cwd=root, stdin=subprocess.DEVNULL, capture_output=True, timeout=1500)
        finally:
            stop.set()
            sampler.join()
        out, err = r.stdout.decode(errors="replace"), r.stderr.decode(errors="replace")
        kept = re.search(r"judging directory kept: ([^\s)]+)", out + err)
        judge(f"end to end ToyRequire {label}", r.returncode == 0 and "VERDICT: ACCEPTED" in out
              and bool(kept) and kept.group(1).startswith(f"{keep}/tmp/") and Path(kept.group(1)).is_dir(),
              (r.returncode, (out + err)[-600:]), "VERDICT: ACCEPTED")
        print("note peak address space " + label + ": " + (", ".join(
            f"{n} {peaks[n] // 1024} MiB ({reads[n]} reads)" for n in sorted(peaks)) or "no process read")
            + f"; largest file in the scratch tmp {largest[0]} bytes", flush=True)
        judge(f"end to end ToyRequire {label}: no record changed", status() == before, status())



try:
    end_to_end()
finally:
    shutil.rmtree(base, ignore_errors=True)
print(f"sandbox-test.sh: {counts['ok']} ok, {counts['bad']} bad, {counts['skip']} skipped")
raise SystemExit(1 if counts["bad"] else 0)
PY
