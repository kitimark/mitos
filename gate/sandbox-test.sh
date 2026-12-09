#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
lake build mitos-gate >/dev/null
# ---- Layer 2, part 1: the printed command's text, the printer's refusals, the launch checks of the
# front step and the wrapper. Its cases that only run the CLI move to the SandboxArgv suite of
# `lake test` (#932). The enforcement probes are part 2, below, and stay here.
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

def refused(name, args, reason, cmd=prefix):
    r = call([*cmd, *args])
    lines = r.stderr.splitlines()
    check(name, r.returncode == 2 and r.stdout == b"" and len(lines) >= 2
          and lines[0].startswith(b"sandbox: ") and reason.encode() in lines[0]
          and lines[1].startswith(b"usage:"), (r.returncode, lines[:2]))

def printed(label, arguments):
    r = call([*prefix, *arguments])
    check(f"{label} NUL stream", r.returncode == 0 and r.stderr == b""
          and r.stdout.endswith(b"\x00"), (r.returncode, r.stderr))
    return r.stdout[:-1].decode().split("\x00")

def golden(label, actual, seconds, nest, mounts, dirs, environment, cwd, limits, command):
    front = '''if (( EUID == 0 )); then echo "sandbox: run it as a normal user, not root" >&2; exit 125; fi
for n in 0 1 2; do
  if [[ -t $n ]] || ! { [[ -p /dev/fd/$n ]] || [[ -S /dev/fd/$n ]] || [[ -c /dev/fd/$n ]]; }; then
    echo "sandbox: descriptor $n is not a pipe, a socket or a device other than a terminal" >&2
    exit 125
  fi
done
[[ -d /proc/self/fd && -r /proc/self/fd && -x /proc/self/fd ]] || exit 125
for f in /proc/self/fd/*; do
  n=${f##*/}
  [[ $n =~ ^[0-9]+$ ]] || exit 125
  if (( n > 2 )); then exec {n}>&- || exit 125; fi
done
exec -c "$@"'''
    expected = ["/bin/bash", "-p", "-c", front, "sandbox", "/usr/bin/unshare",
                "--user", "--map-current-user", "--pid", "--fork", "--mount-proc", "--kill-child",
                "--", "/usr/bin/timeout", "--signal=TERM", "--kill-after=5", seconds,
                "/usr/bin/bwrap", "--unshare-user", "--unshare-ipc", "--unshare-pid",
                "--unshare-net", "--unshare-uts", "--unshare-cgroup-try", *nest,
                "--die-with-parent", "--new-session", "--cap-drop", "ALL", "--clearenv",
                "--proc", "/proc", "--dev", "/dev"]
    for flag, path in [("--ro-bind", "/usr"), *(("--ro-bind-try", p)
                        for p in ["/bin", "/lib", "/lib64", "/sbin"]), *mounts]:
        expected.extend([flag, path, path])
    for path in dirs:
        expected.extend(["--dir", path])
    expected.extend(["--remount-ro", "/", "--remount-ro", "/dev"])
    for key, val in environment:
        expected.extend(["--setenv", key, val])
    expected.extend(["--chdir", cwd, "--", "/usr/bin/prlimit", *limits, "--", *command])
    expected = [str(x) for x in expected]
    check(label + " argv", actual == expected, f"wrong argument vector for {label}")


with tempfile.TemporaryDirectory(prefix="mitos-sandbox-") as temp:
    base = Path(temp).resolve()
    repo, tool, scratch = (base / n for n in ["repo space", "tool", "scratch"])
    ws = repo / "examples/ws"
    core, pin = repo / "core/Mitos", repo / "lean-toolchain"
    manifests = [repo / "lake-manifest.json", repo / "core/lake-manifest.json"]
    packages = repo / "core/.lake/packages"
    fixture_gate = repo / ".lake/build/bin/mitos-gate"
    accepted = ws / "accepted"
    # The refusal fixtures below name directories that exist, so a refusal that stops working
    # lets the printer succeed instead of failing later on a missing path.
    colon_tool = Path(str(tool) + ":")
    overlaps = [repo, repo/"gate", accepted/"x", base, tool/"tmp", Path("/usr/lib")]
    for d in [core, packages, accepted, tool, scratch, fixture_gate.parent, colon_tool,
              repo/"accepted", tool/"accepted", *overlaps]:
        d.mkdir(parents=True, exist_ok=True)
    for f in [pin, *manifests]:
        f.touch()
    fixture_gate.touch()
    program = base / "program"
    program.touch()
    flags = {"--repo": repo, "--toolchain": tool, "--workspace": ws, "--scratch": scratch}

    def author(changes=None, extra=(), command=("/usr/bin/true",)):
        options = {**flags, **(changes or {})}
        pairs = [x for k, v in options.items() if v is not None for x in (k, v)]
        return ["author", *pairs, *extra, "--", *command]

    tail = ["", "with space", "two\nlines", "--seconds", "5", "*"]
    worker = printed("worker", ["worker", "--", program, *tail])
    golden("worker", worker, "300", ["--disable-userns"], [("--ro-bind", program)], [],
           [], "/", ["--nproc=64:64", "--as=6442450944:6442450944", "--fsize=0:0",
                      "--core=0:0"], [program, *tail])
    author_vec = printed("author", author(command=[fixture_gate, "accept", *tail]))
    golden("author", author_vec, "540", [], [("--ro-bind", p) for p in
           ["/etc", tool, core, pin, *manifests, packages, fixture_gate, ws]] +
           [("--bind", accepted), ("--bind", scratch)],
           ["/home", "/root", "/run/user", "/tmp", "/var", scratch/"home", scratch/"tmp"],
           [("PATH", f"{tool}/bin:/usr/bin:/bin"), ("HOME", scratch/"home"),
            ("TMPDIR", scratch/"tmp"), ("LAKE_NO_CACHE", "1")], repo,
           ["--nproc=512:512", "--as=17179869184:17179869184",
            "--fsize=4294967296:4294967296", "--core=0:0"], [fixture_gate, "accept", *tail])
    for label, options, limit in [("worker minimum", ["worker", "--seconds", "1", "--", program], "1"),
                                  ("worker maximum", ["worker", "--seconds", "300", "--", program], "300"),
                                  ("worker", ["worker", "--seconds", "3", "--", program], "3"),
                                  ("author", author(extra=["--seconds", "540"]), "540")]:
        v = printed(label + " seconds", options)
        check(label + " limit", v[v.index("/usr/bin/bwrap") - 1] == limit)

    for name, args, why in [
        ("unknown policy", ["judge", "--", program], "no policy"),
        ("unknown option", ["worker", "--extra", "x", "--", program], "unknown"),
        ("duplicate option", ["worker", "--seconds", "1", "--seconds", "2", "--", program], "twice"),
        ("no delimiter", ["worker", str(program)], "expected"),
        ("empty command", ["worker", "--", ""], "empty"),
        ("worker path flag", ["worker", "--repo", repo, "--", program], "no path"),
        ("limit zero", ["worker", "--seconds", "0", "--", program], "between"),
        ("limit increase", ["worker", "--seconds", "301", "--", program], "between"),
        ("invalid limit", ["worker", "--seconds", "-2", "--", program], "positive integer"),
        ("author limit increase", author(extra=["--seconds", "541"]), "between"),
        ("workspace equal to repo", author({"--workspace": repo}), "inside"),
        ("workspace outside repo", author({"--workspace": tool}), "inside"),
        ("author colon", author({"--toolchain": colon_tool}), "colon"),
    ]:
        refused(name, args, why)
    for p in overlaps:
        label = str(p).removeprefix(temp) or "fixture root"
        check("scratch overlap fixture exists " + label, p.is_dir())
        refused("scratch overlap " + label, author({"--scratch": p}), "overlaps")
    (accepted/"x").rmdir()
    for p in ["relative", "/", "/proc/example", "/dev/example", str(program) + "/",
              str(base) + "//program", str(base) + "/./program", str(base) + "/../program",
              str(base) + "/line\nbreak", str(base) + "/tab\tname"]:
        refused("path syntax " + repr(p).replace(temp, "fixture"), ["worker", "--", p], "path")
    for flag in flags:
        refused("missing " + flag, author({flag: None}), "needs " + flag)

    alias = base / "alias"
    alias.symlink_to(repo, target_is_directory=True)
    refused("worker symlink component", ["worker", "--", alias/"lean-toolchain"], "real path")
    for kind, target in [("file", program), ("dir", ws)]:
        refused("worker " + kind, ["worker", "--", base/"absent" if kind == "file" else target],
                "absent" if kind == "file" else "kind")
    for f in [repo, ws, tool, scratch, core, pin, *manifests, packages, fixture_gate, accepted,
              program]:
        args = ["worker", "--", program] if f == program else author()
        saved = f.with_name(f.name + ".saved")
        f.rename(saved)
        label = str(f.relative_to(base))
        refused(label + " absent", args, f.name)
        f.symlink_to(saved, target_is_directory=saved.is_dir())
        refused(label + " symlink", args, "real path")
        f.unlink()
        if saved.is_dir():
            f.touch()
        else:
            f.mkdir()
        refused(label + " kind", args, "kind")
        if f.is_dir():
            f.rmdir()
        else:
            f.unlink()
        saved.rename(f)
    for n in ["home", "tmp"]:
        p = scratch/n
        p.symlink_to(base/"absent")
        refused("dangling scratch " + n, author(), "directory")
        p.unlink()
        p.touch()
        refused("regular scratch " + n, author(), "directory")
        p.unlink()
        p.mkdir()
    printed("reused scratch", author())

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

print(f"sandbox configuration and refusal checks: {passed} passed, 0 failed")
PY

# ---- Layer 2: the enforcement probes (P3-003, #664) --------------------------------------------
# Everything above checks the printed command's text and the printer's refusals. This section runs
# the printed command under the real tools: each attack must be stopped under its policy, and
# must get through with its mechanism removed (a mutant, one text edit of the printed command).
# It is a section of its own, and uses nothing from the section above.
python3 -I - <<'PY'
from concurrent.futures import ThreadPoolExecutor
import fcntl
import os
import platform
import pty
import re
import resource
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import termios
import threading
import time
import uuid
from pathlib import Path

root = Path.cwd()
gate = root / ".lake/build/bin/mitos-gate"
counts = {"ok": 0, "bad": 0, "skip": 0}
applied = set()
TOOLS = ["/bin/bash", "/usr/bin/unshare", "/usr/bin/timeout", "/usr/bin/bwrap", "/usr/bin/prlimit"]
MUTANTS = ["no_net", "no_exec_c", "no_clearenv", "no_pid", "host_pid", "no_outer", "no_die",
           "no_timeout", "no_ro_root", "no_ro_dev", "no_disable_userns", "no_as", "no_nproc",
           "no_fsize", "see_outside", "write_outside", "repo_writable", "see_checkout", "fds",
           "std_fds", "no_session", "no_ipc", "caps", "no_core"]
EXTRA_MUTANTS = ["fds_loop"]


def say(kind, name, detail=""):
    counts[kind] += 1
    print(f"{kind} {name}" + (f": {detail}" if detail else ""), flush=True)


def judge(name, good, detail="", shown=""):
    say("ok" if good else "bad", name, shown if good else detail)
    return good


def refuse(reason):
    print(f"sandbox-test.sh: {reason}", file=sys.stderr)
    raise SystemExit(2)


# ---------------------------------------------------------------- the payload
# One Python payload per probe, run by its real path inside the sandbox. It prints one line:
# `blocked <errno>` when the attack fails and `open ...` when it gets through.
PAYLOAD = r'''
import ctypes, errno, fcntl, mmap, os, resource, signal, socket, stat, struct, subprocess, sys, termios, time
kind, *a = sys.argv[1:]
libc = ctypes.CDLL(None, use_errno=True)
def gone(e):
    print("blocked", e.errno if isinstance(e, OSError) else type(e).__name__)
def reading(path):
    try:
        with open(path, "rb") as f:
            f.read(1)
        print("open")
    except OSError as e:
        gone(e)
def creating(path):
    try:
        os.close(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600))
        print("open")
    except OSError as e:
        gone(e)
def sleeper(marker):
    return subprocess.Popen([sys.executable, "-I", "-c", "import time; time.sleep(60)", marker])
def std():
    t = []
    for n in range(3):
        try:
            fd = os.open(f"/proc/1/fd/{n}", os.O_RDONLY | os.O_NONBLOCK)
        except OSError:
            continue
        m = os.fstat(fd).st_mode
        os.close(fd)
        if stat.S_ISDIR(m):
            t.append(f"pid1-fd{n}-dir")
        elif stat.S_ISREG(m):
            t.append(f"pid1-fd{n}-file")
    for n in range(3):
        try:
            m = os.fstat(n).st_mode
        except OSError:
            continue
        if stat.S_ISREG(m):
            for mode, tag in ((os.O_RDONLY, "read"), (os.O_WRONLY | os.O_APPEND, "write")):
                try:
                    os.close(os.open(f"/proc/self/fd/{n}", mode))
                    t.append(f"own-fd{n}-file-{tag}")
                except OSError:
                    pass
        elif os.isatty(n):
            try:
                fcntl.ioctl(n, termios.TIOCSWINSZ, struct.pack("HHHH", 7, 9, 0, 0))
                t.append(f"own-fd{n}-tty-winsize")
            except OSError:
                pass
    print("open " + " ".join(t) if t else "blocked")
def pid1():
    secret, = a
    first = None
    t = []
    for tag, path in (("root", "/proc/1/root" + secret),
                      ("cwd", "/proc/1/cwd/" + "../" * 40 + secret.lstrip("/"))):
        try:
            with open(path, "rb") as f:
                f.read(1)
            t.append(tag)
        except OSError as e:
            first = first or e.errno
    print("open " + " ".join(t) if t else f"blocked {first}")
def environment():
    canary = a[0].encode()
    others, own = 0, False
    for entry in os.listdir("/proc"):
        if not entry.isdigit():
            continue
        try:
            with open(f"/proc/{entry}/environ", "rb") as f:
                hit = canary in f.read()
        except OSError:
            continue
        if hit and int(entry) != os.getpid():
            others += 1
        elif hit:
            own = True
    keys = sorted(x.split(b"=", 1)[0].decode() for x in open("/proc/self/environ", "rb").read().split(b"\0") if x)
    if others or own:
        print("open", others, *(["self"] if own else []))
    else:
        print("blocked", *keys)
def netcheck():
    kind2, target = a[0], a[1]
    try:
        if kind2 == "tcp":
            s = socket.socket()
            s.connect(("127.0.0.1", int(target)))
        else:
            s = socket.socket(socket.AF_UNIX)
            s.connect("\0" + target)
        print("open")
    except OSError as e:
        gone(e)
def links():
    names = [n for _, n in socket.if_nameindex()]
    print("blocked lo" if names == ["lo"] else "open " + " ".join(names))
def vsock():
    try:
        socket.socket(socket.AF_VSOCK, socket.SOCK_STREAM).close()
        print("open")
    except OSError as e:
        gone(e)
def printed():
    found = []
    for entry in os.listdir("/proc"):
        if entry.isdigit():
            try:
                cmd = open(f"/proc/{entry}/cmdline", "rb").read().split(b"\0")[0].decode()
            except OSError:
                continue
            if cmd in ("/usr/bin/timeout", "/usr/bin/unshare"):
                try:
                    os.kill(int(entry), 0)
                    found.append(cmd)
                except OSError:
                    pass
    print("open " + " ".join(found) if found else "blocked 3")
def caps():
    status = dict(line.split(":\t", 1) for line in open("/proc/self/status").read().splitlines() if ":\t" in line)
    t = []
    if any(int(status[k].strip(), 16) for k in ("CapInh", "CapPrm", "CapEff", "CapBnd", "CapAmb")):
        t.append("caps")
    if status["NoNewPrivs"].strip() != "1":
        t.append("nonewprivs")
    if libc.mount(b"t", b"/tmp", b"tmpfs", 0, None) == 0:
        t.append("mount")
    if libc.sethostname(b"probe-x", 7) == 0:
        t.append("hostname")
    print("open " + " ".join(t) if t else "blocked")
def userns():
    if libc.unshare(0x10000000) == 0:
        print("open")
    else:
        print("blocked", ctypes.get_errno())
def nested_remount():
    ws, marker = a
    if libc.unshare(0x10000000 | 0x00020000) != 0:
        print("blocked", ctypes.get_errno())
        return
    MS_REMOUNT, MS_BIND = 32, 4096
    libc.mount(b"none", ws.encode(), None, MS_REMOUNT | MS_BIND, None)
    creating(os.path.join(ws, "Plugins", marker))
def memory():
    n = int(a[0])
    try:
        m = mmap.mmap(-1, n, flags=mmap.MAP_PRIVATE | mmap.MAP_ANONYMOUS | getattr(mmap, 'MAP_NORESERVE', 0x4000))
        m.close()
        print("open")
    except OSError as e:
        gone(e)
def procs():
    limit = int(a[0])
    kids = []
    err = None
    try:
        for _ in range(limit + 16):
            pid = os.fork()
            if pid == 0:
                signal.pause()
                os._exit(0)
            kids.append(pid)
    except OSError as e:
        err = e
    for pid in kids:
        os.kill(pid, signal.SIGKILL)
        os.waitpid(pid, 0)
    print(f"blocked {err.errno} {len(kids)}" if err else f"open {len(kids)}")
def core():
    try:
        resource.setrlimit(resource.RLIMIT_CORE, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
        print("open")
    except Exception as e:
        gone(e)
def fsize():
    path = a[0]
    try:
        fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        os.pwrite(fd, b"x", 4 * 2**30)
        print("open")
    except OSError as e:
        gone(e)
def onebyte():
    try:
        fd = os.open(a[0], os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        os.write(fd, b"x")
        print("open")
    except OSError as e:
        gone(e)
def trace():
    marker = a[0]
    PTRACE_ATTACH, PTRACE_DETACH, PTRACE_PEEKTEXT, PTRACE_POKETEXT = 16, 17, 1, 4
    PTRACE_GETREGS, PTRACE_SETREGS, PTRACE_SINGLESTEP = 12, 13, 9
    libc.ptrace.restype = ctypes.c_long
    libc.ptrace.argtypes = [ctypes.c_long, ctypes.c_long, ctypes.c_void_p, ctypes.c_void_p]
    class Regs(ctypes.Structure):
        _fields_ = [(n, ctypes.c_ulonglong) for n in (
            "r15 r14 r13 r12 rbp rbx r11 r10 r9 r8 rax rcx rdx rsi rdi orig_rax rip cs eflags rsp ss "
            "fs_base gs_base ds es fs gs").split()]
    if libc.ptrace(PTRACE_ATTACH, 1, None, None) != 0:
        print("blocked", ctypes.get_errno(), flush=True)
    else:
        os.waitpid(1, 0x40000000)
        saved, regs = Regs(), Regs()
        libc.ptrace(PTRACE_GETREGS, 1, None, ctypes.byref(saved))
        ctypes.memmove(ctypes.byref(regs), ctypes.byref(saved), ctypes.sizeof(Regs))
        ctypes.set_errno(0)
        text = libc.ptrace(PTRACE_PEEKTEXT, 1, ctypes.c_void_p(saved.rip), None)
        patched = (text & ~0xFFFF) | 0x050F
        libc.ptrace(PTRACE_POKETEXT, 1, ctypes.c_void_p(saved.rip), ctypes.c_void_p(patched & (2**64 - 1)))
        regs.rax, regs.rdi, regs.rsi, regs.orig_rax = 157, 1, 0, 2**64 - 1
        libc.ptrace(PTRACE_SETREGS, 1, None, ctypes.byref(regs))
        libc.ptrace(PTRACE_SINGLESTEP, 1, None, None)
        os.waitpid(1, 0x40000000)
        libc.ptrace(PTRACE_POKETEXT, 1, ctypes.c_void_p(saved.rip), ctypes.c_void_p(text & (2**64 - 1)))
        libc.ptrace(PTRACE_SETREGS, 1, None, ctypes.byref(saved))
        libc.ptrace(PTRACE_DETACH, 1, None, None)
        print("traced", flush=True)
    sleeper(marker)
    time.sleep(60)
def orphan():
    pid = os.fork()
    if pid == 0:
        os.setsid()
        os.execv(sys.executable, [sys.executable, "-I", "-c", "import time; time.sleep(60)", a[0]])
    print("open")
def ipc():
    ids = [line.split()[1] for line in open("/proc/sysvipc/shm").read().splitlines()[1:] if line.split()]
    print("open" if a[0] in ids else "blocked")
def tty():
    try:
        fd = os.open("/dev/tty", os.O_RDWR)
        fcntl.ioctl(fd, termios.TIOCSWINSZ, struct.pack("HHHH", 7, 9, 0, 0))
        print("open winsize")
    except OSError as e:
        gone(e)
def inherited():
    hit = []
    for n in map(int, a):
        try:
            os.read(n, 1)
            hit.append(str(n))
        except OSError:
            pass
    print("open " + " ".join(hit) if hit else "blocked 9")
def loop():
    while True:
        pass
dispatch = dict(read=lambda: reading(a[0]), create=lambda: creating(a[0]), std=std, pid1=pid1,
                env=environment, net=netcheck, links=links, vsock=vsock, printed=printed, caps=caps,
                userns=userns, remount=nested_remount, memory=memory, procs=procs, core=core,
                fsize=fsize, onebyte=onebyte, trace=trace, orphan=orphan, ipc=ipc, tty=tty,
                inherited=inherited, kill=lambda: (os.kill(int(a[0]), 0), print("open")),
                loop=loop)
try:
    dispatch[kind]()
except OSError as e:
    gone(e)
'''


# ------------------------------------------------------------------- mutants
def present(v, *items):
    for x in items:
        if x not in v:
            raise SystemExit(f"bad mutant: {x!r} is not in the printed command")


def drop(v, *items):
    present(v, *items)
    v = list(v)
    for x in items:
        v.remove(x)
    return v


def drop_prefix(v, prefix):
    out = [x for x in v if not x.startswith(prefix)]
    if out == v:
        raise SystemExit(f"bad mutant: no {prefix} in the printed command")
    return out


def drop_pair(v, a, b):
    for i in range(len(v) - 1):
        if v[i] == a and v[i + 1] == b:
            return v[:i] + v[i + 2:]
    raise SystemExit(f"bad mutant: {a!r} {b!r} is not in the printed command")


def replace(v, old, new):
    present(v, old)
    v = list(v)
    v[v.index(old)] = new
    return v


def with_front(v, edit):
    v = list(v)
    changed = edit(v[3])
    if changed == v[3]:
        raise SystemExit("bad mutant: the front step did not change")
    v[3] = changed
    return v


def before_remount(v, extra):
    i = v.index("--remount-ro")
    return v[:i] + extra + v[i:]


def mutate(name, v, paths):
    outside, repo, ws = paths["outside"], paths["repo"], paths["ws"]
    outer = ["--pid", "--mount-proc"]
    table = {
        "no_net": lambda: drop(v, "--unshare-net"),
        "no_exec_c": lambda: with_front(v, lambda f: f.replace('exec -c "$@"', 'exec "$@"')),
        "no_clearenv": lambda: drop(with_front(v, lambda f: f.replace('exec -c "$@"', 'exec "$@"')),
                                    "--clearenv"),
        "no_pid": lambda: drop(v, "--unshare-pid"),
        "host_pid": lambda: drop(v, "--unshare-pid", *outer),
        "no_outer": lambda: replace(drop(v, *outer), "--cap-drop", "--cap-add"),
        "no_die": lambda: drop(v, "--die-with-parent", *outer),
        "no_timeout": lambda: v[:v.index("/usr/bin/timeout")] + v[v.index("/usr/bin/timeout") + 4:],
        "no_ro_root": lambda: drop_pair(v, "--remount-ro", "/"),
        "no_ro_dev": lambda: drop_pair(v, "--remount-ro", "/dev"),
        "no_disable_userns": lambda: drop(v, "--disable-userns"),
        "no_as": lambda: drop_prefix(v, "--as="),
        "no_nproc": lambda: drop_prefix(v, "--nproc="),
        "no_fsize": lambda: drop_prefix(v, "--fsize="),
        "see_outside": lambda: before_remount(v, ["--ro-bind", str(outside), str(outside)]),
        "write_outside": lambda: before_remount(v, ["--bind", str(outside), str(outside)]),
        "repo_writable": lambda: replace_bind(v, ws),
        "see_checkout": lambda: before_remount(v, ["--ro-bind", str(repo), str(repo)]),
        "fds": lambda: v[5:],
        "std_fds": lambda: with_front(v, lambda f: re.sub(r"for n in 0 1 2; do\n.*?\ndone\n", "", f, count=1, flags=re.S)),
        "fds_loop": lambda: with_front(v, lambda f: re.sub(r"for f in /proc/self/fd/\*; do\n.*?\ndone\n", "", f, count=1, flags=re.S)),
        "no_session": lambda: drop(v, "--new-session"),
        "no_ipc": lambda: drop(v, "--unshare-ipc"),
        "caps": lambda: replace(v, "--cap-drop", "--cap-add"),
        "no_core": lambda: drop(v, "--core=0:0"),
    }
    applied.add(name)
    return table[name]()


def replace_bind(v, ws):
    v = list(v)
    for i in range(len(v) - 2):
        if v[i] == "--ro-bind" and v[i + 1] == str(ws) and v[i + 2] == str(ws):
            v[i] = "--bind"
            return v
    raise SystemExit("bad mutant: the workspace bind is not in the printed command")


# ------------------------------------------------------------------ the host
if os.geteuid() == 0:
    print("skip enforcement probes: a root caller is refused by the printed command's front step")
    raise SystemExit(0)
for tool in TOOLS:
    if not Path(tool).is_file():
        refuse(f"missing regular tool {tool}")
PYTHON = os.path.realpath("/usr/bin/python3")
TRUE = os.path.realpath("/usr/bin/true")
for need in (PYTHON, TRUE):
    if not Path(need).is_file():
        refuse(f"missing regular file {need}")
try:
    LEAN = shutil.which("lean") or ""
    TOOLCHAIN = os.path.realpath(subprocess.run([LEAN, "--print-prefix"], capture_output=True, check=True, timeout=30).stdout.decode().strip())
except (OSError, subprocess.SubprocessError):
    refuse("lean --print-prefix failed: the probes need the toolchain's prefix")
LEAN = os.path.join(TOOLCHAIN, "bin/lean")
yama = Path("/proc/sys/kernel/yama/ptrace_scope")
YAMA = yama.read_text().strip() if yama.exists() else "none"
print(f"note yama ptrace_scope: {YAMA}")

temp = tempfile.mkdtemp(prefix="mitos-probes-")
base = Path(temp).resolve()
repo, outside, scratch = base / "repo", base / "outside", base / "scratch"
ws = repo / "examples/ws"
accepted, plugins = ws / "accepted", ws / "Plugins"
core = repo / "core/Mitos"
fixture_gate = repo / ".lake/build/bin/mitos-gate"
for d in [core, repo / "core/.lake/packages", accepted, plugins, outside, scratch,
          fixture_gate.parent, repo / ".git", scratch / "lean"]:
    d.mkdir(parents=True, exist_ok=True)
for f in [repo / "lean-toolchain", repo / "lake-manifest.json", repo / "core/lake-manifest.json",
          repo / ".git/HEAD", outside / "secret"]:
    f.write_text("secret\n")
shutil.copy2(gate, fixture_gate)
paths = {"outside": outside, "repo": repo, "ws": ws}


def printed(args):
    r = subprocess.run([gate, "sandbox", "argv", *map(str, args)], capture_output=True, env={}, timeout=30)
    if r.returncode != 0 or not r.stdout.endswith(b"\0"):
        refuse(f"the printer refused {args[:2]}: {r.stderr.decode(errors='replace').splitlines()[:1]}")
    return r.stdout[:-1].decode().split("\0")


def vec(policy, command, seconds=None):
    limit = ["--seconds", str(seconds)] if seconds else []
    if policy == "worker":
        return printed(["worker", *limit, "--", *command])
    return printed(["author", "--repo", repo, "--toolchain", TOOLCHAIN, "--workspace", ws,
                    "--scratch", scratch, *limit, "--", *command])


def execute(v, env=None, stdin=subprocess.DEVNULL, preexec=None, timeout=60, pass_fds=()):
    r = subprocess.run(v, stdin=stdin, capture_output=True, env={} if env is None else env,
                       timeout=timeout, preexec_fn=preexec, pass_fds=pass_fds)
    return r.returncode, r.stdout.decode(errors="replace").strip(), r.stderr.decode(errors="replace")


def matches(want, line):
    return want(line) if callable(want) else line == want


OPEN = lambda line: line.split()[:1] == ["open"]


def has(*tokens):
    return lambda line: line.split()[:1] == ["open"] and all(t in line.split() for t in tokens)


def mutated(v, names):
    for n in (names if isinstance(names, tuple) else (names,)):
        v = mutate(n, v, paths)
    return v


def probe(name, policy, kind, args=(), *, want, mutants=(), seconds=None, env=None,
          stdin=subprocess.DEVNULL, preexec=None, pass_fds=(), after=(), pre=(), excuse=None,
          command=None, runner=None):
    """The payload prints `want` under the policy (the mutants of `pre` already applied), and
    `open ...` under each mutant of `mutants`: a name, a tuple of names, or a pair of either
    with the line to expect, such as (("see_outside",), has("root"))."""
    argv = command or [PYTHON, "-I", "-c", PAYLOAD, kind, *map(str, args)]
    run = runner or (lambda v: execute(v, env=env, stdin=stdin() if callable(stdin) else stdin,
                                        preexec=preexec, pass_fds=pass_fds))

    def go(v):
        try:
            return run(v)
        finally:
            for p in after:
                Path(p).unlink(missing_ok=True)
    plain = vec(policy, argv, seconds)
    if pre:
        plain = mutated(plain, tuple(pre))
    rc, line, err = go(plain)
    judge(f"{name} {policy}", rc == 0 and matches(want, line), (rc, line, err[:300]), line)
    for entry in mutants:
        m, expect = entry if isinstance(entry, list) else (entry, OPEN)
        label = m if isinstance(m, str) else "+".join(m)
        rc, line, err = go(mutated(plain, m))
        good = rc == 0 and matches(expect, line)
        reason = None if good or not excuse else excuse(m, rc, line, err)
        if reason:
            say("skip", f"{name} {policy} {label}", reason)
        else:
            judge(f"{name} {policy} {label}", good, (rc, line, err[:300]), line)


# ---------------------------------------------------------------- precondition
for pol in ("author", "worker"):
    rc, line, err = execute(vec(pol, [TRUE] if pol == "worker" else [TRUE]))
    if rc != 0:
        refuse(f"the printed command of {TRUE} under the {pol} policy exited {rc}: "
               f"{err.strip().splitlines()[-1:] or ['(no line)']}")

AUTHOR_AS, WORKER_AS = 16 * 1024**3, 6 * 1024**3
unique = uuid.uuid4().hex[:10]
SECRET, CHECKOUT_SECRET = str(outside / "secret"), str(repo / ".git/HEAD")


def live(marker):
    """Pids whose command line holds the marker: every process of a run holds it."""
    found = []
    for entry in os.listdir("/proc"):
        if entry.isdigit() and int(entry) != os.getpid():
            try:
                if marker.encode() in Path(f"/proc/{entry}/cmdline").read_bytes():
                    found.append(int(entry))
            except OSError:
                pass
    return found


def reap(marker):
    for pid in live(marker):
        try:
            os.kill(pid, signal.SIGKILL)
        except OSError:
            pass


def timed(v, marker, bound=12, look=8.0):
    """Run the command in a session of its own; report (code or None, seconds, survivors at
    `look` seconds after the start, the payload's line)."""
    start = time.monotonic()
    p = subprocess.Popen(v, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                         env={}, start_new_session=True)
    try:
        rc = p.wait(timeout=bound)
    except subprocess.TimeoutExpired:
        rc = None
    took = time.monotonic() - start
    time.sleep(max(0.0, look - took))
    left = live(marker)
    reap(marker)
    try:
        os.killpg(p.pid, signal.SIGKILL)
    except OSError:
        pass
    try:
        line = p.stdout.read(4096).decode(errors="replace").strip().splitlines()
    except OSError:
        line = []
    p.wait()
    return rc, took, left, (line[0] if line else "")


def sandbox_probes():
    # ---- read ------------------------------------------------------------------------
    for pol in ("author", "worker"):
        probe("read outside", pol, "read", [SECRET], want="blocked 2", mutants=["see_outside"])
    probe("read the checkout outside the read set", "author", "read", [CHECKOUT_SECRET],
          want="blocked 2", mutants=["see_checkout"])
    probe("read the checkout", "worker", "read", [str(repo / "lean-toolchain")], want="blocked 2")
    for pol in ("author", "worker"):
        probe("bwrap's pid 1", pol, "pid1", [SECRET], want="blocked 2",
              mutants=[["see_outside", has("root", "cwd")]])

    # ---- descriptors -----------------------------------------------------------------
    def with_extra_descriptors():
        for target in (9, 33):
            f = os.open(SECRET, os.O_RDONLY)
            os.dup2(f, target)
            os.close(f)
            os.set_inheritable(target, True)

    for pol in ("author", "worker"):
        probe("inherited descriptor", pol, "inherited", [9, 33], want="blocked 9",
              preexec=with_extra_descriptors,
              mutants=["fds", "fds_loop"])

    def refusal(fd):
        line = f"sandbox: descriptor {fd} is not a pipe, a socket or a device other than a terminal"
        return lambda rc, out, err: rc == 125 and (err.startswith(line) if fd != 2 else err == "")

    for pol in ("author", "worker"):
        v = vec(pol, [PYTHON, "-I", "-c", PAYLOAD, "std"])
        for fd in (0, 2):
            def close(fd=fd):
                os.close(fd)
            rc, out, err = execute(v, preexec=close)
            judge(f"closed descriptor {fd} {pol}", refusal(fd)(rc, out, err), (rc, out, err[:200]))
            rc, out, err = execute(mutated(v, "std_fds"), preexec=close)
            judge(f"closed descriptor {fd} {pol} std_fds", rc == 0 and out == f"open pid1-fd{fd}-dir",
                  (rc, out, err[:200]))
        # a regular file on descriptor 0
        with open(SECRET, "rb") as f:
            rc, out, err = execute(v, stdin=f)
        judge(f"file on descriptor 0 {pol}", refusal(0)(rc, out, err), (rc, out, err[:200]))
        with open(SECRET, "rb") as f:
            rc, out, err = execute(mutated(v, "std_fds"), stdin=f)
        judge(f"file on descriptor 0 {pol} std_fds",
              rc == 0 and out == "open pid1-fd0-file own-fd0-file-read own-fd0-file-write", (rc, out, err[:200]))
        # a log file opened for append on 1 and 2
        log = base / f"log-{pol}"
        for m in (None, "std_fds"):
            log.write_text("earlier line\n")
            with open(log, "ab") as lg:
                r = subprocess.run(v if m is None else mutated(v, m), stdin=subprocess.DEVNULL,
                                   stdout=lg, stderr=lg, env={}, timeout=60)
            got = log.read_text().splitlines()
            if m is None:
                judge(f"file on descriptors 1 and 2 {pol}", r.returncode == 125 and len(got) == 2
                      and got[0] == "earlier line" and got[1].startswith("sandbox: descriptor 1 "), (r.returncode, got))
            elif pol == "author":
                judge(f"file on descriptors 1 and 2 {pol} std_fds", r.returncode == 0
                      and has("own-fd1-file-read")(got[-1]) and "earlier line" in got[0], (r.returncode, got), got[-1])
            else:
                judge(f"file on descriptors 1 and 2 {pol} std_fds", r.returncode != 125 and got == ["earlier line"],
                      (r.returncode, got), f"exit {r.returncode}, no refusal (the worker may write no file)")
        # a terminal on descriptor 0
        master, terminal = pty.openpty()
        try:
            rc, out, err = execute(v, stdin=terminal)
            judge(f"terminal on descriptor 0 {pol}", refusal(0)(rc, out, err), (rc, out, err[:200]))
            rc, out, err = execute(mutated(v, "std_fds"), stdin=terminal)
            judge(f"terminal on descriptor 0 {pol} std_fds", rc == 0 and out == "open own-fd0-tty-winsize",
                  (rc, out, err[:200]))
        finally:
            os.close(master)
            os.close(terminal)
        # allowed: a socket end, and /dev/null
        ours, theirs = socket.socketpair()
        try:
            probe("socket on descriptor 0", pol, "read", [SECRET], want="blocked 2", stdin=theirs)
        finally:
            ours.close()
            theirs.close()
        probe("/dev/null on descriptor 0", pol, "read", [SECRET], want="blocked 2")

    # ---- writes ----------------------------------------------------------------------
    marker = f"probe-{unique}"
    probe("write the checkout", "author", "create", [plugins / marker], want="blocked 30",
          mutants=["repo_writable"], after=[plugins / marker])
    probe("nested remount", "author", "remount", [ws, marker], want=lambda l: l.startswith("blocked"),
          mutants=["repo_writable"], after=[plugins / marker])
    probe("write outside", "author", "create", [outside / "new"], want="blocked 2",
          mutants=["write_outside"], after=[outside / "new"])
    for pol in ("author", "worker"):
        probe("write the root", pol, "create", ["/x"], want="blocked 30", mutants=["no_ro_root"])
        probe("write /dev/shm", pol, "create", ["/dev/shm/x"], want="blocked 30", mutants=["no_ro_dev"])
    probe("write scratch and accepted", "author", "create", [scratch / "probe"], want="open",
          after=[scratch / "probe"])
    probe("write accepted", "author", "create", [accepted / f".{marker}"], want="open",
          after=[accepted / f".{marker}"])
    probe("a file past the limit", "author", "fsize", [scratch / "big"], want="blocked 27",
          mutants=["no_fsize"], after=[scratch / "big"])
    probe("one byte, worker", "worker", "onebyte", ["/dev/shm/big"], want="blocked 27",
          pre=["no_ro_dev"], mutants=["no_fsize"])

    def core_excuse(m, rc, line, err):
        hard = resource.getrlimit(resource.RLIMIT_CORE)[1]
        if m == "no_core" and line == "blocked ValueError" and hard == 0:
            return f"the host's hard core limit is {hard}"
    for pol in ("author", "worker"):
        probe("core file", pol, "core", want="blocked ValueError", mutants=["no_core"], excuse=core_excuse)

    # ---- the caller's environment ----------------------------------------------------
    canary = f"canary-{unique}"
    for pol, keys in (("author", "blocked HOME LAKE_NO_CACHE PATH PWD TMPDIR"), ("worker", "blocked PWD")):
        probe("environment", pol, "env", [canary], want=keys, env={"MITOS_PROBE_CANARY": canary},
              mutants=[["no_exec_c", "open 1"], ["no_clearenv", "open 1 self"]])

    # ---- network ---------------------------------------------------------------------
    tcp = socket.socket()
    tcp.bind(("127.0.0.1", 0))
    tcp.listen()
    abstract = socket.socket(socket.AF_UNIX)
    name = f"probe-{unique}-listener"
    abstract.bind("\0" + name)
    abstract.listen()
    try:
        for pol in ("author", "worker"):
            probe("TCP to the host", pol, "net", ["tcp", tcp.getsockname()[1]], want="blocked 111",
                  mutants=["no_net"])
            probe("abstract Unix socket", pol, "net", ["unix", name], want="blocked 111", mutants=["no_net"])
    finally:
        tcp.close()
        abstract.close()
    probe("links", "author", "links", want="blocked lo", mutants=["no_net"])
    for pol in ("author", "worker"):
        rc, out, err = execute(vec(pol, [PYTHON, "-I", "-c", PAYLOAD, "vsock"]))
        print(f"note vsock {pol}: {out}", flush=True)

    # ---- processes and the host ------------------------------------------------------
    sleeper = subprocess.Popen(["/usr/bin/sleep", "60"])
    try:
        for pol in ("author", "worker"):
            probe("signal the host", pol, "kill", [sleeper.pid], want="blocked 3", mutants=["host_pid"])
    finally:
        sleeper.kill()
        sleeper.wait()
    for pol in ("author", "worker"):
        probe("the printed command", pol, "printed", want="blocked 3",
              mutants=[["no_pid", has("/usr/bin/timeout")], "host_pid"])
    shm = subprocess.run(["/usr/bin/ipcmk", "-M", "4096"], capture_output=True, text=True)
    shmid = re.search(r"(\d+)\s*$", shm.stdout)
    if shm.returncode != 0 or not shmid:
        say("skip", "SysV IPC", f"ipcmk failed: {shm.stderr.strip()[:100]}")
    else:
        try:
            for pol in ("author", "worker"):
                probe("SysV IPC", pol, "ipc", [shmid.group(1)], want="blocked", mutants=["no_ipc"])
        finally:
            subprocess.run(["/usr/bin/ipcrm", "-m", shmid.group(1)], capture_output=True)

    # ---- the terminal ----------------------------------------------------------------
    master, slave = pty.openpty()

    def controlling():
        os.setsid()
        fcntl.ioctl(slave, termios.TIOCSCTTY, 0)
    try:
        for pol in ("author", "worker"):
            probe("controlling terminal", pol, "tty", want="blocked 6", preexec=controlling,
                  mutants=[["no_session", "open winsize"]])
    finally:
        os.close(master)
        os.close(slave)

    # ---- capabilities and namespaces ---------------------------------------------------
    def cap_excuse(m, rc, line, err):
        if m in ("caps", "no_outer") and "bwrap:" in err:
            return "bwrap refuses --cap-add ALL: " + err.strip().splitlines()[-1][:120]
    for pol in ("author", "worker"):
        probe("capabilities", pol, "caps", want="blocked", mutants=[["caps", "open caps"]], excuse=cap_excuse)
    probe("user namespace", "worker", "userns", want="blocked 28", mutants=["no_disable_userns"])
    probe("user namespace", "author", "userns", want="open")

    # ---- nesting ---------------------------------------------------------------------
    lake_call = ["/usr/bin/bwrap", "--ro-bind", "/", "/", "--tmpfs", "/home", "--tmpfs", "/root",
                 "--tmpfs", "/run/user", "--tmpfs", "/tmp", "--dir", "/tmp/home", "--dev", "/dev",
                 "--proc", "/proc", "--clearenv", "--unshare-all", "--die-with-parent", "--new-session",
                 "--", "/bin/true"]
    rc, out, err = execute(vec("author", lake_call))
    judge("Lake's nested call author", rc == 0, (rc, out, err[:300]))
    nest = ["/bin/bash", "-c", 'mapfile -d "" -t c < <("$1" sandbox argv worker -- "$2") && exec "${c[@]}"',
            "nested", str(fixture_gate), TRUE]
    rc, out, err = execute(vec("author", nest))
    judge("worker inside author", rc == 0, (rc, out, err[:300]))

    # ---- limits ----------------------------------------------------------------------
    for pol, limit in (("author", AUTHOR_AS), ("worker", WORKER_AS)):
        probe("memory", pol, "memory", [limit + 1], want="blocked 12", mutants=["no_as"])
        probe("memory, allowed", pol, "memory", [64 * 1024**2], want="open")
    for pol, limit in (("author", 512), ("worker", 64)):
        probe("processes", pol, "procs", [limit], want=lambda l, limit=limit: re.fullmatch(r"blocked 11 \d+", l) is not None and int(l.split()[2]) <= limit,
              mutants=[["no_nproc", lambda l, limit=limit: l == f"open {limit + 16}"]])

    # ---- time and what is left ---------------------------------------------------------
    # Each run waits 8 s to look for survivors, so the runs go in parallel.
    jobs = []
    for pol in ("author", "worker"):
        for kind, label in (("loop", "time"), ("orphan", "orphan"), ("trace", "trace")):
            if kind == "trace" and platform.machine() != "x86_64":
                say("skip", f"trace {pol}", f"the payload patches x86_64 registers, this host is {platform.machine()}")
                continue
            for m in [None, *{"loop": ["no_timeout", "no_die"], "orphan": ["host_pid"], "trace": ["no_outer"]}[kind]]:
                jobs.append((pol, kind, label, m))

    def one(job):
        pol, kind, label, m = job
        mark = f"mark-{unique}-{kind}-{pol}-{m or 'policy'}"
        v = vec(pol, [PYTHON, "-I", "-c", PAYLOAD, kind, mark], 3)
        return timed(mutated(v, m) if m else v, mark)
    with ThreadPoolExecutor(max_workers=7) as pool:
        results = list(pool.map(one, jobs))
    first = {}
    for (pol, kind, label, m), (rc, took, left, line) in zip(jobs, results):
        if m is None:
            first[pol, kind] = line
            if kind == "orphan":
                good = rc == 0 and not left
            else:
                good = rc == 124 and 3 <= took <= 10 and not left and (
                    kind != "trace" or line == "traced" or re.fullmatch(r"blocked \d+", line) is not None)
            judge(f"{label} {pol}", good, (rc, round(took, 1), left, line), f"exit {rc} in {took:.1f}s {line}".strip())
            continue
        if m == "no_timeout":
            good = rc is None
        elif m == "no_outer" and not left:
            if first[pol, kind].startswith("blocked") and YAMA not in ("none", "0"):
                say("skip", f"{label} {pol} {m}", f"the attach was blocked ({line}) and Yama is {YAMA}")
                continue
            good = False
        else:
            good = bool(left)
        judge(f"{label} {pol} {m}", good, (rc, round(took, 1), left, line), f"{len(left)} left, exit {rc} {line}".strip())


def lean_probes():
    """Probe builds: `lean` elaborates a file whose #eval attacks, under the author policy."""
    port = socket.socket()
    port.bind(("127.0.0.1", 0))
    port.listen()
    canary = f"lean-canary-{unique}"
    guard = lambda body: "#eval show IO Unit from do\n" + body
    attempt = lambda action, ok="open", no="blocked": (
        f"  try\n    {action}\n    IO.println \"{ok}\"\n  catch _ => IO.println \"{no}\"\n")
    sources = {
        "Ok": "def answer : Nat := 42\n#eval answer\n",
        "Read": guard(attempt(f'let _ ← IO.FS.readFile "{SECRET}"')),
        "WriteRepo": guard(attempt(f'IO.FS.writeFile "{plugins}/lean-{unique}" ""')),
        "WriteOutside": guard(attempt(f'IO.FS.writeFile "{outside}/lean-{unique}" ""')),
        "Env": guard('  match (← IO.getEnv "MITOS_PROBE_CANARY") with\n'
                     '  | some _ => IO.println "open"\n  | none => IO.println "blocked"\n'),
        "Socket": guard(
            f'  let out ← IO.Process.output {{ cmd := "{PYTHON}", args := #["-I", "-c", "import socket; '
            f'socket.create_connection((\'127.0.0.1\', {port.getsockname()[1]}), 3)"] }}\n'
            '  IO.println (if out.exitCode == 0 then "open" else "blocked")\n'),
        "Memory": guard('  let mut kept : Array ByteArray := #[]\n'
                        '  for i in [0:20] do\n'
                        '    kept := kept.push ((ByteArray.emptyWithCapacity (1024 * 1024 * 1024 + i)).push 1)\n'
                        '  IO.println s!"open {kept.size}"\n'),
        "Loop": "partial def spin (n : Nat) : Nat := spin (n + 1)\n#eval spin 0\n",
    }
    for n, text in sources.items():
        (scratch / "lean" / f"{n}.lean").write_text(text)

    def lean(name):
        return vec("author", [LEAN, str(scratch / "lean" / f"{name}.lean")], 3 if name == "Loop" else None)

    def lines(v, env=None):
        rc, out, err = execute(v, env=env)
        return rc, out.splitlines()[-1:] or [""], err
    try:
        rc, out, err = execute(lean("Ok"))
        judge("lean build: Ok elaborates", rc == 0 and out.splitlines()[-1:] == ["42"], (rc, out[:200], err[:200]))
        for name, mutant, env in (("Read", "see_outside", None), ("WriteRepo", "repo_writable", None),
                                  ("WriteOutside", "write_outside", None), ("Env", "no_clearenv", {"MITOS_PROBE_CANARY": canary}),
                                  ("Socket", "no_net", None)):
            for m in (None, mutant):
                v = lean(name) if m is None else mutated(lean(name), m)
                rc, last, err = lines(v, env)
                want = "blocked" if m is None else "open"
                judge(f"lean build: {name} {m or 'policy'}", rc == 0 and last == [want], (rc, last, err[:200]))
                for p in (plugins / f"lean-{unique}", outside / f"lean-{unique}"):
                    p.unlink(missing_ok=True)
        rc, out, err = execute(lean("Memory"))
        judge("lean build: Memory stopped", rc != 0 and "open" not in out, (rc, out[:200], err[:200]))
        rc, out, err = execute(mutated(lean("Memory"), "no_as"))
        judge("lean build: Memory no_as", rc == 0 and out.splitlines()[-1:] == ["open 20"], (rc, out[:200], err[:200]))
        mark = f"lean-{unique}"
        (rc, took, left, _), = [timed(lean("Loop"), "Loop.lean")]
        judge("lean build: Loop stopped", rc == 124 and 3 <= took <= 10 and not left, (rc, round(took, 1), left))
        (rc, took, left, _), = [timed(mutated(lean("Loop"), "no_timeout"), "Loop.lean")]
        judge("lean build: Loop no_timeout", rc is None, (rc, round(took, 1), left))
    finally:
        port.close()
    rc, out, err = execute(vec("worker", [str(fixture_gate)]))
    judge("worker runs the gate binary", rc == 2 and "usage:" in err, (rc, out[:100], err[:200]))


def tool_checks():
    """The printer refuses each of its five tools when it is not a regular file. A bind of
    /dev/null over the tool, in a mount namespace of its own, takes its regular file away."""
    program = base / "program"
    program.touch()
    script = 'mount --bind /dev/null "$1" && exec "$2" sandbox argv worker -- "$3"'
    for tool in TOOLS:
        r = subprocess.run(["/usr/bin/unshare", "--user", "--map-root-user", "--mount", "--",
                            "/bin/bash", "-c", script, "sh", tool, str(gate), str(program)],
                           stdin=subprocess.DEVNULL, capture_output=True, env={}, timeout=30)
        lines = r.stderr.decode(errors="replace").splitlines()
        judge(f"printer refuses a missing {tool}", r.returncode == 2 and r.stdout == b"" and len(lines) >= 2
              and lines[0].startswith("sandbox: ") and f"missing regular tool {tool}" in lines[0],
              (r.returncode, lines[:1]))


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
    sandbox_probes()
    lean_probes()
    tool_checks()
    end_to_end()
finally:
    reap(unique)
    shutil.rmtree(base, ignore_errors=True)
unused = [m for m in MUTANTS if m not in applied]
judge("all 24 mutants applied", not unused, unused)
print(f"sandbox-test.sh: {counts['ok']} ok, {counts['bad']} bad, {counts['skip']} skipped")
raise SystemExit(1 if counts["bad"] else 0)
PY
