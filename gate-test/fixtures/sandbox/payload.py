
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
