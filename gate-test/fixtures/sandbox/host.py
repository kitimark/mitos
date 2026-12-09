# The host side of the sandbox probes (`Suite.SandboxProbes`): what Lean has no call for. Run as
# `python3 -I host.py <kind> ...` with an empty environment. Each kind is one condition of #988's
# probes that the launching process must set up: a pseudo-terminal, a socket pair, a listener.
#   listen <abstract-name>     listen on 127.0.0.1 and on an abstract Unix socket, print
#                              `<tcp port>` and wait to be killed
#   socket0 <command...>       run the command with one end of a socket pair on descriptor 0
#   terminal0 <command...>     run the command with a terminal (the slave of a pty) on descriptor 0
#   ctty <command...>          run the command in a session whose controlling terminal is a pty
# The pty and the socket pair stay open here until the command ends. The command's descriptors 1
# and 2 are this process's own, and its exit code is this process's.
import fcntl
import os
import pty
import signal
import socket
import subprocess
import sys
import termios

kind, *rest = sys.argv[1:]


def finish(r):
    sys.exit(r.returncode if r.returncode >= 0 else 128 - r.returncode)


if kind == "listen":
    tcp = socket.socket()
    tcp.bind(("127.0.0.1", 0))
    tcp.listen()
    abstract = socket.socket(socket.AF_UNIX)
    abstract.bind("\0" + rest[0])
    abstract.listen()
    print(tcp.getsockname()[1], flush=True)
    signal.pause()
elif kind == "socket0":
    ours, theirs = socket.socketpair()
    finish(subprocess.run(rest, stdin=theirs))
elif kind == "terminal0":
    master, terminal = pty.openpty()
    finish(subprocess.run(rest, stdin=terminal))
elif kind == "ctty":
    master, slave = pty.openpty()

    def controlling():
        os.setsid()
        fcntl.ioctl(slave, termios.TIOCSCTTY, 0)
    finish(subprocess.run(rest, stdin=subprocess.DEVNULL, preexec_fn=controlling))
else:
    sys.exit(f"host.py: unknown kind {kind}")
