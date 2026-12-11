import MitosGate.Sandbox
import MitosGate.Worker

/-!
The launch of `Suite.SandboxProbes`' probes whose condition is on the launching side. Lean cannot
change its own descriptors 0 to 2 or its environment, so for such a probe a caller (`bash`,
`host.py`, `unshare --map-root-user`) sets the condition and runs `lean --run` on this file:

- `check` prints `launch ready`. The suite's first case runs it, so a fixture that no longer
  elaborates fails there first.
- `spawn worker <seconds> <cmd> <args>...` and
  `spawn author <seconds> <repo> <toolchain> <workspace> <scratch> <cmd> <args>...` start
  `cmd args` through `Sandbox.spawn`, under the worker policy of `cmd` or the author policy of the
  four paths, with the time limit lowered to `seconds` (`-` keeps the policy's). The command's
  standard output and error are copied to this process's, and its exit code is this process's. A
  refusal prints one `launch refused: <reason>` line for each reason on standard error and exits
  125. A command line it cannot read exits 2.
- `worker-launch <seconds> <cmd> <args>...` starts `cmd args` through `Worker.launch` under the
  worker policy of `cmd`, with no input, and copies its output as `spawn` does. Its exit code is
  the command's; a refusal prints the same lines and exits 125, and any other end of the launch
  prints `launch: <status>` and exits 1.

It prints nothing else, so a caller's descriptor 1 or 2 holds only what the command printed, and a
write that fails, on a closed descriptor 2, is dropped.
-/

open MitosGate

def tighten (p : Sandbox.Policy) (seconds : String) : Except String Sandbox.Policy :=
  if seconds == "-" then .ok p
  else match seconds.toNat? with
    | some n => p.tighten n
    | none => .error s!"expected a number of seconds or -, got {seconds}"

def policyOf : List String → Except String (Sandbox.Policy × String × List String)
  | "worker" :: seconds :: cmd :: args => do
    return (← tighten (Sandbox.worker (← Sandbox.AbsPath.parse cmd)) seconds, cmd, args)
  | "author" :: seconds :: repo :: toolchain :: ws :: scratch :: cmd :: args => do
    let parse := Sandbox.AbsPath.parse
    let paths ← Sandbox.AuthorPaths.make (← parse repo) (← parse toolchain) (← parse ws)
      (← parse scratch)
    return (← tighten (Sandbox.author paths) seconds, cmd, args)
  | _ => .error "expected spawn worker <seconds> <cmd> <args>... or spawn author <seconds> <repo> <toolchain> <workspace> <scratch> <cmd> <args>..."

/-- Write `bytes` to `s`, and drop a failure. -/
def put (s : IO.FS.Stream) (bytes : ByteArray) : IO Unit := do
  try
    s.write bytes
    s.flush
  catch _ => pure ()

def main (args : List String) : IO UInt32 := do
  match args with
  | ["check"] =>
    put (← IO.getStdout) "launch ready\n".toUTF8
    return 0
  | "spawn" :: rest =>
    match policyOf rest with
    | .error e =>
      put (← IO.getStderr) s!"launch: {e}\n".toUTF8
      return 2
    | .ok (policy, cmd, cmdArgs) =>
      match ← Sandbox.spawn policy cmd cmdArgs.toArray with
      | .error rs =>
        put (← IO.getStderr) (String.join (rs.map fun r => s!"launch refused: {r.message}\n")).toUTF8
        return 125
      | .ok child =>
        let out ← IO.asTask child.stdout.readBinToEnd .dedicated
        let err ← IO.asTask child.stderr.readBinToEnd .dedicated
        let code ← child.wait
        put (← IO.getStdout) (← IO.ofExcept (← IO.wait out))
        put (← IO.getStderr) (← IO.ofExcept (← IO.wait err))
        return code
  | "worker-launch" :: rest =>
    match policyOf ("worker" :: rest) with
    | .error e =>
      put (← IO.getStderr) s!"launch: {e}\n".toUTF8
      return 2
    | .ok (policy, cmd, cmdArgs) =>
      let r ← Worker.launch policy cmd cmdArgs.toArray .empty
      put (← IO.getStdout) r.out
      put (← IO.getStderr) r.err.toUTF8
      match r.status with
      | .ok => return 0
      | .exited n => return n
      | .refused rs =>
        put (← IO.getStderr) (String.join (rs.map fun r => s!"launch refused: {r.message}\n")).toUTF8
        return 125
      | s =>
        put (← IO.getStderr) s!"launch: {s.tag}\n".toUTF8
        return 1
  | _ =>
    put (← IO.getStderr) "launch: expected check, spawn or worker-launch\n".toUTF8
    return 2
