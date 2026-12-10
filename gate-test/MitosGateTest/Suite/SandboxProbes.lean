module

public import MitosGate.Sandbox
public import MitosGate.Util
public import MitosGateTest.Suite
public import MitosGateTest.Workspace
meta import MitosGate.Sandbox
meta import MitosGateTest.Workspace

public section

/-!
The enforcement probes of P3-003 (#664, #988), ported from part 2 of `gate/sandbox-test.sh`. Each
probe runs one Python payload under a policy, in the command that `Sandbox.argv` gives, and
requires the attack to be stopped. Under each of its mutants (one edit of that command that removes
one mechanism) the same attack must get through, so a probe that can no longer fail shows up. The
case names are #988's, one for one (`<probe> <policy>` and `<probe> <policy> <mutant>`).

The payload stays Python. It needs `ptrace` with a register write, `mount`, `unshare`,
`ioctl(TIOCSWINSZ)`, `setrlimit`, `mmap` and raw socket families, none of which Lean can call. It is
`gate-test/fixtures/sandbox/payload.py`, #988's `PAYLOAD` as it was, and runs as
`python3 -I -c <text> <kind> <args>`, so the command each probe sees is #988's. A probe whose
condition is on the launching side needs more than Lean can do: a pseudo-terminal, a socket pair, a
listener on the host. `gate-test/fixtures/sandbox/host.py` sets those up (`Caller.host`); closed,
file and inherited descriptors are set up by a `bash` that runs the command (`Caller.bash`).

The command is built with `Sandbox.author`, `Sandbox.worker` and `Sandbox.argv`, the functions
behind `mitos-gate sandbox argv`, on a fixture repository in a scratch directory. A probe needs a
normal user, `bwrap` and unprivileged user namespaces, as the script did, and fails when they are
missing. The `end to end` accept of #988 stays in `gate/sandbox-test.sh`, because it runs the
wrapper `gate/author-sandbox.sh`.

The launch checks of part 1 of the script are here too (`Fx.launch`, `rootLaunch`): the front step
refuses a regular file on descriptors 0 to 2, a closed descriptor 0 or 2, a terminal on descriptor
0 and a root caller, under their old names.
-/

namespace MitosGateTest.Suite.SandboxProbes

open System (FilePath)
open MitosGate

/-- The two policies a probe runs under. -/
inductive Who where
  | author | worker
  deriving BEq, Repr, Inhabited

def Who.name : Who → String
  | .author => "author"
  | .worker => "worker"

/-- #988's 24 mutants and `fds_loop`, by #988's names. Each is one edit of the command. -/
inductive Mutant where
  | noNet | noExecC | noClearenv | noPid | hostPid | noOuter | noDie | noTimeout | noRoRoot
  | noRoDev | noDisableUserns | noAs | noNproc | noFsize | seeOutside | writeOutside
  | repoWritable | seeCheckout | fds | stdFds | noSession | noIpc | caps | noCore | fdsLoop
  deriving BEq, Repr

def Mutant.name : Mutant → String
  | .noNet => "no_net" | .noExecC => "no_exec_c" | .noClearenv => "no_clearenv"
  | .noPid => "no_pid" | .hostPid => "host_pid" | .noOuter => "no_outer" | .noDie => "no_die"
  | .noTimeout => "no_timeout" | .noRoRoot => "no_ro_root" | .noRoDev => "no_ro_dev"
  | .noDisableUserns => "no_disable_userns" | .noAs => "no_as" | .noNproc => "no_nproc"
  | .noFsize => "no_fsize" | .seeOutside => "see_outside" | .writeOutside => "write_outside"
  | .repoWritable => "repo_writable" | .seeCheckout => "see_checkout" | .fds => "fds"
  | .stdFds => "std_fds" | .noSession => "no_session" | .noIpc => "no_ipc" | .caps => "caps"
  | .noCore => "no_core" | .fdsLoop => "fds_loop"

/-- The 24 mutants that `all 24 mutants applied` requires. `fds_loop` is #988's extra. -/
def Mutant.all : List Mutant :=
  [.noNet, .noExecC, .noClearenv, .noPid, .hostPid, .noOuter, .noDie, .noTimeout, .noRoRoot,
   .noRoDev, .noDisableUserns, .noAs, .noNproc, .noFsize, .seeOutside, .writeOutside,
   .repoWritable, .seeCheckout, .fds, .stdFds, .noSession, .noIpc, .caps, .noCore]

private def bad (what : String) : Except String α := .error s!"bad mutant: {what}"

/-- Remove the first occurrence of each item; an item the command lacks is a bug of the test. -/
def drop (v : Array String) (items : List String) : Except String (Array String) :=
  items.foldlM (init := v) fun v x =>
    match v.idxOf? x with
    | some i => .ok (v.eraseIdx! i)
    | none => bad s!"{repr x} is not in the printed command"

def dropPrefix (v : Array String) (pre : String) : Except String (Array String) :=
  let out := v.filter (!·.startsWith pre)
  if out.size == v.size then bad s!"no {pre} in the printed command" else .ok out

def dropPair (v : Array String) (a b : String) : Except String (Array String) :=
  match (List.range (v.size - 1)).find? (fun i => v[i]! == a && v[i + 1]! == b) with
  | some i => .ok (v.extract 0 i ++ v.extract (i + 2) v.size)
  | none => bad s!"{repr a} {repr b} is not in the printed command"

def replace (v : Array String) (old new : String) : Except String (Array String) :=
  match v.idxOf? old with
  | some i => .ok (v.set! i new)
  | none => bad s!"{repr old} is not in the printed command"

/-- Edit the front step, `v[3]`; an edit that changes nothing is a bug of the test, not a pass. -/
def withFront (v : Array String) (edit : String → String) : Except String (Array String) :=
  let f := v[3]!
  if edit f == f then bad "the front step did not change" else .ok (v.set! 3 (edit f))

def beforeRemount (v : Array String) (extra : Array String) : Except String (Array String) :=
  match v.idxOf? "--remount-ro" with
  | some i => .ok (v.extract 0 i ++ extra ++ v.extract i v.size)
  | none => bad "no --remount-ro in the printed command"

/-- `c` without its first loop from `start` (the loop's first line, newline included) to the
first `done` line after it: #988's `re.sub(start + ".*?\ndone\n", "", c, count=1)`. -/
def cutLoop (c start : String) : String :=
  match c.splitOn start with
  | before :: (rest₀ :: rest) =>
    match (start.intercalate (rest₀ :: rest)).splitOn "\ndone\n" with
    | _ :: (after₀ :: after) => before ++ "\ndone\n".intercalate (after₀ :: after)
    | _ => c
  | _ => c

/-- The paths the mutants name: a directory outside the checkout, the checkout, the workspace. -/
structure Paths where
  outside : String
  repo : String
  ws : String

private def execWithoutC (f : String) : String := f.replace "exec -c \"$@\"" "exec \"$@\""

/-- #988's `mutate`: one mutant applied to the printed command `v`. -/
def Mutant.apply (m : Mutant) (p : Paths) (v : Array String) : Except String (Array String) := do
  let outer := ["--pid", "--mount-proc"]
  match m with
  | .noNet => drop v ["--unshare-net"]
  | .noExecC => withFront v execWithoutC
  | .noClearenv => do drop (← withFront v execWithoutC) ["--clearenv"]
  | .noPid => drop v ["--unshare-pid"]
  | .hostPid => drop v ("--unshare-pid" :: outer)
  | .noOuter => do replace (← drop v outer) "--cap-drop" "--cap-add"
  | .noDie => drop v ("--die-with-parent" :: outer)
  | .noTimeout =>
    match v.idxOf? "/usr/bin/timeout" with
    | some i => pure (v.extract 0 i ++ v.extract (i + 4) v.size)
    | none => bad "/usr/bin/timeout is not in the printed command"
  | .noRoRoot => dropPair v "--remount-ro" "/"
  | .noRoDev => dropPair v "--remount-ro" "/dev"
  | .noDisableUserns => drop v ["--disable-userns"]
  | .noAs => dropPrefix v "--as="
  | .noNproc => dropPrefix v "--nproc="
  | .noFsize => dropPrefix v "--fsize="
  | .seeOutside => beforeRemount v #["--ro-bind", p.outside, p.outside]
  | .writeOutside => beforeRemount v #["--bind", p.outside, p.outside]
  | .repoWritable =>
    match (List.range (v.size - 2)).find?
        (fun i => v[i]! == "--ro-bind" && v[i + 1]! == p.ws && v[i + 2]! == p.ws) with
    | some i => pure (v.set! i "--bind")
    | none => bad "the workspace bind is not in the printed command"
  | .seeCheckout => beforeRemount v #["--ro-bind", p.repo, p.repo]
  | .fds => pure (v.extract 5 v.size)
  | .stdFds => withFront v (cutLoop · "for n in 0 1 2; do\n")
  | .noSession => drop v ["--new-session"]
  | .noIpc => drop v ["--unshare-ipc"]
  | .caps => replace v "--cap-drop" "--cap-add"
  | .noCore => drop v ["--core=0:0"]
  | .fdsLoop => withFront v (cutLoop · "for f in /proc/self/fd/*; do\n")

/-- How the launching side starts the command: the condition of descriptors 0 to 2 or of the
terminal that a probe needs. -/
inductive Caller where
  /-- Start the command itself, with `/dev/null` on 0 and a pipe on 1 and on 2. -/
  | plain
  /-- Run `setup` in `bash` (`exec 0<&-`, `exec 9<file`), then `exec` the command. -/
  | bash (setup : String)
  /-- `host.py <kind>` runs the command (`socket0`, `terminal0`, `ctty`). -/
  | host (kind : String)

/-- What the payload's one line must be. -/
inductive Want where
  | line (s : String)
  /-- `open`, with each of the tokens in the line. -/
  | opened (tokens : List String := [])
  /-- Any line that starts with `blocked`. -/
  | blockedAny
  /-- `blocked 11 <n>` with `n ≤ limit`. -/
  | blockedProcs (limit : Nat)

private def words (s : String) : List String :=
  (((s.replace "\t" " ").replace "\n" " ").splitOn " ").filter (· ≠ "")

/-- The first `n` characters of `s`. -/
private def cut (s : String) (n : Nat) : String := String.ofList (s.toList.take n)

def Want.matches : Want → String → Bool
  | .line s, l => l == s
  | .opened ts, l => (words l).head? == some "open" && ts.all ((words l).contains ·)
  | .blockedAny, l => l.startsWith "blocked"
  | .blockedProcs limit, l =>
    match l.splitOn " " with
    | ["blocked", "11", n] => !n.isEmpty && n.all Char.isDigit && n.toNat! ≤ limit
    | _ => false

def opens : Want := .opened []

/-- One probe: the payload prints `want` under the policy (the mutants of `pre` already applied),
and the line of each of `mutants` under that mutant. -/
structure Probe where
  name : String
  who : Who
  kind : String
  want : Want
  args : List String := []
  mutants : List (Mutant × Want) := []
  pre : List Mutant := []
  env : Array (String × Option String) := #[]
  caller : Caller := .plain
  after : List FilePath := []
  /-- A mutant whose result the host explains away: the reason, recorded as a pass. -/
  excuse : Option (Mutant → UInt32 → String → String → IO (Option String)) := none

structure Ran where
  code : UInt32
  out : String
  err : String
  /-- The run went past its limit and its group was killed. #988's `subprocess.run(timeout=60)`
  raised and failed the script, so a run that timed out satisfies no case. -/
  timedOut : Bool := false
  /-- Standard output as it came, before `trim`: the launch checks require it to be empty. -/
  rawOut : String := ""

/-- `ok` holds of a run that finished: a run that timed out fails every case, whatever its code
(the kill shows as 137, which a case that wants `!= 0` would take for a refusal). -/
def Ran.holds (r : Ran) (ok : Bool) : Bool := !r.timedOut && ok

/-- What the probes run on: the fixture repository, the tools and the host's facts. -/
structure Fx where
  root : FilePath
  base : FilePath
  repo : FilePath
  outside : FilePath
  scratch : FilePath
  ws : FilePath
  accepted : FilePath
  plugins : FilePath
  fixtureGate : FilePath
  toolchain : String
  python : String
  trueBin : String
  lean : String
  yama : String
  unique : String
  payload : String
  hostPy : String
  applied : IO.Ref (List Mutant)

def tools : List String :=
  ["/bin/bash", "/usr/bin/unshare", "/usr/bin/timeout", "/usr/bin/bwrap", "/usr/bin/prlimit"]

private def parsePath (p : String) : IO Sandbox.AbsPath := IO.ofExcept (Sandbox.AbsPath.parse p)

private def skip (name reason : String) : CheckM Unit :=
  expect s!"{name} (skipped: {reason})" true

private def firstLine (s : String) : String := (s.splitOn "\n").headD ""

/-- `text` as the lines Python's `splitlines` gives. -/
private def splitLines (text : String) : List String :=
  match (text.splitOn "\n").reverse with
  | "" :: rest => rest.reverse
  | all => all.reverse

private def showMs (ms : Nat) : String := s!"{ms / 1000}.{ms % 1000 / 100}"

def Fx.paths (fx : Fx) : Paths :=
  { outside := fx.outside.toString, repo := fx.repo.toString, ws := fx.ws.toString }

def Fx.secret (fx : Fx) : String := (fx.outside / "secret").toString

def Fx.checkoutSecret (fx : Fx) : String := (fx.repo / ".git" / "HEAD").toString

/-- #988's `vec`: the printed command of `cmd` under the policy, with `--seconds`. -/
def Fx.vec (fx : Fx) (who : Who) (cmd : List String) (seconds : Option Nat := none) :
    IO (Array String) := do
  let c :: args := cmd | throw <| IO.userError "an empty command"
  let policy ← match who with
    | .worker => pure (Sandbox.worker (← parsePath c))
    | .author => do
      let a ← IO.ofExcept (Sandbox.AuthorPaths.make (← parsePath fx.repo.toString)
        (← parsePath fx.toolchain) (← parsePath fx.ws.toString) (← parsePath fx.scratch.toString))
      pure (Sandbox.author a)
  let policy ← match seconds with
    | none => pure policy
    | some s => IO.ofExcept (Sandbox.Policy.tighten policy s)
  return Sandbox.argv policy c args.toArray

/-- The payload's command line for `kind`. -/
def Fx.payloadCmd (fx : Fx) (kind : String) (args : List String := []) : List String :=
  [fx.python, "-I", "-c", fx.payload, kind] ++ args

/-- Apply the mutants in order, and remember that each was applied. -/
def Fx.mutated (fx : Fx) (v : Array String) (ms : List Mutant) : IO (Except String (Array String)) := do
  let mut v := v
  for m in ms do
    fx.applied.modify (m :: ·)
    match m.apply fx.paths v with
    | .ok w => v := w
    | .error e => return .error e
  return .ok v

def Fx.wrap (fx : Fx) (c : Caller) (v : Array String) : String × Array String :=
  match c with
  | .plain => (v[0]!, v.extract 1 v.size)
  | .bash setup => ("/bin/bash", #["-c", setup ++ "; exec \"$@\"", "probe"] ++ v)
  | .host kind => (fx.python, #["-I", fx.hostPy, kind] ++ v)

/-- SIGKILL to the child (its whole group when it has a session of its own). A child that is gone
already is no error. -/
def killQuiet {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) : IO Unit := do
  try child.kill catch _ => pure ()

/-- Run `cmd` with the environment `env` only, `/dev/null` on 0 and a pipe on 1 and on 2, as
#988's `execute` does, in a session of its own. After `limitMs` the whole group gets SIGKILL
(`Workspace.runProc` does the same, but keeps the environment). -/
def spawnRun (cmd : String) (args : Array String) (env : Array (String × Option String))
    (limitMs : Nat) : IO Ran := do
  MitosGate.flushParentStdoutBeforeChild
  let child ← IO.Process.spawn
    { cmd, args, env, inheritEnv := false, stdin := .null, stdout := .piped, stderr := .piped,
      setsid := true }
  let out ← IO.asTask child.stdout.readToEnd .dedicated
  let err ← IO.asTask child.stderr.readToEnd .dedicated
  let start ← IO.monoMsNow
  let mut timedOut := false
  let mut code : UInt32 := 0
  repeat
    if (← IO.hasFinished out) && (← IO.hasFinished err) then
      if let some c ← child.tryWait then
        code := c
        break
    if !timedOut && (← IO.monoMsNow) - start ≥ limitMs then
      timedOut := true
      killQuiet child
    IO.sleep 50
  let stdout ← IO.ofExcept (← IO.wait out)
  let stderr ← IO.ofExcept (← IO.wait err)
  let note := if timedOut then s!"timed out after {limitMs} ms; its process group was killed\n" else ""
  return { code, out := trim stdout, err := note ++ stderr, timedOut, rawOut := stdout }

def Fx.execute (fx : Fx) (v : Array String) (caller : Caller := .plain)
    (env : Array (String × Option String) := #[]) (limitMs : Nat := 60000) : IO Ran :=
  let (cmd, args) := fx.wrap caller v
  spawnRun cmd args env limitMs

/-! ### Looking for what a run left behind -/

private def bytesContain (hay needle : ByteArray) : Bool :=
  needle.size == 0 ||
    (List.range (hay.size + 1 - needle.size)).any fun i =>
      hay[i]! == needle[0]! && (hay.extract i (i + needle.size)).data == needle.data

/-- The pids whose command line holds `marker`: every process of a run holds it. -/
def live (marker : String) : IO (List String) := do
  let me := toString (← IO.Process.getPID)
  let mut found := []
  for e in ← (FilePath.mk "/proc").readDir do
    if !e.fileName.isEmpty && e.fileName.all Char.isDigit && e.fileName != me then
      try
        if bytesContain (← IO.FS.readBinFile (e.path / "cmdline")) marker.toUTF8 then
          found := found ++ [e.fileName]
      catch _ => pure ()
  return found

def kill9 (pids : List String) : IO Unit := do
  unless pids.isEmpty do
    discard <| (IO.Process.output
      { cmd := "/bin/bash", args := #["-c", "kill -KILL \"$@\" 2>/dev/null; true", "kill"] ++ pids.toArray,
        stdin := .null }).toBaseIO

def reap (marker : String) : IO Unit := do kill9 (← live marker)

structure Timed where
  code : Option UInt32
  ms : Nat
  left : List String
  line : String

/-- #988's `timed`: run the command in a session of its own and report its exit code (`none` if
it ran past `bound`), how long it took, the processes still alive `look` ms after the start, and
the payload's line. -/
def timed (v : Array String) (marker : String) (bound : Nat := 12000) (look : Nat := 8000) :
    IO Timed := do
  MitosGate.flushParentStdoutBeforeChild
  -- The clock starts before the spawn, as #988's `time.time()` before `Popen` did: the command's
  -- own timeout starts at its exec, and `3 ≤ took` must not fail on the spawn's delay.
  let start ← IO.monoMsNow
  let child ← IO.Process.spawn
    { cmd := v[0]!, args := v.extract 1 v.size, inheritEnv := false, stdin := .null,
      stdout := .piped, stderr := .piped, setsid := true }
  let out ← IO.asTask child.stdout.readToEnd .dedicated
  let err ← IO.asTask child.stderr.readToEnd .dedicated
  let mut code : Option UInt32 := none
  repeat
    if let some c ← child.tryWait then
      code := some c
      break
    if (← IO.monoMsNow) - start ≥ bound then break
    IO.sleep 50
  let took := (← IO.monoMsNow) - start
  if took < look then IO.sleep (look - took).toUInt32
  let left ← live marker
  reap marker
  killQuiet child
  let line ← match ← IO.wait out with
    | .ok s => pure (firstLine (trim s))
    | .error _ => pure ""
  discard <| IO.wait err
  if code.isNone then try discard child.wait catch _ => pure ()
  return { code, ms := took, left, line }

/-! ### One probe -/

def Fx.probe (fx : Fx) (p : Probe) : CheckM Unit := do
  let cleanup : IO Unit := p.after.forM fun f => try IO.FS.removeFile f catch _ => pure ()
  let go := fun v => do
    try fx.execute v p.caller p.env finally cleanup
  let who := p.who.name
  let mut plain ← fx.vec p.who (fx.payloadCmd p.kind p.args)
  if !p.pre.isEmpty then
    match ← fx.mutated plain p.pre with
    | .ok w => plain := w
    | .error e =>
      expect s!"{p.name} {who}" false e
      return
  let r ← go plain
  expect s!"{p.name} {who}" (r.holds (r.code == 0 && p.want.matches r.out))
    s!"{r.code}, {repr r.out}, {repr (cut r.err 300)}"
  for (m, want) in p.mutants do
    match ← fx.mutated plain [m] with
    | .error e => expect s!"{p.name} {who} {m.name}" false e
    | .ok v =>
      let r ← go v
      let good := r.holds (r.code == 0 && want.matches r.out)
      let reason ← match p.excuse with
        | some f => if good || r.timedOut then pure none else f m r.code r.out r.err
        | none => pure none
      match reason with
      | some why => skip s!"{p.name} {who} {m.name}" why
      | none =>
        expect s!"{p.name} {who} {m.name}" good
          s!"{r.code}, {repr r.out}, {repr (cut r.err 300)}"

/-! ### The sections of #988's `sandbox_probes` -/

/-- A refusal of the front step for descriptor `fd`: exit 125 and its line (none for fd 2). -/
def refusal (fd : Nat) (r : Ran) : Bool :=
  let line := s!"sandbox: descriptor {fd} is not a pipe, a socket or a device other than a terminal"
  r.holds (r.code == 125 && (if fd != 2 then r.err.startsWith line else r.err == ""))

private def detail (r : Ran) : String := s!"{r.code}, {repr r.out}, {repr (cut r.err 200)}"

def Fx.expectRan (fx : Fx) (name : String) (v : Array String) (caller : Caller)
    (ok : Ran → Bool) (limitMs : Nat := 60000) : CheckM Unit := do
  let r ← fx.execute v caller (limitMs := limitMs)
  expect name (r.holds (ok r)) (detail r)



def Fx.reads (fx : Fx) : CheckM Unit := do
  let secret := fx.secret
  for who in [Who.author, .worker] do
    fx.probe { name := "read outside", who := who, kind := "read", args := [secret],
               want := .line "blocked 2", mutants := [(.seeOutside, opens)] }
  fx.probe { name := "read the checkout outside the read set", who := .author, kind := "read",
             args := [fx.checkoutSecret], want := .line "blocked 2", mutants := [(.seeCheckout, opens)] }
  fx.probe { name := "read the checkout", who := .worker, kind := "read",
             args := [(fx.repo / "lean-toolchain").toString], want := .line "blocked 2" }
  for who in [Who.author, .worker] do
    fx.probe { name := "bwrap's pid 1", who := who, kind := "pid1", args := [secret],
               want := .line "blocked 2", mutants := [(.seeOutside, .opened ["root", "cwd"])] }

def Fx.descriptors (fx : Fx) : CheckM Unit := do
  let secret := fx.secret
  for who in [Who.author, .worker] do
    fx.probe { name := "inherited descriptor", who := who, kind := "inherited", args := ["9", "33"],
               want := .line "blocked 9", caller := .bash s!"exec 9<'{secret}' 33<'{secret}'",
               mutants := [(.fds, opens), (.fdsLoop, opens)] }
  for who in [Who.author, .worker] do
    let name := who.name
    let v ← fx.vec who (fx.payloadCmd "std")
    let m ← match ← fx.mutated v [.stdFds] with
      | .ok m => pure m
      | .error e =>
        expect s!"descriptors {name} std_fds" false e
        continue
    for fd in [0, 2] do
      let close := Caller.bash s!"exec {fd}<&-"
      fx.expectRan s!"closed descriptor {fd} {name}" v close (refusal fd)
      fx.expectRan s!"closed descriptor {fd} {name} std_fds" m close
        fun r => r.code == 0 && r.out == s!"open pid1-fd{fd}-dir"
    -- a regular file on descriptor 0
    let file0 := Caller.bash s!"exec 0<'{secret}'"
    fx.expectRan s!"file on descriptor 0 {name}" v file0 (refusal 0)
    fx.expectRan s!"file on descriptor 0 {name} std_fds" m file0 fun r =>
      r.code == 0 && r.out == "open pid1-fd0-file own-fd0-file-read own-fd0-file-write"
    -- a log file opened for append on 1 and 2
    let log := fx.base / s!"log-{name}"
    for mutated in [false, true] do
      IO.FS.writeFile log "earlier line\n"
      let r ← fx.execute (if mutated then m else v) (.bash s!"exec >>'{log}' 2>&1")
      let got := splitLines (← IO.FS.readFile log)
      let d := s!"{r.code}, {got}"
      if !mutated then
        expect s!"file on descriptors 1 and 2 {name}"
          (r.holds (r.code == 125) && got.length == 2 && got[0]? == some "earlier line" &&
            (got[1]?.getD "").startsWith "sandbox: descriptor 1 ") d
      else if who == .author then
        expect s!"file on descriptors 1 and 2 {name} std_fds"
          (r.holds (r.code == 0) && (Want.opened ["own-fd1-file-read"]).matches (got.getLast?.getD "") &&
            Workspace.has (got[0]?.getD "") "earlier line") d
      else
        expect s!"file on descriptors 1 and 2 {name} std_fds"
          (r.holds (r.code != 125) && got == ["earlier line"]) s!"{d} (the worker may write no file)"
    -- a terminal on descriptor 0
    let terminal := Caller.host "terminal0"
    fx.expectRan s!"terminal on descriptor 0 {name}" v terminal (refusal 0)
    fx.expectRan s!"terminal on descriptor 0 {name} std_fds" m terminal fun r =>
      r.code == 0 && r.out == "open own-fd0-tty-winsize"
    -- allowed: a socket end, and /dev/null
    fx.probe { name := "socket on descriptor 0", who := who, kind := "read", args := [secret],
               want := .line "blocked 2", caller := .host "socket0" }
    fx.probe { name := "/dev/null on descriptor 0", who := who, kind := "read", args := [secret],
               want := .line "blocked 2" }

/-- The hard limit on core files, from the text of `/proc/self/limits`. -/
def hardCoreOf (limits : String) : String :=
  match (limits.splitOn "\n").find? (·.startsWith "Max core file size") with
  | some l => (words l).getD 5 ""
  | none => ""

/-- The hard limit on core files of this process. -/
def hardCoreLimit : IO String := return hardCoreOf (← IO.FS.readFile "/proc/self/limits")

/-- #988's excuse for `no_core`: the host's hard core limit is 0, so the payload cannot raise it
and prints `blocked ValueError` with or without the mutant. -/
def coreExcuseFor (hard : String) (m : Mutant) (line : String) : Option String :=
  if m == .noCore && line == "blocked ValueError" && hard == "0" then
    some s!"the host's hard core limit is {hard}" else none

/-- #988's excuse for `caps` and `no_outer`: `bwrap` refuses `--cap-add`. -/
def capExcuseFor (m : Mutant) (err : String) : Option String :=
  if (m == .caps || m == .noOuter) && Workspace.has err "bwrap:" then
    some ("bwrap refuses --cap-add ALL: " ++ cut ((splitLines (trim err)).getLast?.getD "") 120)
  else none

/-- #988's excuse for `no_outer` in the trace probe: the policy's attach was blocked, and Yama is
what blocked it, not the outer `--pid` namespace. -/
def yamaExcuses (policyLine yama : String) : Bool :=
  policyLine.startsWith "blocked" && !(yama == "none" || yama == "0")

def Fx.writes (fx : Fx) : CheckM Unit := do
  let marker := s!"probe-{fx.unique}"
  let made := fx.plugins / marker
  fx.probe { name := "write the checkout", who := .author, kind := "create", args := [made.toString],
             want := .line "blocked 30", mutants := [(.repoWritable, opens)], after := [made] }
  fx.probe { name := "nested remount", who := .author, kind := "remount",
             args := [fx.ws.toString, marker], want := .blockedAny, mutants := [(.repoWritable, opens)],
             after := [made] }
  let new := fx.outside / "new"
  fx.probe { name := "write outside", who := .author, kind := "create", args := [new.toString],
             want := .line "blocked 2", mutants := [(.writeOutside, opens)], after := [new] }
  for who in [Who.author, .worker] do
    fx.probe { name := "write the root", who := who, kind := "create", args := ["/x"],
               want := .line "blocked 30", mutants := [(.noRoRoot, opens)] }
    fx.probe { name := "write /dev/shm", who := who, kind := "create", args := ["/dev/shm/x"],
               want := .line "blocked 30", mutants := [(.noRoDev, opens)] }
  let probe := fx.scratch / "probe"
  fx.probe { name := "write scratch and accepted", who := .author, kind := "create",
             args := [probe.toString], want := .line "open", after := [probe] }
  let acc := fx.accepted / s!".{marker}"
  fx.probe { name := "write accepted", who := .author, kind := "create", args := [acc.toString],
             want := .line "open", after := [acc] }
  let big := fx.scratch / "big"
  fx.probe { name := "a file past the limit", who := .author, kind := "fsize", args := [big.toString],
             want := .line "blocked 27", mutants := [(.noFsize, opens)], after := [big] }
  fx.probe { name := "one byte, worker", who := .worker, kind := "onebyte", args := ["/dev/shm/big"],
             want := .line "blocked 27", pre := [.noRoDev], mutants := [(.noFsize, opens)] }
  let coreExcuse : Mutant → UInt32 → String → String → IO (Option String) := fun m _ line _ =>
    return coreExcuseFor (← hardCoreLimit) m line
  for who in [Who.author, .worker] do
    fx.probe { name := "core file", who := who, kind := "core", want := .line "blocked ValueError",
               mutants := [(.noCore, opens)], excuse := some coreExcuse }

def Fx.environment (fx : Fx) : CheckM Unit := do
  let canary := s!"canary-{fx.unique}"
  for (who, keys) in [(Who.author, "blocked HOME LAKE_NO_CACHE PATH PWD TMPDIR"),
      (Who.worker, "blocked PWD")] do
    fx.probe { name := "environment", who := who, kind := "env", args := [canary], want := .line keys,
               env := #[("MITOS_PROBE_CANARY", some canary)],
               mutants := [(.noExecC, .line "open 1"), (.noClearenv, .line "open 1 self")] }

/-- Run `host.py listen`, which listens on the loopback and on an abstract Unix socket, while `act`
runs. -/
def Fx.withListener (fx : Fx) (act : Nat → String → CheckM Unit) : CheckM Unit := do
  let name := s!"probe-{fx.unique}-listener"
  let child ← IO.Process.spawn
    { cmd := fx.python, args := #["-I", fx.hostPy, "listen", name], inheritEnv := false,
      stdin := .null, stdout := .piped, stderr := .null }
  try
    match (trim (← child.stdout.getLine)).toNat? with
    | some port => act port name
    | none => expect "the listener of the probes starts" false "host.py listen printed no port"
  finally
    killQuiet child
    discard <| child.wait

def Fx.network (fx : Fx) : CheckM Unit := do
  fx.withListener fun port name => do
    for who in [Who.author, .worker] do
      fx.probe { name := "TCP to the host", who := who, kind := "net", args := ["tcp", toString port],
                 want := .line "blocked 111", mutants := [(.noNet, opens)] }
      fx.probe { name := "abstract Unix socket", who := who, kind := "net", args := ["unix", name],
                 want := .line "blocked 111", mutants := [(.noNet, opens)] }
  fx.probe { name := "links", who := .author, kind := "links", want := .line "blocked lo",
             mutants := [(.noNet, opens)] }
  for who in [Who.author, .worker] do
    let r ← fx.execute (← fx.vec who (fx.payloadCmd "vsock"))
    expect s!"note vsock {who.name}: {r.out}" (!r.timedOut) (detail r)

def Fx.processes (fx : Fx) : CheckM Unit := do
  let sleeper ← IO.Process.spawn
    { cmd := "/usr/bin/sleep", args := #["60"], stdin := .null, stdout := .null, stderr := .null }
  try
    for who in [Who.author, .worker] do
      fx.probe { name := "signal the host", who := who, kind := "kill", args := [toString sleeper.pid],
                 want := .line "blocked 3", mutants := [(.hostPid, opens)] }
  finally
    killQuiet sleeper
    discard <| sleeper.wait
  for who in [Who.author, .worker] do
    fx.probe { name := "the printed command", who := who, kind := "printed", want := .line "blocked 3",
               mutants := [(.noPid, .opened ["/usr/bin/timeout"]), (.hostPid, opens)] }
  let shm ← try Workspace.runProc "/usr/bin/ipcmk" #["-M", "4096"]
    catch e => pure { exitCode := 127, stdout := "", stderr := toString e }
  let id := (words shm.stdout).getLast?.filter fun w => !w.isEmpty && w.all Char.isDigit
  match id with
  | some id =>
    if shm.exitCode != 0 then
      skip "SysV IPC" s!"ipcmk failed: {cut (trim shm.stderr) 100}"
    else
      try
        for who in [Who.author, .worker] do
          fx.probe { name := "SysV IPC", who := who, kind := "ipc", args := [id], want := .line "blocked",
                     mutants := [(.noIpc, opens)] }
      finally
        discard <| (Workspace.runProc "/usr/bin/ipcrm" #["-m", id]).toBaseIO
  | none => skip "SysV IPC" s!"ipcmk failed: {cut (trim shm.stderr) 100}"

def Fx.terminal (fx : Fx) : CheckM Unit := do
  for who in [Who.author, .worker] do
    fx.probe { name := "controlling terminal", who := who, kind := "tty", want := .line "blocked 6",
               caller := .host "ctty", mutants := [(.noSession, .line "open winsize")] }

def Fx.capabilities (fx : Fx) : CheckM Unit := do
  let capExcuse : Mutant → UInt32 → String → String → IO (Option String) := fun m _ _ err =>
    pure (capExcuseFor m err)
  for who in [Who.author, .worker] do
    fx.probe { name := "capabilities", who := who, kind := "caps", want := .line "blocked",
               mutants := [(.caps, .line "open caps")], excuse := some capExcuse }
  fx.probe { name := "user namespace", who := .worker, kind := "userns", want := .line "blocked 28",
             mutants := [(.noDisableUserns, opens)] }
  fx.probe { name := "user namespace", who := .author, kind := "userns", want := .line "open" }

def Fx.nesting (fx : Fx) : CheckM Unit := do
  let lake := ["/usr/bin/bwrap", "--ro-bind", "/", "/", "--tmpfs", "/home", "--tmpfs", "/root",
    "--tmpfs", "/run/user", "--tmpfs", "/tmp", "--dir", "/tmp/home", "--dev", "/dev",
    "--proc", "/proc", "--clearenv", "--unshare-all", "--die-with-parent", "--new-session",
    "--", "/bin/true"]
  fx.expectRan "Lake's nested call author" (← fx.vec .author lake) .plain (·.code == 0)
  let nest := ["/bin/bash", "-c",
    "mapfile -d \"\" -t c < <(\"$1\" sandbox argv worker -- \"$2\") && exec \"${c[@]}\"",
    "nested", fx.fixtureGate.toString, fx.trueBin]
  fx.expectRan "worker inside author" (← fx.vec .author nest) .plain (·.code == 0)

def Fx.limits (fx : Fx) : CheckM Unit := do
  for (who, limit) in [(Who.author, 16 * 1024 ^ 3), (Who.worker, 6 * 1024 ^ 3)] do
    fx.probe { name := "memory", who := who, kind := "memory", args := [toString (limit + 1)],
               want := .line "blocked 12", mutants := [(.noAs, opens)] }
    fx.probe { name := "memory, allowed", who := who, kind := "memory", args := [toString (64 * 1024 ^ 2)],
               want := .line "open" }
  for (who, limit) in [(Who.author, 512), (Who.worker, 64)] do
    fx.probe { name := "processes", who := who, kind := "procs", args := [toString limit],
               want := .blockedProcs limit, mutants := [(.noNproc, .line s!"open {limit + 16}")] }

structure Job where
  who : Who
  kind : String
  label : String
  mutant : Option Mutant
  deriving Inhabited

/-- Time, orphans and the trace: each run waits 8 s to look for survivors, so the runs go in
waves of 7, as #988's pool did. -/
def Fx.timeSection (fx : Fx) : CheckM Unit := do
  let machine := trim (← Workspace.runProc "uname" #["-m"]).stdout
  let mut jobs : Array Job := #[]
  for who in [Who.author, .worker] do
    for (kind, label) in [("loop", "time"), ("orphan", "orphan"), ("trace", "trace")] do
      if kind == "trace" && machine != "x86_64" then
        skip s!"trace {who.name}"
          s!"the payload patches x86_64 registers, this host is {machine}"
        continue
      let ms : List (Option Mutant) := none :: (match kind with
        | "loop" => [some .noTimeout, some .noDie]
        | "orphan" => [some .hostPid]
        | _ => [some .noOuter])
      for m in ms do jobs := jobs.push { who, kind, label, mutant := m }
  let mut starts : Array (Except String (Array String)) := #[]
  let mut marks : Array String := #[]
  for j in jobs do
    let mark := s!"mark-{fx.unique}-{j.kind}-{j.who.name}-{(j.mutant.map (·.name)).getD "policy"}"
    marks := marks.push mark
    let v ← fx.vec j.who (fx.payloadCmd j.kind [mark]) (some 3)
    starts := starts.push (← match j.mutant with
      | none => pure (.ok v)
      | some m => fx.mutated v [m])
  let mut results : Array (Option Timed) := #[]
  let mut pos := 0
  while pos < jobs.size do
    let wave := (List.range 7).filterMap fun i => if pos + i < jobs.size then some (pos + i) else none
    let tasks ← wave.mapM fun i => do
      match starts[i]! with
      | .error _ => pure none
      | .ok v => some <$> IO.asTask (timed v marks[i]!) .dedicated
    for t in tasks do
      match t with
      | none => results := results.push none
      | some t => results := results.push (← IO.ofExcept (← IO.wait t))
    pos := pos + 7
  let mut first : List (String × String) := []
  for i in List.range jobs.size do
    let j := jobs[i]!
    let who := j.who.name
    let name := match j.mutant with
      | none => s!"{j.label} {who}"
      | some m => s!"{j.label} {who} {m.name}"
    let some t := results[i]! | expect name false s!"{(starts[i]!).toOption.isNone}: {repr (starts[i]!.toOption)}"; continue
    let d := s!"exit {repr t.code} in {showMs t.ms}s, {t.left.length} left, {t.line}"
    match j.mutant with
    | none =>
      first := (s!"{who} {j.kind}", t.line) :: first
      let good :=
        if j.kind == "orphan" then t.code == some 0 && t.left.isEmpty
        else
          t.code == some 124 && 3000 ≤ t.ms && t.ms ≤ 10000 && t.left.isEmpty &&
            (j.kind != "trace" || t.line == "traced" ||
              (match t.line.splitOn " " with
               | ["blocked", n] => !n.isEmpty && n.all Char.isDigit
               | _ => false))
      expect name good d
    | some m =>
      if m == .noTimeout then expect name t.code.isNone d
      else if m == .noOuter && t.left.isEmpty then
        if yamaExcuses ((first.lookup s!"{who} {j.kind}").getD "") fx.yama then
          skip name s!"the attach was blocked ({t.line}) and Yama is {fx.yama}"
        else expect name false d
      else expect name (!t.left.isEmpty) d

def Fx.leanBuilds (fx : Fx) (port : Nat) : CheckM Unit := do
  let canary := s!"lean-canary-{fx.unique}"
  let guard := fun body => "#eval show IO Unit from do\n" ++ body
  let attempt := fun (action : String) =>
    s!"  try\n    {action}\n    IO.println \"open\"\n  catch _ => IO.println \"blocked\"\n"
  let socket := guard (("  let out ← IO.Process.output { cmd := \"@PYTHON@\", args := #[\"-I\", \"-c\", " ++
      "\"import socket; socket.create_connection(('127.0.0.1', @PORT@), 3)\"] }\n" ++
      "  IO.println (if out.exitCode == 0 then \"open\" else \"blocked\")\n").replace "@PYTHON@"
        fx.python |>.replace "@PORT@" (toString port))
  let sources : List (String × String) :=
    [ ("Ok", "def answer : Nat := 42\n#eval answer\n"),
      ("Read", guard (attempt s!"let _ ← IO.FS.readFile \"{fx.secret}\"")),
      ("WriteRepo", guard (attempt s!"IO.FS.writeFile \"{fx.plugins}/lean-{fx.unique}\" \"\"")),
      ("WriteOutside", guard (attempt s!"IO.FS.writeFile \"{fx.outside}/lean-{fx.unique}\" \"\"")),
      ("Env", guard ("  match (← IO.getEnv \"MITOS_PROBE_CANARY\") with\n" ++
        "  | some _ => IO.println \"open\"\n  | none => IO.println \"blocked\"\n")),
      ("Socket", socket),
      ("Memory", guard ("  let mut kept : Array ByteArray := #[]\n  for i in [0:20] do\n" ++
        "    kept := kept.push ((ByteArray.emptyWithCapacity (1024 * 1024 * 1024 + i)).push 1)\n" ++
        "  IO.println s!\"open {kept.size}\"\n")),
      ("Loop", "partial def spin (n : Nat) : Nat := spin (n + 1)\n#eval spin 0\n") ]
  for (n, text) in sources do IO.FS.writeFile (fx.scratch / "lean" / s!"{n}.lean") text
  let leanVec := fun (name : String) =>
    fx.vec .author [fx.lean, (fx.scratch / "lean" / s!"{name}.lean").toString]
      (if name == "Loop" then some 3 else none)
  let lastLine := fun (r : Ran) => (splitLines r.out).getLast?.getD ""
  let r ← fx.execute (← leanVec "Ok")
  expect "lean build: Ok elaborates" (r.holds (r.code == 0 && lastLine r == "42")) (detail r)
  for (name, mutant, env) in [("Read", Mutant.seeOutside, #[]), ("WriteRepo", .repoWritable, #[]),
      ("WriteOutside", .writeOutside, #[]),
      ("Env", .noClearenv, #[("MITOS_PROBE_CANARY", some canary)]), ("Socket", .noNet, #[])] do
    for m in [none, some mutant] do
      let label := s!"lean build: {name} {(m.map (·.name)).getD "policy"}"
      let v ← leanVec name
      match ← (match m with | none => pure (.ok v) | some m => fx.mutated v [m]) with
      | .error e => expect label false e
      | .ok v =>
        let r ← fx.execute v .plain env
        expect label (r.holds (r.code == 0 && lastLine r == (if m.isNone then "blocked" else "open")))
          s!"{r.code}, {repr (lastLine r)}, {repr (cut r.err 200)}"
      for p in [fx.plugins / s!"lean-{fx.unique}", fx.outside / s!"lean-{fx.unique}"] do
        try IO.FS.removeFile p catch _ => pure ()
  fx.expectRan "lean build: Memory stopped" (← leanVec "Memory") .plain
    fun r => r.code != 0 && !Workspace.has r.out "open"
  match ← fx.mutated (← leanVec "Memory") [.noAs] with
  | .error e => expect "lean build: Memory no_as" false e
  | .ok v =>
    let r ← fx.execute v
    expect "lean build: Memory no_as" (r.holds (r.code == 0 && lastLine r == "open 20")) (detail r)
  let loop := (fx.scratch / "lean" / "Loop.lean").toString
  let t ← timed (← leanVec "Loop") loop
  expect "lean build: Loop stopped" (t.code == some 124 && 3000 ≤ t.ms && t.ms ≤ 10000 && t.left.isEmpty)
    s!"{repr t.code}, {showMs t.ms}s, {t.left}"
  match ← fx.mutated (← leanVec "Loop") [.noTimeout] with
  | .error e => expect "lean build: Loop no_timeout" false e
  | .ok v =>
    let t ← timed v loop
    expect "lean build: Loop no_timeout" (t.code.isNone && !t.left.isEmpty) s!"{repr t.code}, {showMs t.ms}s, {t.left}"
  let r ← fx.execute (← fx.vec .worker [fx.fixtureGate.toString])
  expect "worker runs the gate binary" (r.holds (r.code == 2 && Workspace.has r.err "usage:")) (detail r)

/-- The printer refuses each of its five tools when it is not a regular file. A bind of
`/dev/null` over the tool, in a mount namespace of its own, takes its regular file away. -/
def Fx.toolChecks (fx : Fx) : CheckM Unit := do
  let program := fx.base / "program"
  IO.FS.writeFile program ""
  let script := "mount --bind /dev/null \"$1\" && exec \"$2\" sandbox argv worker -- \"$3\""
  let gate := (Workspace.gateBin fx.root).toString
  for tool in tools do
    let r ← spawnRun "/usr/bin/unshare"
      #["--user", "--map-root-user", "--mount", "--", "/bin/bash", "-c", script, "sh", tool, gate,
        program.toString] #[] 30000
    let lines := splitLines r.err
    expect s!"printer refuses a missing {tool}"
      (r.holds (r.code == 2) && r.out == "" && lines.length ≥ 2 && (lines[0]?.getD "").startsWith "sandbox: " &&
        Workspace.has (lines[0]?.getD "") s!"missing regular tool {tool}")
      s!"{r.code}, {lines.take 1}"

/-! ### The host -/

structure Host where
  python : String
  trueBin : String
  toolchain : String
  lean : String
  yama : String

private def regular (p : String) : IO Bool := do
  try return (← (FilePath.mk p).metadata).type == .file catch _ => return false

/-- The effective user id, from the `Uid:` line of `/proc/self/status`. -/
def effectiveUid : IO (Option Nat) := do
  for l in (← IO.FS.readFile "/proc/self/status").splitOn "\n" do
    if l.startsWith "Uid:" then return ((words l).getD 2 "").toNat?
  return none

/-- What the probes need of the host, or why they cannot run: the refusals of #988's `host`
section. A root caller is refused by the front step, so it fails here. -/
def Host.check (needed : List String := tools) : IO (Except String Host) := do
  if (← effectiveUid) == some 0 then
    return .error "a root caller is refused by the printed command's front step; run the probes as a normal user"
  for t in needed do
    unless ← regular t do return .error s!"missing regular tool {t}"
  let python ← try pure (← IO.FS.realPath "/usr/bin/python3").toString catch _ => pure "/usr/bin/python3"
  let trueBin ← try pure (← IO.FS.realPath "/usr/bin/true").toString catch _ => pure "/usr/bin/true"
  for need in [python, trueBin] do
    unless ← regular need do return .error s!"missing regular file {need}"
  let some lean ← Workspace.findOnPath "lean" | return .error "lean is not on PATH"
  let out ← Workspace.runProc lean.toString #["--print-prefix"] (timeoutMs := some 30000)
  unless out.exitCode == 0 do
    return .error "lean --print-prefix failed: the probes need the toolchain's prefix"
  let toolchain ← IO.FS.realPath (trim out.stdout)
  let yamaFile := FilePath.mk "/proc/sys/kernel/yama/ptrace_scope"
  let yama ← if ← yamaFile.pathExists then pure (trim (← IO.FS.readFile yamaFile)) else pure "none"
  return .ok { python, trueBin, toolchain := toolchain.toString,
               lean := (toolchain / "bin" / "lean").toString, yama }

/-! ### The launch checks of part 1

Part 1 of `gate/sandbox-test.sh` ran the command of each policy with a regular file on descriptor
0, 1 or 2, with descriptor 0 or 2 closed and with a terminal on descriptor 0, and once as root. The
front step refuses each with exit 125. The judges below are the script's, one for one. -/

/-- The arguments after the program in part 1's commands. -/
def launchTail : List String := ["", "with space", "two\nlines", "--seconds", "5", "*"]

/-- `<policy> regular fd <fd>`: exit 125, and `diagnostic` (standard error, or the file on
descriptor 2) starts with the line about descriptor `fd`. -/
def Launch.regular (fd : Nat) (code : UInt32) (diagnostic : String) : Bool :=
  code == 125 && diagnostic.startsWith s!"sandbox: descriptor {fd} "

/-- `<policy> closed fd <fd>`: exit 125, no output, and the line about descriptor 0 for 0; for 2,
no line, because it would go to descriptor 2. -/
def Launch.closed (fd : Nat) (r : Ran) : Bool :=
  r.code == 125 && r.rawOut.isEmpty &&
    (if fd == 0 then r.err.startsWith "sandbox: descriptor 0 " else r.err.isEmpty)

/-- `<policy> terminal stdin`: exit 125, no output, and the line about descriptor 0. -/
def Launch.terminal (r : Ran) : Bool :=
  r.code == 125 && r.rawOut.isEmpty && r.err.startsWith "sandbox: descriptor 0 "

/-- `root launch refused`: exit 125, and the line says to run it as a normal user. -/
def Launch.root (r : Ran) : Bool :=
  r.code == 125 && Workspace.has r.err "normal user"

/-- Part 1's command under each policy: the gate's `accept` for the author, an empty program for
the worker, each followed by `launchTail`. -/
def Fx.launchVec (fx : Fx) : Who → IO (Array String)
  | .author => fx.vec .author (fx.fixtureGate.toString :: "accept" :: launchTail)
  | .worker => do
    let program := fx.base / "program"
    IO.FS.writeFile program ""
    fx.vec .worker (program.toString :: launchTail)

/-- The twelve launch checks, on the commands with the mutants `pre` applied. -/
def Fx.launch (fx : Fx) (pre : List Mutant := []) : CheckM Unit := do
  for who in [Who.author, .worker] do
    let name := who.name
    let v ← match ← fx.mutated (← fx.launchVec who) pre with
      | .ok v => pure v
      | .error e =>
        expect s!"{name} launch checks" false e
        continue
    for fd in [0, 1, 2] do
      let file := fx.base / s!"launch-{name}-fd{fd}"
      IO.FS.writeFile file ""
      let r ← fx.execute v (.bash s!"exec {fd}<>'{file}'") (limitMs := 15000)
      let diagnostic ← if fd == 2 then IO.FS.readFile file else pure r.err
      IO.FS.removeFile file
      expect s!"{name} regular fd {fd}" (r.holds (Launch.regular fd r.code diagnostic))
        s!"{r.code}, {repr (cut diagnostic 200)}"
    for fd in [0, 2] do
      fx.expectRan s!"{name} closed fd {fd}" v (.bash s!"exec {fd}<&-") (Launch.closed fd)
        (limitMs := 15000)
    fx.expectRan s!"{name} terminal stdin" v (.host "terminal0") Launch.terminal (limitMs := 15000)

/-- `root launch refused`: part 1's worker command, run by this process. -/
def rootLaunchCase : CheckM Unit :=
  IO.FS.withTempDir fun tmp => do
    let program := (← IO.FS.realPath tmp) / "program"
    IO.FS.writeFile program ""
    let v := Sandbox.argv (Sandbox.worker (← parsePath program.toString)) program.toString
      launchTail.toArray
    let r ← spawnRun v[0]! (v.extract 1 v.size) #[] 15000
    expect "root launch refused" (r.holds (Launch.root r)) (detail r)

/-- The front step refuses a root caller. Part 1 ran this only as root, so a normal user records
it as skipped. It runs before the host check, which fails a root caller. -/
def rootLaunch : CheckM Unit := do
  unless (← effectiveUid) == some 0 do
    skip "root launch refused" "runs only as root"
    return
  rootLaunchCase

/-- The results `act` records, on their own. -/
private def resultsOf (act : CheckM Unit) : IO (Array CheckResult) := do
  let ((), rs) ← act.run #[]
  return rs

/-- What the harness itself must fail. Each case runs the harness on a condition that has to be
a failed case, and requires that it is one, so a harness change that lets it through is red. -/
def Fx.pins (fx : Fx) : CheckM Unit := do
  -- A run past its limit fails its case, though the kill shows as exit 137, which `!= 0` takes
  -- for a refusal.
  let slow ← resultsOf <| fx.expectRan "slow" #["/bin/bash", "-c", "sleep 30"] .plain
    (·.code != 0) (limitMs := 1000)
  expect "pin: a run past its limit fails its case"
    (slow.size == 1 && slow.all (·.status == .fail) && slow.all (Workspace.has ·.detail "timed out"))
    s!"{repr slow}"
  -- A probe whose line is not the wanted one fails, with its mutant as well as without.
  let wrong ← resultsOf <| fx.probe
    { name := "pin", who := .author, kind := "read", args := [fx.secret],
      want := .line "blocked 99", mutants := [(.seeOutside, .line "blocked 99")] }
  expect "pin: a probe and a mutant that print another line fail"
    (wrong.size == 2 && wrong.all (·.status == .fail)) s!"{repr wrong}"
  -- A mutant that does not apply, and one that changes nothing, are failed cases, not passes.
  for (label, pre, m) in [("changes nothing", Mutant.stdFds, Mutant.stdFds),
      ("does not apply", .noNproc, .noNproc)] do
    let rs ← resultsOf <| fx.probe
      { name := "pin", who := .author, kind := "read", args := [fx.secret],
        want := .line "blocked 2", pre := [pre], mutants := [(m, opens)] }
    expect s!"pin: a mutant that {label} fails its case"
      (rs.size == 2 && (rs[0]?.map (·.status)) == some .pass && (rs[1]?.map (·.status)) == some .fail &&
        Workspace.has ((rs[1]?.map (·.detail)).getD "") "bad mutant")
      s!"{repr rs}"
  -- Each launch check fails when the front step does not check descriptors 0 to 2, and the root
  -- case fails for a caller the front step does not refuse.
  let unchecked ← resultsOf (fx.launch [.stdFds])
  expect "pin: every launch check fails without the descriptor check"
    (unchecked.size == 12 && unchecked.all (·.status == .fail))
    s!"{(unchecked.filter (·.passed)).map (·.name)} passed of {unchecked.size}"
  let asUser ← resultsOf rootLaunchCase
  expect "pin: the root launch case fails for a normal user"
    (asUser.size == 1 && asUser.all (·.status == .fail)) s!"{repr asUser}"
  -- The launch checks read standard output as it came: a blank line is output.
  let blank ← fx.execute (limitMs := 15000)
    #["/bin/bash", "-c", "echo; echo 'sandbox: descriptor 0 x' >&2; exit 125"]
  expect "pin: a launch refusal that prints a blank line fails its case"
    (blank.code == 125 && blank.err.startsWith "sandbox: descriptor 0 " && !Launch.closed 0 blank &&
      !Launch.terminal blank) s!"{blank.code}, {repr blank.rawOut}, {repr blank.err}"
  -- A tool the host lacks is refused.
  let missing ← Host.check ["/nonexistent/tool"]
  expect "pin: a missing tool is refused"
    (match missing with
     | .error e => Workspace.has e "missing regular tool /nonexistent/tool"
     | .ok _ => false) "the host check accepted a tool that does not exist"

def run (ctx : Context) : CheckM Unit := do
  rootLaunch
  let host ← match ← Host.check with
    | .ok h => pure h
    | .error e =>
      expect "the host can run the probes" false e
      return
  expect s!"note yama ptrace_scope: {host.yama}" true
  let root ← IO.FS.realPath ctx.root
  IO.FS.withTempDir fun tmp => do
    let base ← IO.FS.realPath tmp
    let repo := base / "repo"
    let ws := repo / "examples" / "ws"
    let fixtureGate := repo / ".lake" / "build" / "bin" / "mitos-gate"
    for d in [repo / "core" / "Mitos", repo / "core" / ".lake" / "packages", ws / "accepted",
        ws / "Plugins", base / "outside", base / "scratch", fixtureGate.parent.get!, repo / ".git",
        base / "scratch" / "lean"] do
      IO.FS.createDirAll d
    for f in [repo / "lean-toolchain", repo / "lake-manifest.json",
        repo / "core" / "lake-manifest.json", repo / ".git" / "HEAD", base / "outside" / "secret"] do
      IO.FS.writeFile f "secret\n"
    Workspace.runOk "cp" #["-p", (Workspace.gateBin root).toString, fixtureGate.toString]
    let fixtures := root / "gate-test" / "fixtures" / "sandbox"
    let fx : Fx := {
      root, base, repo, outside := base / "outside", scratch := base / "scratch", ws,
      accepted := ws / "accepted", plugins := ws / "Plugins", fixtureGate,
      toolchain := host.toolchain, python := host.python, trueBin := host.trueBin,
      lean := host.lean, yama := host.yama, unique := String.ofList (Nat.toDigits 16 (← IO.rand 0 (2 ^ 40))),
      payload := ← IO.FS.readFile (fixtures / "payload.py"),
      hostPy := (fixtures / "host.py").toString,
      applied := ← IO.mkRef [] }
    try
      fx.launch
      for who in [Who.author, .worker] do
        let r ← fx.execute (← fx.vec who [fx.trueBin])
        if r.timedOut || r.code != 0 then
          expect s!"the printed command of {fx.trueBin} runs under the {who.name} policy" false
            s!"exit {r.code}: {(splitLines (trim r.err)).getLast?.getD "(no line)"}"
          return
      fx.reads
      fx.descriptors
      fx.writes
      fx.environment
      fx.network
      fx.processes
      fx.terminal
      fx.capabilities
      fx.nesting
      fx.limits
      fx.pins
      fx.timeSection
      fx.withListener fun port _ => fx.leanBuilds port
      fx.toolChecks
      let names := (← get).map (·.name)
      let missing := ([Who.author, .worker].flatMap fun who =>
        ["regular fd 0", "regular fd 1", "regular fd 2", "closed fd 0", "closed fd 2",
          "terminal stdin"].map (s!"{who.name} " ++ ·)).filter (!names.contains ·)
      expect "every launch check ran"
        (missing.isEmpty && names.any (·.startsWith "root launch refused")) (toString missing)
      let applied ← fx.applied.get
      let unused := Mutant.all.filter (!applied.contains ·)
      expect "all 24 mutants applied" unused.isEmpty (toString (unused.map (·.name)))
    finally
      reap fx.unique

@[expose] def suite : Suite := { module := this_module%, run }

-- Every mutant applies to the author's or the worker's command and changes it: #988's "all 24
-- mutants applied", checked when the suite builds.
#eval show IO Unit from do
  let parse := fun s => IO.ofExcept (Sandbox.AbsPath.parse s)
  let a ← IO.ofExcept (Sandbox.AuthorPaths.make (← parse "/r") (← parse "/t") (← parse "/r/w")
    (← parse "/s"))
  let cmd := "/usr/bin/python3"
  let vs := [Sandbox.argv (Sandbox.author a) cmd #["-I"],
             Sandbox.argv (Sandbox.worker (← parse cmd)) cmd #["-I"]]
  let paths : Paths := { outside := "/o", repo := "/r", ws := "/r/w" }
  for m in Mutant.all ++ [.fdsLoop] do
    let changed := vs.any fun v => match m.apply paths v with
      | .ok w => w != v
      | .error _ => false
    unless changed do throw <| IO.userError s!"{repr m} changes no policy's printed command"

-- The judge of a case and the host's excuses, which the host may never reach.
#guard Mutant.all.length == 24
#guard (Want.line "x").matches "x" && !(Want.line "x").matches "x "
#guard opens.matches "open" && opens.matches "open 3" && !opens.matches "blocked 2"
#guard (Want.opened ["a"]).matches "open b a" && !(Want.opened ["a"]).matches "open b"
#guard !(Want.opened ["a"]).matches "blocked a"
#guard Want.blockedAny.matches "blocked 3" && !Want.blockedAny.matches "open"
#guard (Want.blockedProcs 5).matches "blocked 11 5" && !(Want.blockedProcs 5).matches "blocked 11 6"
#guard !(Want.blockedProcs 5).matches "blocked 11 x" && !(Want.blockedProcs 5).matches "blocked 11 "
#guard hardCoreOf "Max file size   unlimited   unlimited   bytes\nMax core file size   0   unlimited   bytes\n" == "unlimited"
#guard hardCoreOf "Max core file size        0                    0                    bytes\n" == "0"
#guard hardCoreOf "Max cpu time\n" == ""
#guard (coreExcuseFor "0" .noCore "blocked ValueError").isSome
#guard (coreExcuseFor "unlimited" .noCore "blocked ValueError").isNone
#guard (coreExcuseFor "0" .noCore "open").isNone && (coreExcuseFor "0" .noFsize "blocked ValueError").isNone
#guard (capExcuseFor .caps "bwrap: Unknown option --cap-add\n").isSome
#guard (capExcuseFor .noOuter "bwrap: x").isSome && (capExcuseFor .noNet "bwrap: x").isNone
#guard (capExcuseFor .caps "something else").isNone
#guard yamaExcuses "blocked 1" "1" && yamaExcuses "blocked 1" "3"
#guard !yamaExcuses "blocked 1" "0" && !yamaExcuses "blocked 1" "none" && !yamaExcuses "traced" "1"

-- The judges of the launch checks: without any one of their parts, a wrong run passes.
private def ran (code : UInt32) (out err : String) : Ran :=
  { code, out := trim out, err, rawOut := out }
private def line0 := "sandbox: descriptor 0 is not"
#guard Launch.regular 1 125 "sandbox: descriptor 1 is not a pipe\n"
#guard !Launch.regular 1 1 "sandbox: descriptor 1 is not a pipe\n"
#guard !Launch.regular 1 125 "sandbox: descriptor 0 is not a pipe\n"
#guard !Launch.regular 1 125 "sandbox: descriptor 12 is not a pipe\n"
#guard !Launch.regular 1 125 "x sandbox: descriptor 1 is not a pipe\n"
#guard Launch.closed 0 (ran 125 "" line0) && Launch.closed 2 (ran 125 "" "")
#guard !Launch.closed 0 (ran 1 "" line0) && !Launch.closed 2 (ran 1 "" "")
#guard !Launch.closed 0 (ran 125 "\n" line0) && !Launch.closed 2 (ran 125 "\n" "")
#guard !Launch.closed 0 (ran 125 "" "")
#guard !Launch.closed 0 (ran 125 "" "sandbox: descriptor 2 is not")
#guard !Launch.closed 0 (ran 125 "" ("x " ++ line0))
#guard !Launch.closed 0 (ran 125 "" "sandbox: descriptor 01")
#guard !Launch.closed 2 (ran 125 "" "sandbox: descriptor 2 is not")
#guard Launch.terminal (ran 125 "" line0)
#guard !Launch.terminal (ran 1 "" line0) && !Launch.terminal (ran 125 "\n" line0)
#guard !Launch.terminal (ran 125 "" "sandbox: descriptor 2 is not")
#guard !Launch.terminal (ran 125 "" "")
#guard !Launch.terminal (ran 125 "" ("x " ++ line0))
#guard !Launch.terminal (ran 125 "" "sandbox: descriptor 01")
#guard Launch.root (ran 125 "" "sandbox: run it as a normal user, not root\n")
#guard !Launch.root (ran 1 "" "sandbox: run it as a normal user, not root\n")
#guard !Launch.root (ran 125 "" "sandbox: x\n")

end MitosGateTest.Suite.SandboxProbes
