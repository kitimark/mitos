module

public import Lean.CoreM
public import Lean.Util.CollectAxioms
public import MitosGate.AuditView
public import MitosGate.Util
import Std.Data.String.ToNat
meta import Lean.CoreM

public section

namespace MitosGate.Sandbox

structure AbsPath where
  private mk ::
  parts : List String
  deriving BEq, Repr

def AbsPath.path (p : AbsPath) : String := "/" ++ "/".intercalate p.parts

def AbsPath.within (p parent : AbsPath) : Bool := parent.parts.isPrefixOf p.parts

def AbsPath.overlaps (p q : AbsPath) : Bool := p.within q || q.within p

private def control (c : Char) : Bool :=
  c.toNat < 32 || (127 ≤ c.toNat && c.toNat ≤ 159)

def AbsPath.parse (s : String) : Except String AbsPath := do
  let "" :: parts := s.splitOn "/" | throw s!"expected an absolute path: {s}"
  if parts.isEmpty || parts.any (fun x => x == "" || x == "." || x == "..") || s.any control then
    throw s!"invalid path: {s}"
  if parts.head? == some "proc" || parts.head? == some "dev" then
    throw s!"reserved path: {s}"
  return ⟨parts⟩

private def AbsPath.child (p : AbsPath) (part : String) : AbsPath := ⟨p.parts ++ [part]⟩

inductive Access where
  | read | readIfThere | write | usrLink
  deriving BEq, Repr

structure Bind where
  path : AbsPath
  access : Access
  deriving BEq, Repr

inductive Nesting where
  | sandboxes | refused
  deriving BEq, Repr

structure Limits where
  seconds : Nat
  processes : Nat
  memory : Nat
  fileBytes : Nat
  deriving BEq, Repr

structure Policy where
  private mk ::
  binds : List Bind
  dirs : List AbsPath
  env : List (String × String)
  cwd : Option AbsPath
  limits : Limits
  nesting : Nesting

structure AuthorPaths where
  private mk ::
  repo : AbsPath
  toolchain : AbsPath
  workspace : AbsPath
  scratch : AbsPath

private def systemNames := ["bin", "lib", "lib64", "sbin"]

private def systemBindsFor (links : List String) : List Bind :=
  ⟨⟨["usr"]⟩, .read⟩ :: systemNames.map fun name =>
    ⟨⟨[name]⟩, if links.contains ("/" ++ name) then .usrLink else .readIfThere⟩

private def systemBinds := systemBindsFor []

private def AuthorPaths.core (p : AuthorPaths) := (p.repo.child "core").child "Mitos"
private def AuthorPaths.pin (p : AuthorPaths) := p.repo.child "lean-toolchain"
/-- The root manifest, whose packages gate 1 loads, and core's, which a judgment builds with. -/
private def AuthorPaths.manifests (p : AuthorPaths) :=
  [p.repo.child "lake-manifest.json", (p.repo.child "core").child "lake-manifest.json"]
/-- Core's built packages, which gate 1 loads and the judging directory mounts. -/
private def AuthorPaths.packages (p : AuthorPaths) :=
  ((p.repo.child "core").child ".lake").child "packages"
private def AuthorPaths.gate (p : AuthorPaths) :=
  (((p.repo.child ".lake").child "build").child "bin").child "mitos-gate"

def AuthorPaths.fixedBinds (p : AuthorPaths) : List Bind :=
  systemBinds ++ [⟨⟨["etc"]⟩, .read⟩, ⟨p.toolchain, .read⟩, ⟨p.core, .read⟩, ⟨p.pin, .read⟩] ++
    p.manifests.map (⟨·, .read⟩) ++
    [⟨p.packages, .read⟩, ⟨p.gate, .read⟩, ⟨p.workspace, .read⟩]

def AuthorPaths.make (repo toolchain workspace scratch : AbsPath) : Except String AuthorPaths :=
  let p : AuthorPaths := ⟨repo, toolchain, workspace, scratch⟩
  if [repo, toolchain, workspace, scratch].any (fun x => x.path.contains ':') then
    .error "an author path contains a colon"
  else if !workspace.within repo || workspace == repo then
    .error "the workspace must be a directory strictly inside the repository"
  else if scratch.overlaps repo then
    .error "the scratch directory overlaps the repository"
  else match p.fixedBinds.find? (fun b => b.path.overlaps scratch) with
    | some b => .error s!"the scratch directory overlaps {b.path.path}"
    | none => .ok p

theorem AuthorPaths.make_scratch_apart {repo toolchain workspace scratch : AbsPath} {p : AuthorPaths}
    (h : make repo toolchain workspace scratch = .ok p) :
    p.scratch = scratch ∧ ∀ b ∈ p.fixedBinds, b.path.overlaps p.scratch = false := by
  simp only [make] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i apart
  cases h
  exact ⟨rfl, fun b hb => Bool.eq_false_iff.mpr (List.find?_eq_none.mp apart b hb)⟩

def author (p : AuthorPaths) : Policy :=
  let home := p.scratch.child "home"
  let tmp := p.scratch.child "tmp"
  ⟨p.fixedBinds ++ [⟨p.scratch, .write⟩],
   [⟨["home"]⟩, ⟨["root"]⟩, ⟨["run", "user"]⟩, ⟨["tmp"]⟩, ⟨["var"]⟩, home, tmp],
   [("PATH", p.toolchain.path ++ "/bin:/usr/bin:/bin"), ("HOME", home.path),
    ("TMPDIR", tmp.path), ("LAKE_NO_CACHE", "1")], some p.repo,
   ⟨540, 512, 16 * 1024^3, 4 * 1024^3⟩, .sandboxes⟩

/-- The scratch directory is the only path of the host that the author can write. -/
theorem author_writes (p : AuthorPaths) :
    (author p).binds.filter (·.access == .write) = [⟨p.scratch, .write⟩] := by rfl

def worker (program : AbsPath) : Policy :=
  ⟨systemBinds ++ [⟨program, .read⟩], [], [], none, ⟨300, 64, 6 * 1024^3, 0⟩, .refused⟩

/-- Only the optional system binds can become links into the read-only /usr mount.
The worker program is bound separately even if it lives under /usr. -/
def workerWithLinks (program : AbsPath) (links : List String) : Policy :=
  { worker program with binds := systemBindsFor links ++ [⟨program, .read⟩] }

theorem workerWithLinks_spec (program : AbsPath) (links : List String) :
    let p := workerWithLinks program links
    p.limits = (worker program).limits ∧ p.nesting = .refused ∧
    p.env = [] ∧ p.dirs = [] ∧ p.cwd = none ∧
    p.binds.map (fun b => (b.path.parts, b.access)) = [(["usr"], .read)] ++
      (["bin", "lib", "lib64", "sbin"].map fun name =>
        ([name], if links.contains ("/" ++ name) then .usrLink else .readIfThere)) ++
      [(program.parts, .read)] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem workerWithLinks_none (program : AbsPath) :
    workerWithLinks program [] = worker program := by rfl

/-- The built check's reader (`MitosGate.BuiltScan`): it reads the toolchain, the judging
directory and core's packages, writes nothing, has no network and starts no nested sandbox. The
address-space limit covers one import of a plugin's closure. -/
def reader (program : AbsPath) (reads : List AbsPath) (env : List (String × String)) : Policy :=
  ⟨systemBinds ++ (program :: reads).map (⟨·, .read⟩), [], env, none,
   ⟨120, 64, 16 * 1024^3, 0⟩, .refused⟩

/-- The paths of a workspace build: core with its built packages, the toolchain and the workspace. -/
structure BuilderPaths where
  private mk ::
  core : AbsPath
  toolchain : AbsPath
  workspace : AbsPath

/-- What a workspace build reads besides the workspace. -/
def BuilderPaths.reads (p : BuilderPaths) : List Bind :=
  systemBinds ++ [⟨p.toolchain, .read⟩, ⟨p.core, .read⟩]

/-- Lake's own folder in the workspace, the one place a workspace build writes. -/
def BuilderPaths.output (p : BuilderPaths) : AbsPath := p.workspace.child ".lake"

def BuilderPaths.make (repo toolchain workspace : AbsPath) : Except String BuilderPaths :=
  let p : BuilderPaths := ⟨repo.child "core", toolchain, workspace⟩
  if toolchain.path.contains ':' then
    .error "the toolchain path contains a colon"
  else if !workspace.within repo || workspace == repo then
    .error "the workspace must be a directory strictly inside the repository"
  else match p.reads.find? (fun b => b.path.overlaps workspace) with
    | some b => .error s!"the workspace overlaps {b.path.path}"
    | none => .ok p

theorem BuilderPaths.make_workspace_apart {repo toolchain workspace : AbsPath} {p : BuilderPaths}
    (h : make repo toolchain workspace = .ok p) :
    p.workspace = workspace ∧ ∀ b ∈ p.reads, b.path.overlaps p.workspace = false := by
  simp only [make] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i apart
  cases h
  exact ⟨rfl, fun b hb => Bool.eq_false_iff.mpr (List.find?_eq_none.mp apart b hb)⟩

/-- The policy of `sandbox build`: `lake build` on a workspace whose files are not trusted (#720).
It has no network and no variable of the caller, and it does not see the rest of the repository, so
code that a file runs while it builds cannot reach the gate binary, the Git folder or the runner's
credentials. The address-space limit leaves room for Lean's 1 GiB thread stacks
(`Accept.leanArgs`). -/
def builder (p : BuilderPaths) : Policy :=
  ⟨p.reads ++ [⟨p.workspace, .read⟩, ⟨p.output, .write⟩], [⟨["home"]⟩, ⟨["tmp"]⟩],
   [("PATH", p.toolchain.path ++ "/bin:/usr/bin:/bin"), ("HOME", "/home"), ("TMPDIR", "/tmp"),
    ("LAKE_NO_CACHE", "1")], some p.workspace,
   ⟨600, 512, 64 * 1024^3, 1024^3⟩, .refused⟩

/-- The workspace's `.lake` is the only path of the host that a workspace build can write. -/
theorem builder_writes (p : BuilderPaths) :
    (builder p).binds.filter (·.access == .write) = [⟨p.output, .write⟩] := by rfl

def Policy.tighten (p : Policy) (seconds : Nat) : Except String Policy :=
  if seconds == 0 || p.limits.seconds < seconds then
    .error s!"--seconds {seconds} is not between 1 and the policy's {p.limits.seconds}"
  else .ok {p with limits.seconds := seconds}

private def shell := "/bin/bash"
private def unshare := "/usr/bin/unshare"
private def timer := "/usr/bin/timeout"
private def bwrap := "/usr/bin/bwrap"
private def prlimit := "/usr/bin/prlimit"

/-- The programs of the launch, in the order they run. `spawn` refuses to start unless each is a
regular file. -/
def tools : List String := [shell, unshare, timer, bwrap, prlimit]

/-- The one step of the launch that is not Lean: bash closes every descriptor above 2, then starts
`unshare` with an empty environment. Lean has no call that closes a descriptor the process did not
open, and `IO.Process.spawn` hands the child every descriptor without close-on-exec. Descriptors 0
to 2 need no check here: `spawnArgs` gives the launch `/dev/null` or a new pipe and two new pipes,
whatever the caller holds. -/
def closer := r#"[[ -d /proc/self/fd && -r /proc/self/fd && -x /proc/self/fd ]] || exit 125
for f in /proc/self/fd/*; do
  n=${f##*/}
  [[ $n =~ ^[0-9]+$ ]] || exit 125
  if (( n > 2 )); then exec {n}>&- || exit 125; fi
done
exec -c "$@""#

private def Bind.args (b : Bind) : List String :=
  let path := b.path.path
  match b.access with
  | .read => ["--ro-bind", path, path]
  | .readIfThere => ["--ro-bind-try", path, path]
  | .write => ["--bind", path, path]
  | .usrLink => ["--symlink", "usr" ++ path, path]

private def limitArg (name : String) (n : Nat) := s!"--{name}={n}:{n}"

/-- Everything before the command. The policy alone decides it, and it ends in `--`, so the command
and its arguments cannot add an option to any tool. -/
def launchPrefix (p : Policy) : List String :=
  toolArgs p ++ ["--"]
where
  toolArgs (p : Policy) : List String :=
    let l := p.limits
    [shell, "-p", "-c", closer, "sandbox", unshare, "--user", "--map-current-user", "--pid",
     "--fork", "--mount-proc", "--kill-child", "--", timer, "--signal=TERM", "--kill-after=5",
     toString l.seconds, bwrap, "--unshare-user", "--unshare-ipc", "--unshare-pid",
     "--unshare-net", "--unshare-uts", "--unshare-cgroup-try"] ++
    (if p.nesting == .refused then ["--disable-userns"] else []) ++
    ["--die-with-parent", "--new-session", "--cap-drop", "ALL", "--clearenv", "--proc", "/proc",
     "--dev", "/dev"] ++ p.binds.flatMap Bind.args ++ p.dirs.flatMap (fun d => ["--dir", d.path]) ++
    ["--remount-ro", "/", "--remount-ro", "/dev"] ++
    p.env.flatMap (fun (k, v) => ["--setenv", k, v]) ++
    ["--chdir", (p.cwd.map AbsPath.path).getD "/", "--", prlimit, limitArg "nproc" l.processes,
     limitArg "as" l.memory, limitArg "fsize" l.fileBytes, "--core=0:0"]

/-- The launch's argument vector: `launchPrefix p`, the command, its arguments. Public for the
goldens of `Suite.SandboxArgv` and the mutants of `Suite.SandboxProbes`. `spawn` starts it only
when `refusals` finds no reason not to. -/
def argv (p : Policy) (cmd : String) (args : Array String) : Array String :=
  (launchPrefix p ++ [cmd]).toArray ++ args

theorem argv_eq (p : Policy) (cmd : String) (args : Array String) :
    (argv p cmd args).toList = launchPrefix p ++ cmd :: args.toList := by
  simp [argv]

/-- The launch starts the closer in `bash -p`, which hands `unshare` and everything after it to
`exec -c`. -/
theorem launchPrefix_head (p : Policy) :
    (launchPrefix p).take 6 = ["/bin/bash", "-p", "-c", closer, "sandbox", "/usr/bin/unshare"] := by
  simp [launchPrefix, launchPrefix.toolArgs, shell, unshare]

theorem launchPrefix_last (p : Policy) : (launchPrefix p).getLast? = some "--" := by
  simp [launchPrefix]

/-- A policy that runs inside the author policy (the worker, the built check's reader) cannot raise
a limit that the author's `prlimit` set: `prlimit` refuses to go above the hard limit. -/
theorem nested_limits_le (paths : AuthorPaths) (program : AbsPath) (reads : List AbsPath)
    (env : List (String × String)) :
    ∀ l ∈ [(worker program).limits, (reader program reads env).limits],
      l.seconds ≤ (author paths).limits.seconds ∧ l.processes ≤ (author paths).limits.processes ∧
        l.memory ≤ (author paths).limits.memory ∧ l.fileBytes ≤ (author paths).limits.fileBytes := by
  simp [worker, reader, author]

/-- Why a launch did not start. -/
inductive Refusal where
  /-- One of `tools` is not a regular file. -/
  | tool (path : String)
  | emptyCommand
  /-- An argument holds a NUL byte, where `IO.Process.spawn` would cut it. -/
  | nul
  | root
  /-- `/proc/self/status` names no effective user id. -/
  | unknownUser
  deriving BEq, Repr

def Refusal.message : Refusal → String
  | .tool p => s!"missing regular tool {p}"
  | .emptyCommand => "the command is empty"
  | .nul => "an argument holds a NUL byte"
  | .root => "run it as a normal user, not root"
  | .unknownUser => "cannot read the effective user id from /proc/self/status"

/-- The messages of `rs`, in order, joined by `; `. -/
def Refusal.describe (rs : List Refusal) : String := "; ".intercalate (rs.map Refusal.message)

/-- The effective user id in the text of `/proc/self/status`: the second number of its first `Uid:`
line, which the kernel writes as `Uid:\t<real>\t<effective>\t<saved>\t<filesystem>`. Any other
shape gives `none`. -/
def euidOf (status : String) : Option Nat :=
  match (status.toList.splitOn '\n').find? ("Uid:".toList.isPrefixOf ·) with
  | some line =>
    match line.splitOn '\t' with
    | [k, _, e, _, _] =>
      if k == "Uid:".toList && e.all Char.isDigit then (String.ofList e).toNat? else none
    | _ => none
  | none => none

private theorem not_mem_toDigits (n : Nat) {c : Char} (hc : c.isDigit = false) :
    c ∉ Nat.toDigits 10 n :=
  fun hm => by simp [Nat.isDigit_of_mem_toDigits (by decide) (by decide) hm] at hc

/-- On a status text whose first `Uid:` line is the kernel's, `euidOf` gives that line's second
number. -/
theorem euidOf_kernel (before : String) (r e s f : Nat) (after : String)
    (h : ∀ l ∈ before.toList.splitOn '\n', "Uid:".toList.isPrefixOf l = false) :
    euidOf (before ++ "\nUid:\t" ++ toString r ++ "\t" ++ toString e ++ "\t" ++ toString s ++ "\t" ++
      toString f ++ "\n" ++ after) = some e := by
  have tab : ∀ n : Nat, '\t' ∉ (toString n).toList := fun n => by
    simpa using not_mem_toDigits n (c := '\t') (by decide)
  have line : (before ++ "\nUid:\t" ++ toString r ++ "\t" ++ toString e ++ "\t" ++ toString s ++
      "\t" ++ toString f ++ "\n" ++ after).toList =
      before.toList ++ '\n' :: (("Uid:".toList ++ '\t' :: ((toString r).toList ++ '\t' ::
        ((toString e).toList ++ '\t' :: ((toString s).toList ++ '\t' :: (toString f).toList)))) ++
        '\n' :: after.toList) := by
    simp [String.toList_append]
  have first : (before.toList.splitOn '\n').find? ("Uid:".toList.isPrefixOf ·) = none := by
    rw [List.find?_eq_none]
    intro l hl hp
    exact Bool.false_ne_true ((h l hl).symm.trans hp)
  have noNewline : '\n' ∉ "Uid:".toList ++ '\t' :: ((toString r).toList ++ '\t' ::
        ((toString e).toList ++ '\t' :: ((toString s).toList ++ '\t' :: (toString f).toList))) := by
    simp [List.mem_append, not_mem_toDigits _ (c := '\n') (by decide)]
  unfold euidOf
  rw [line, List.splitOn_append_cons_self, List.splitOn_append_cons_self_of_not_mem noNewline,
    List.find?_append, first, List.find?_cons_of_pos (by simp)]
  simp only [Option.none_or]
  rw [List.splitOn_append_cons_self_of_not_mem (by decide),
    List.splitOn_append_cons_self_of_not_mem (tab r),
    List.splitOn_append_cons_self_of_not_mem (tab e), List.splitOn_append_cons_self_of_not_mem (tab s),
    List.splitOn_eq_singleton (tab f)]
  simp only [toString, Nat.toList_repr, ← Nat.repr_eq_ofList_toDigits, Nat.toNat?_repr]
  simpa using fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc

def hasNul (x : String) : Bool := x.toList.contains '\x00'

/-- Every reason not to start `cmd` in the vector `v`, from the facts of the calling process: its
effective user id (`none` when `/proc/self/status` names none) and which paths are regular files. -/
def preflight (euid : Option Nat) (regular : String → Bool) (cmd : String) (v : Array String) :
    List Refusal :=
  (tools.filter (fun t => !regular t)).map .tool ++
  (if cmd.isEmpty then [.emptyCommand] else []) ++
  (if v.toList.any hasNul then [.nul] else []) ++
  (match euid with
   | some 0 => [.root]
   | some _ => []
   | none => [.unknownUser])

theorem preflight_eq_nil_iff (euid : Option Nat) (regular : String → Bool) (cmd : String)
    (v : Array String) :
    preflight euid regular cmd v = [] ↔
      (∀ t ∈ tools, regular t = true) ∧ cmd ≠ "" ∧ (∀ x ∈ v, hasNul x = false) ∧
        ∃ n, euid = some n ∧ n ≠ 0 := by
  unfold preflight
  rcases euid with _ | _ | n <;> simp_all [List.filter_eq_nil_iff, String.isEmpty_iff]
  exact fun _ _ => (Array.forall_mem_iff_forall_getElem (P := fun x => hasNul x = false)).symm

theorem root_mem_preflight (euid : Option Nat) (regular : String → Bool) (cmd : String)
    (v : Array String) :
    Refusal.root ∈ preflight euid regular cmd v ↔ euid = some 0 := by
  unfold preflight
  rcases euid with _ | _ | n <;> simp_all

/-- What a launch reads on standard input: `/dev/null`, or a new pipe that the caller writes and
closes (`Worker.launch` feeds a file to a worker this way). Neither is a descriptor of the caller. -/
inductive Input where
  | null | piped
  deriving BEq, Repr

abbrev Input.stdio : Input → IO.Process.Stdio
  | .null => .null
  | .piped => .piped

/-- How a launch starts: `input` on 0 and a new pipe on 1 and on 2. -/
abbrev StdioOf (input : Input) : IO.Process.StdioConfig :=
  { stdin := input.stdio, stdout := .piped, stderr := .piped }

/-- How a launch with no input starts: `/dev/null` on 0 and a new pipe on 1 and on 2. -/
abbrev Stdio : IO.Process.StdioConfig := StdioOf .null

/-- What `spawn` starts the vector `v` with: no variable of the caller, `StdioOf input`, and the
caller's process group. An interrupt at the caller's terminal does not stop the sandbox: `unshare
--fork` blocks SIGINT and SIGTERM while it waits, and `timeout` moves to a process group of its own,
so the sandbox runs on to its time limit. Only a SIGKILL of `unshare` makes `--kill-child` end it. -/
def spawnArgs (v : Array String) (input : Input := .null) : IO.Process.SpawnArgs :=
  { cmd := v[0]!, args := v.extract 1 v.size, inheritEnv := false, env := #[],
    stdin := input.stdio, stdout := .piped, stderr := .piped, setsid := false }

theorem spawnArgs_env (v : Array String) (input : Input) :
    (spawnArgs v input).inheritEnv = false ∧ (spawnArgs v input).env = #[] ∧
      (spawnArgs v input).toStdioConfig = StdioOf input ∧ (spawnArgs v input).setsid = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- No launch inherits a descriptor 0 to 2 of the caller: each is `/dev/null` or a new pipe. -/
theorem spawnArgs_stdio (v : Array String) (input : Input) :
    (spawnArgs v input).stdin ≠ .inherit ∧ (spawnArgs v input).stdout = .piped ∧
      (spawnArgs v input).stderr = .piped := by
  cases input <;> simp [spawnArgs, Input.stdio]

/-- `path` names a regular file, links followed. An error is a no. -/
private def regularFile (path : String) : IO Bool := do
  try return (← (System.FilePath.mk path).metadata).type == .file
  catch _ => return false

/-- The text of a status file such as `/proc/self/status`. A file it cannot read gives `""`, in
which `euidOf` finds no user, so `refusals` has `.unknownUser`. -/
private def readStatus (path : System.FilePath) : IO String :=
  try IO.FS.readFile path catch _ => pure ""

/-- Every reason `preflight` finds not to start `cmd` in the vector `v` from this process, in its
`/proc/self/status` and in `tools` on disk. `spawn` starts nothing unless it is empty. -/
def refusals (cmd : String) (v : Array String) : IO (List Refusal) := do
  let status ← readStatus "/proc/self/status"
  let regular ← tools.mapM fun t => return (t, ← regularFile t)
  return preflight (euidOf status) (fun t => (regular.lookup t).getD false) cmd v

/-- Start `cmd args` under `p`, the one start of a policy. It refuses, starting nothing, for every
reason of `refusals`. The caller reads the two pipes and waits for the child; with `.piped` input
it also writes standard input and closes it (`IO.Process.Child.takeStdin`). -/
def spawn (p : Policy) (cmd : String) (args : Array String) (input : Input := .null) :
    IO (Except (List Refusal) (IO.Process.Child (StdioOf input))) := do
  let v := argv p cmd args
  match ← refusals cmd v with
  | [] => return .ok (← IO.Process.spawn (spawnArgs v input))
  | rs => return .error rs

private def requirePath (p : AbsPath) (kind : IO.FS.FileType) : IO Unit := do
  let f : System.FilePath := p.path
  unless (← IO.FS.realPath f) == f do throw <| IO.userError s!"{p.path} is not its own real path"
  unless (← f.metadata).type == kind do throw <| IO.userError s!"wrong file kind at {p.path}"

private def checkScratchChild (p : AbsPath) : IO Unit := do
  let f : System.FilePath := p.path
  let metadata ← try f.symlinkMetadata catch
    | .noFileOrDirectory .. => return
    | e => throw e
  unless metadata.type == .dir do throw <| IO.userError s!"{p.path} must be a directory"
  requirePath p .dir

/-- Probe once per worker policy. On a merged /usr host, Bubblewrap can recreate the
standard links without another recursive bind and read-only remount per alias per file.
A missing path, a real directory or any other target keeps the original optional bind.
Only fixed names reach the launch vector. The root parameter is for filesystem fixtures. -/
def systemLinks (root : System.FilePath) : IO (List String) := do
  -- FilePath.join "/" "usr" yields "//usr", which cannot match realPath's "/usr".
  let under := fun (name : String) =>
    if root == "/" then System.FilePath.mk ("/" ++ name) else root / name
  let mut links := []
  for name in systemNames do
    let path := under name
    try
      if (← path.symlinkMetadata).type == .symlink &&
          (← IO.FS.realPath path) == under "usr" / name && (← path.metadata).type == .dir then
        links := ("/" ++ name) :: links
    catch _ => pure ()
  return links.reverse

/-- The worker policy over its program, which must be a regular file at its own real path. Public so
that `Suite.SandboxArgv` checks the path refusals on fixture directories. -/
def workerPolicy (program : String) (links : List String := []) : IO Policy := do
  let p ← IO.ofExcept (AbsPath.parse program)
  requirePath p .file
  return workerWithLinks p links

/-- The author policy over its four paths, each parsed and then checked on disk: the paths of
`AuthorPaths.make`, the directories and files that the policy mounts, and the scratch children
`home` and `tmp`. Public for the same reason as `workerPolicy`. -/
def authorPolicy (repo toolchain workspace scratch : String) : IO Policy := do
  let parse := fun s => IO.ofExcept (AbsPath.parse s)
  let p ← IO.ofExcept (AuthorPaths.make (← parse repo) (← parse toolchain) (← parse workspace)
    (← parse scratch))
  for d in [p.repo, p.toolchain, p.workspace, p.scratch, p.core, p.packages] do
    requirePath d .dir
  for f in [p.pin, p.gate] ++ p.manifests do requirePath f .file
  for name in ["home", "tmp"] do checkScratchChild (p.scratch.child name)
  return author p

/-- The policy of `sandbox build` over its three paths, each parsed and then checked on disk. The
workspace's `.lake` must be a directory already. Public for the same reason as `workerPolicy`. -/
def builderPolicy (repo toolchain workspace : String) : IO Policy := do
  let parse := fun s => IO.ofExcept (AbsPath.parse s)
  let repo ← parse repo
  let p ← IO.ofExcept (BuilderPaths.make repo (← parse toolchain) (← parse workspace))
  for d in [repo, p.toolchain, p.core, p.workspace, p.output] do requirePath d .dir
  return builder p

#guard (AbsPath.parse "/a/b").toOption.map AbsPath.path == some "/a/b"
#guard ["/", "a", "/a/", "/a/./b", "/a/../b", "/a//b", "/proc/a", "/dev", "/a\nb"].all
  (fun s => (AbsPath.parse s).isOk == false)
#guard !(AbsPath.within ⟨["author"]⟩ ⟨["auth"]⟩)
#guard let p := worker ⟨["program"]⟩; (p.tighten 3).isOk && !(p.tighten 301).isOk && !(p.tighten 0).isOk
#guard euidOf "Name:\tx\nUid:\t1000\t1000\t1000\t1000\nGid:\t1\t1\t1\t1\n" == some 1000
#guard euidOf "Uid:\t1000\t0\t1000\t1000\n" == some 0
#guard euidOf "Uid:\t0\t1000\t0\t0\n" == some 1000
#guard euidOf "Uid:\t0\t0\t0\t0\nUid:\t5\t5\t5\t5\n" == some 0
#guard euidOf "Uid:\t1000\t\t1000\t1000\n" == none
#guard euidOf "Uid:\t1000\t1000\t1000\n" == none
#guard euidOf "Uid:\t1000\t+1\t1000\t1000\n" == none && euidOf "Uid:\t1\t1_0\t1\t1\n" == none
#guard euidOf "Gid:\t0\t0\t0\t0\n" == none && euidOf "" == none
#guard euidOf " Uid:\t0\t0\t0\t0\n" == none && euidOf "Uidx:\t0\t0\t0\t0\n" == none
#guard euidOf "Uid:0\t1000\t1000\t1000\t1000\n" == none
#guard preflight (some 1000) (fun _ => true) "a" #["a", "b"] == []
#guard preflight (some 0) (fun _ => true) "a" #["a\x00b"] == [.nul, .root]
#guard preflight none (· != "/usr/bin/bwrap") "" #[] ==
  [.tool "/usr/bin/bwrap", .emptyCommand, .unknownUser]
#guard Refusal.describe [.tool "/t", .root] == "missing regular tool /t; run it as a normal user, not root"
#guard [Refusal.emptyCommand, .nul, .unknownUser].map Refusal.message ==
  ["the command is empty", "an argument holds a NUL byte",
   "cannot read the effective user id from /proc/self/status"]
#guard let a := spawnArgs #["/bin/bash", "-p", "-c"]; a.cmd == "/bin/bash" && a.args == #["-p", "-c"]
#guard (match (spawnArgs #["/bin/bash"]).stdin, (spawnArgs #["/bin/bash"] .piped).stdin with
  | .null, .piped => true
  | _, _ => false)

#eval show IO Unit from do
  IO.FS.withTempDir fun dir => do
    let file := dir / "tool"
    for path in [file, dir] do
      if ← regularFile path.toString then
        throw <| IO.userError "took a missing file or a directory for a regular file"
    IO.FS.writeFile file ""
    unless ← regularFile file.toString do throw <| IO.userError "missed a regular file"
    unless (← readStatus (dir / "missing")) == "" && (← readStatus dir) == "" do
      throw <| IO.userError "read a status file that cannot be read as text"

open Lean in
def audit (_ : AuditView.PrivateView) : CoreM Unit := do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let theorems := (← getEnv).constants.fold (fun acc n c =>
    if c.isTheorem && (`MitosGate.Sandbox).isPrefixOf (privateToUserName n) then acc.push n
    else acc) #[]
  for required in [``AuthorPaths.make_scratch_apart, ``BuilderPaths.make_workspace_apart,
      ``builder_writes, ``workerWithLinks_spec,
      ``workerWithLinks_none, ``argv_eq, ``launchPrefix_head,
      ``launchPrefix_last, ``nested_limits_le, ``euidOf_kernel, ``preflight_eq_nil_iff,
      ``root_mem_preflight, ``spawnArgs_env, ``spawnArgs_stdio] do
    unless theorems.contains required do throwError "missing sandbox theorem {required}"
  for n in theorems do
    for a in ← collectAxioms n do
      unless standard.contains a do throwError "{n} depends on the axiom {a}"

end MitosGate.Sandbox
