module

public import Lean.CoreM
public import Lean.Util.CollectAxioms
public import MitosGate.AuditView
public import MitosGate.Util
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
  | read | readIfThere | write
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

private def systemBinds : List Bind :=
  ⟨⟨["usr"]⟩, .read⟩ :: ["bin", "lib", "lib64", "sbin"].map (fun p => ⟨⟨[p]⟩, .readIfThere⟩)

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
private def AuthorPaths.accepted (p : AuthorPaths) := p.workspace.child "accepted"

def AuthorPaths.fixedBinds (p : AuthorPaths) : List Bind :=
  systemBinds ++ [⟨⟨["etc"]⟩, .read⟩, ⟨p.toolchain, .read⟩, ⟨p.core, .read⟩, ⟨p.pin, .read⟩] ++
    p.manifests.map (⟨·, .read⟩) ++
    [⟨p.packages, .read⟩, ⟨p.gate, .read⟩, ⟨p.workspace, .read⟩, ⟨p.accepted, .write⟩]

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

def worker (program : AbsPath) : Policy :=
  ⟨systemBinds ++ [⟨program, .read⟩], [], [], none, ⟨300, 64, 6 * 1024^3, 0⟩, .refused⟩

/-- The built check's reader (`MitosGate.BuiltScan`): it reads the toolchain, the judging
directory and core's packages, writes nothing, has no network and starts no nested sandbox. The
address-space limit covers one import of a plugin's closure. -/
def reader (program : AbsPath) (reads : List AbsPath) (env : List (String × String)) : Policy :=
  ⟨systemBinds ++ (program :: reads).map (⟨·, .read⟩), [], env, none,
   ⟨120, 64, 16 * 1024^3, 0⟩, .refused⟩

def Policy.tighten (p : Policy) (seconds : Nat) : Except String Policy :=
  if seconds == 0 || p.limits.seconds < seconds then
    .error s!"--seconds {seconds} is not between 1 and the policy's {p.limits.seconds}"
  else .ok {p with limits.seconds := seconds}

private def shell := "/bin/bash"
private def unshare := "/usr/bin/unshare"
private def timer := "/usr/bin/timeout"
private def bwrap := "/usr/bin/bwrap"
private def prlimit := "/usr/bin/prlimit"

private def front := r#"if (( EUID == 0 )); then echo "sandbox: run it as a normal user, not root" >&2; exit 125; fi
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
exec -c "$@""#

private def Bind.args (b : Bind) : List String :=
  let flag := match b.access with
    | .read => "--ro-bind"
    | .readIfThere => "--ro-bind-try"
    | .write => "--bind"
  [flag, b.path.path, b.path.path]

private def limitArg (name : String) (n : Nat) := s!"--{name}={n}:{n}"

def argv (p : Policy) (cmd : String) (args : Array String) : Array String :=
  let l := p.limits
  ( [shell, "-p", "-c", front, "sandbox", unshare, "--user", "--map-current-user", "--pid",
     "--fork", "--mount-proc", "--kill-child", "--", timer, "--signal=TERM", "--kill-after=5",
     toString l.seconds, bwrap, "--unshare-user", "--unshare-ipc", "--unshare-pid",
     "--unshare-net", "--unshare-uts", "--unshare-cgroup-try"] ++
    (if p.nesting == .refused then ["--disable-userns"] else []) ++
    ["--die-with-parent", "--new-session", "--cap-drop", "ALL", "--clearenv", "--proc", "/proc",
     "--dev", "/dev"] ++ p.binds.flatMap Bind.args ++ p.dirs.flatMap (fun d => ["--dir", d.path]) ++
    ["--remount-ro", "/", "--remount-ro", "/dev"] ++
    p.env.flatMap (fun (k, v) => ["--setenv", k, v]) ++
    ["--chdir", (p.cwd.map AbsPath.path).getD "/", "--", prlimit, limitArg "nproc" l.processes, limitArg "as" l.memory,
     limitArg "fsize" l.fileBytes, "--core=0:0", "--", cmd]).toArray ++ args

def render (xs : Array String) : String :=
  .ofList (['\x00'].intercalate (xs.toList.map String.toList ++ [[]]))

theorem render_splits (xs : Array String) (h : ∀ x ∈ xs.toList, '\x00' ∉ x.toList) :
    (render xs).toList.splitOn '\x00' = xs.toList.map String.toList ++ [[]] := by
  simp only [render, String.toList_ofList]
  apply List.splitOn_intercalate
  · intro l hl
    rcases List.mem_append.mp hl with hm | he
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      exact h x hx
    · simp only [List.mem_singleton] at he
      simp [he]
  · simp

private structure Options where
  flags : List (String × String)
  cmd : String
  args : List String
  deriving BEq, Repr

private def parseOptions (args : List String) (seen : List (String × String) := []) :
    Except String Options := do
  match args with
  | "--" :: cmd :: rest =>
    if cmd.isEmpty then throw "the command is empty"
    return ⟨seen, cmd, rest⟩
  | flag :: value :: rest =>
    unless ["--repo", "--toolchain", "--workspace", "--scratch", "--seconds"].contains flag do
      throw s!"unknown or incomplete option {flag}"
    if (seen.lookup flag).isSome then throw s!"{flag} is given twice"
    parseOptions rest ((flag, value) :: seen)
  | _ => throw "expected options followed by -- and a command"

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

/-- The worker policy over its program, which must be a regular file at its own real path. Public so
that `Suite.SandboxArgv` checks the path refusals on fixture directories without the printer. -/
def workerPolicy (program : String) : IO Policy := do
  let p ← IO.ofExcept (AbsPath.parse program)
  requirePath p .file
  return worker p

/-- The author policy over its four paths, each parsed and then checked on disk: the paths of
`AuthorPaths.make`, the directories and files that the policy mounts, and the scratch children
`home` and `tmp`. Public for the same reason as `workerPolicy`. -/
def authorPolicy (repo toolchain workspace scratch : String) : IO Policy := do
  let parse := fun s => IO.ofExcept (AbsPath.parse s)
  let p ← IO.ofExcept (AuthorPaths.make (← parse repo) (← parse toolchain) (← parse workspace)
    (← parse scratch))
  for d in [p.repo, p.toolchain, p.workspace, p.scratch, p.core, p.packages, p.accepted] do
    requirePath d .dir
  for f in [p.pin, p.gate] ++ p.manifests do requirePath f .file
  for name in ["home", "tmp"] do checkScratchChild (p.scratch.child name)
  return author p

private def authorFrom (o : Options) : IO Policy := do
  let pathOf := fun flag => do
    let some s := o.flags.lookup flag | throw <| IO.userError s!"the author policy needs {flag}"
    pure s
  authorPolicy (← pathOf "--repo") (← pathOf "--toolchain") (← pathOf "--workspace")
    (← pathOf "--scratch")

private def requireTool (name : String) : IO Unit := do
  unless (← (System.FilePath.mk name).metadata).type == .file do
    throw <| IO.userError s!"missing regular tool {name}"

private def command (args : List String) : IO (Array String) := do
  if args.any (·.contains '\x00') then throw <| IO.userError "an argument holds a NUL byte"
  let "argv" :: name :: rest := args | throw <| IO.userError "expected argv author or argv worker"
  let o ← IO.ofExcept (parseOptions rest)
  let mut p ← match name with
    | "worker" => do
      if o.flags.any (·.1 != "--seconds") then throw <| IO.userError "the worker takes no path options"
      workerPolicy o.cmd
    | "author" => authorFrom o
    | _ => throw <| IO.userError s!"there is no policy {name}: author or worker"
  if let some s := o.flags.lookup "--seconds" then
    let some n := s.toNat? | throw <| IO.userError "--seconds needs a positive integer"
    p ← IO.ofExcept (p.tighten n)
  for name in [shell, unshare, timer, bwrap, prlimit] do requireTool name
  return argv p o.cmd o.args.toArray

def cli (args : List String) (usage : String) : IO UInt32 := do
  try
    let bytes := (render (← command args)).toUTF8
    let out ← IO.getStdout
    out.write bytes
    out.flush
    return 0
  catch e =>
    IO.eprintln (ciLine s!"sandbox: {e}")
    IO.eprintln usage
    return 2

#guard (AbsPath.parse "/a/b").toOption.map AbsPath.path == some "/a/b"
#guard ["/", "a", "/a/", "/a/./b", "/a/../b", "/a//b", "/proc/a", "/dev", "/a\nb"].all
  (fun s => (AbsPath.parse s).isOk == false)
#guard !(AbsPath.within ⟨["author"]⟩ ⟨["auth"]⟩)
#guard (render #["a", "", "b c"]).toList == "a\x00\x00b c\x00".toList
#guard (parseOptions ["--", "/x", "--repo", "a b"]).toOption == some ⟨[], "/x", ["--repo", "a b"]⟩
#guard !(parseOptions ["--seconds", "1", "--seconds", "1", "--", "/x"]).isOk
#guard let p := worker ⟨["program"]⟩; (p.tighten 3).isOk && !(p.tighten 301).isOk && !(p.tighten 0).isOk
-- A policy that runs inside the author policy (the worker, the built check's reader) cannot raise
-- a limit that the author's `prlimit` set: `prlimit` refuses to go above the hard limit.
#guard let a := (author ⟨⟨["r"]⟩, ⟨["t"]⟩, ⟨["r", "w"]⟩, ⟨["s"]⟩⟩).limits
  [(worker ⟨["p"]⟩).limits, (reader ⟨["p"]⟩ [] []).limits].all fun l =>
    l.seconds ≤ a.seconds && l.processes ≤ a.processes && l.memory ≤ a.memory &&
      l.fileBytes ≤ a.fileBytes

#eval show IO Unit from do
  let .error e ← (command ["argv", "worker", "--", "/unused", "a\x00b"]).toBaseIO
    | throw <| IO.userError "expected a NUL refusal"
  unless e.toString == "an argument holds a NUL byte" do throw e
  IO.FS.withTempDir fun dir => do
    let file := dir / "tool"
    for path in [file, dir] do
      if (← (requireTool path.toString).toBaseIO).isOk then
        throw <| IO.userError "accepted a missing or non-regular tool"
    IO.FS.writeFile file ""
    requireTool file.toString

open Lean in
def audit (_ : AuditView.PrivateView) : CoreM Unit := do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let theorems := (← getEnv).constants.fold (fun acc n c =>
    if c.isTheorem && (`MitosGate.Sandbox).isPrefixOf n then acc.push n else acc) #[]
  for required in [``render_splits, ``AuthorPaths.make_scratch_apart] do
    unless theorems.contains required do throwError "missing sandbox theorem {required}"
  for n in theorems do
    for a in ← collectAxioms n do
      unless standard.contains a do throwError "{n} depends on the axiom {a}"

end MitosGate.Sandbox
