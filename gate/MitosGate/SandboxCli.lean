module

public import MitosGate.Accept
public import MitosGate.Sandbox
public import MitosGate.Util
meta import MitosGate.Util

@[expose] public section

/-! `lake exe mitos-gate sandbox author [--scratch <dir>] accept --workspace <dir> [accept options...]`

Runs `mitos-gate accept --workspace <dir> [accept options...]` under the author policy
(`Sandbox.author`). `lake exe` builds `mitos-gate` first and prints its build lines on standard
error. The steps, in order:

1. A root caller is refused (`Sandbox.euidOf`), before anything is made. `Sandbox.spawn` refuses
   one too.
2. The repository is the fourth parent of the gate binary, `<repo>/.lake/build/bin/mitos-gate`. A
   relative `--scratch` or `--workspace` is taken from there (`fromRepo`), and each must exist.
   A second `--workspace` among the accept options is refused.
3. The toolchain is the real path of what `lean --print-prefix` prints in the repository, less its
   one newline (`prefixOf`).
4. Without `--scratch`, a new directory under `TMPDIR` is made and kept. The scratch directory's
   path is printed either way.
5. `Sandbox.authorPolicy` checks the paths.
6. `Sandbox.spawn` starts the command, with `/dev/null` on its standard input and a pipe of its own
   on its standard output and error, or refuses with every reason (`Sandbox.preflight`). The two
   pipes are copied to this process's as the bytes come, and the command's exit code is this
   process's. Exit 124, the policy's time limit, adds a line that says so.

Exit 2 with a `sandbox: ` line and the usage: a refusal before the command started, and nothing
ran.

`lake exe mitos-gate sandbox build --workspace <dir>`

Runs `lake build --wfail` in the workspace under `Sandbox.builder`, so code that a workspace file
runs while it builds has no network, none of this process's environment, and only the workspace's
`.lake` to write (#720). CI builds `examples/acme` this way. Steps 1 to 3 and 6 are as above, and
the rest differs:

- The gate makes the workspace's `.lake` when there is none, and `Sandbox.builderPolicy` checks the
  paths. Core and its packages are read-only, so what the workspace imports must be built already.
- What the build prints goes through `ciLine`, line by line, because it can hold any text.
- After a build that passed, `.lake` may hold only regular files and directories. A link there would
  send a later write of an unsandboxed Lake, such as the scorer's, to a path the build chose. -/

namespace MitosGate.SandboxCli

open System (FilePath)

def usage : String :=
  "usage: lake exe mitos-gate sandbox author [--scratch <dir>] accept --workspace <dir> [accept options...]\n" ++
  "       lake exe mitos-gate sandbox build --workspace <dir>"

/-- An optional `--scratch <dir>` first, with a `<dir>` that is not empty. -/
def scratchArg : List String → Except String (Option String × List String)
  | "--scratch" :: dir :: more =>
    if dir.isEmpty then .error "--scratch needs a directory" else .ok (some dir, more)
  | ["--scratch"] => .error "--scratch needs a directory"
  | more => .ok (none, more)

/-- Then `accept --workspace <dir>`, with a `<dir>` that is not empty, and the accept options. -/
def acceptArgs : List String → Except String (String × List String)
  | "accept" :: "--workspace" :: ws :: rest =>
    if ws.isEmpty then .error "expected accept --workspace <dir>" else .ok (ws, rest)
  | _ => .error "expected accept --workspace <dir>"

/-- The accept options, none of which may be a second `--workspace`. -/
def acceptOptions (rest : List String) : Except String (List String) :=
  if rest.contains "--workspace" then .error "--workspace is given twice" else .ok rest

theorem acceptOptions_eq_ok {rest out : List String} :
    acceptOptions rest = .ok out ↔ out = rest ∧ "--workspace" ∉ rest := by
  unfold acceptOptions
  by_cases h : "--workspace" ∈ rest
  · simp [h]
  · simp [h, eq_comm]

/-- `sandbox build` takes `--workspace <dir>`, with a `<dir>` that is not empty, and nothing else. -/
def buildWorkspace : List String → Except String String
  | ["--workspace", ws] => if ws.isEmpty then .error "expected build --workspace <dir>" else .ok ws
  | _ => .error "expected build --workspace <dir>"

theorem buildWorkspace_eq_ok {args : List String} {ws : String} :
    buildWorkspace args = .ok ws ↔ args = ["--workspace", ws] ∧ ws ≠ "" := by
  unfold buildWorkspace
  split
  · split <;> simp_all
    rintro rfl
    assumption
  · simp_all

/-- The arguments of Lake for a workspace build. A warning fails it, as in every build of CI. -/
def buildArgs : Array String := #["build", "--wfail"]

/-- `lean --print-prefix` prints the prefix and one newline. Only that newline goes: a prefix that
ends in a space or a newline stays whole. -/
def prefixOf (out : String) : Except String String :=
  match out.toList.reverse with
  | '\n' :: rest => .ok (String.ofList rest.reverse)
  | _ => .error "expected a line from lean --print-prefix"

theorem prefixOf_line (s : String) : prefixOf (s ++ "\n") = .ok s := by
  simp [prefixOf]

theorem prefixOf_eq_ok {out s : String} : prefixOf out = .ok s ↔ out = s ++ "\n" := by
  constructor
  · intro h
    unfold prefixOf at h
    split at h
    · rename_i rest hr
      cases h
      apply String.toList_injective
      have := congrArg List.reverse hr
      simp only [List.reverse_reverse, List.reverse_cons] at this
      simp [this]
    · cases h
  · rintro rfl
    exact prefixOf_line s

/-- `p` as the wrapper read it after its `cd` to the repository: a relative path is taken from
`repo`. -/
def fromRepo (repo : FilePath) (p : String) : FilePath :=
  if (FilePath.mk p).isAbsolute then p else repo / p

#guard (scratchArg ["--scratch", "s", "accept"]).toOption == some (some "s", ["accept"])
#guard (scratchArg ["accept", "--scratch", "s"]).toOption == some (none, ["accept", "--scratch", "s"])
#guard (scratchArg []).toOption == some (none, [])
#guard (scratchArg ["--scratch"]).toOption.isNone && (scratchArg ["--scratch", ""]).toOption.isNone
#guard (acceptArgs ["accept", "--workspace", "w", "--plugin", "P"]).toOption == some ("w", ["--plugin", "P"])
#guard [[], ["accept"], ["accept", "--workspace"], ["accept", "--workspace", ""],
    ["--workspace", "w", "accept"], ["check", "--workspace", "w"]].all
  fun a => (acceptArgs a).toOption.isNone
#guard (acceptOptions ["--plugin", "--workspace"]).toOption.isNone
#guard (acceptOptions ["--plugin", "P", "--keep"]).toOption == some ["--plugin", "P", "--keep"]
#guard (prefixOf "/opt/lean \n\n").toOption == some "/opt/lean \n"
#guard (prefixOf "/opt/lean").toOption == none && (prefixOf "").toOption == none
#guard fromRepo "/r" "a/b" == FilePath.mk "/r/a/b" && fromRepo "/r" "/a" == FilePath.mk "/a"

/-- Copy `h` to `out` until `h` ends, flushing each chunk, so progress lines appear as they come. -/
partial def forward (h : IO.FS.Handle) (out : IO.FS.Stream) : IO Unit := do
  let chunk ← h.read 65536
  if chunk.isEmpty then return
  out.write chunk
  out.flush
  forward h out

/-- One line that a sandboxed command printed, as the CI log shows it. -/
def shownLine (b : ByteArray) : String := ciLine ((String.fromUTF8? b).getD "(a line that is not UTF-8)")

theorem shownLine_not_startsCommand (b : ByteArray) : ¬ startsCommand (shownLine b) :=
  ciLine_not_startsCommand _

/-- The lines of `b` that a newline ends, and the rest. -/
def takeLines (b : ByteArray) : Array ByteArray × ByteArray := Id.run do
  let mut out := #[]
  let mut start := 0
  for i in [0:b.size] do
    if b[i]! == 10 then
      out := out.push (b.extract start i)
      start := i + 1
  return (out, b.extract start b.size)

#guard let (ls, rest) := takeLines "a\n\n::x\nb".toUTF8
  ls.map shownLine == #["a", "", "\\u{003A}:x"] && shownLine rest == "b"
#guard shownLine ⟨#[0xff]⟩ == "(a line that is not UTF-8)"

/-- `forward`, with each line through `shownLine`. A line of more than 64 KiB is shown in parts. -/
partial def forwardLines (h : IO.FS.Handle) (out : IO.FS.Stream) (pending : ByteArray := .empty) :
    IO Unit := do
  let chunk ← h.read 65536
  if chunk.isEmpty then
    unless pending.isEmpty do out.putStrLn (shownLine pending)
    out.flush
    return
  let (lines, rest) := takeLines (pending ++ chunk)
  for l in lines do out.putStrLn (shownLine l)
  if rest.size > 65536 then
    out.putStrLn (shownLine rest)
    out.flush
    forwardLines h out
  else
    out.flush
    forwardLines h out rest

/-- The real path of `p`, or a refusal that names `what`. -/
def resolve (p : FilePath) (what : String) : IO String := do
  try return (← IO.FS.realPath p).toString
  catch _ => throw <| IO.userError s!"{what} does not exist"

/-- Steps 1 and 2: the repository, for a caller that is not root. -/
def repository : IO FilePath := do
  match Sandbox.euidOf (← IO.FS.readFile "/proc/self/status") with
  | some 0 => throw <| IO.userError Sandbox.Refusal.root.message
  | some _ => pure ()
  | none => throw <| IO.userError Sandbox.Refusal.unknownUser.message
  let some repo := (← IO.appPath).parent >>= (·.parent) >>= (·.parent) >>= (·.parent)
    | throw <| IO.userError "cannot find the repository from the gate binary's path"
  return ⟨← resolve repo "the repository"⟩

/-- Step 3: the toolchain that `lean` in the repository belongs to. -/
def toolchainOf (repo : FilePath) : IO String := do
  let out ← try IO.Process.output { cmd := "lean", args := #["--print-prefix"], cwd := some repo }
    catch e => throw <| IO.userError s!"could not read toolchain prefix: {e}"
  unless out.exitCode == 0 do
    throw <| IO.userError s!"could not read toolchain prefix: lean exited with {out.exitCode}: {trim out.stderr}"
  resolve (← IO.ofExcept (prefixOf out.stdout)) "the toolchain prefix"

/-- Steps 1 to 5: the policy, the command and its arguments, or the refusal. -/
def prepare (args : List String) : IO (Sandbox.Policy × String × Array String) := do
  let repo ← repository
  let (scratch, more) ← IO.ofExcept (scratchArg args)
  let scratch ← scratch.mapM fun s => resolve (fromRepo repo s) "scratch directory"
  let (ws, rest) ← IO.ofExcept (acceptArgs more)
  let workspace ← resolve (fromRepo repo ws) "workspace directory"
  let rest ← IO.ofExcept (acceptOptions rest)
  let toolchain ← toolchainOf repo
  let scratch ← match scratch with
    | some s => pure s
    | none => pure (← IO.FS.realPath (← IO.FS.createTempDir)).toString
  IO.eprintln (ciLine s!"sandbox author: scratch {scratch}")
  let policy ← Sandbox.authorPolicy repo.toString toolchain workspace scratch
  let gate := repo / ".lake" / "build" / "bin" / "mitos-gate"
  return (policy, gate.toString, #["accept", "--workspace", workspace] ++ rest.toArray)

/-- The policy, the command and its arguments of `sandbox build`, and the workspace's `.lake`. -/
def prepareBuild (args : List String) :
    IO (Sandbox.Policy × String × Array String × FilePath) := do
  let repo ← repository
  let ws ← IO.ofExcept (buildWorkspace args)
  let workspace : FilePath := ⟨← resolve (fromRepo repo ws) "workspace directory"⟩
  let toolchain ← toolchainOf repo
  let output := workspace / ".lake"
  unless ← output.pathExists do IO.FS.createDir output
  let policy ← Sandbox.builderPolicy repo.toString toolchain workspace.toString
  return (policy, (FilePath.mk toolchain / "bin" / "lake").toString, buildArgs, output)

/-- Step 6, once `Sandbox.spawn` started the command: copy its output with `copy`, and give its exit
code. -/
def launch (what : String) (copy : IO.FS.Handle → IO.FS.Stream → IO Unit)
    (child : IO.Process.Child Sandbox.Stdio) : IO UInt32 := do
  let err ← IO.asTask (copy child.stderr (← IO.getStderr)) .dedicated
  copy child.stdout (← IO.getStdout)
  let copied ← IO.wait err
  let code ← child.wait
  IO.ofExcept copied
  if code == 124 then IO.eprintln s!"sandbox {what}: stopped at the policy's time limit"
  return code

/-- Exit 1 unless `output`, which a sandboxed build wrote, holds only regular files and
directories. -/
def checkOutput (output : FilePath) : IO UInt32 := do
  match ← (Accept.regularFiles output).run with
  | .ok _ => return 0
  | .error e =>
    IO.eprintln (ciLine s!"sandbox build: {output}: {e}")
    return 1

/-- The `sandbox` case of `gate/Main.lean`. -/
def run (args : List String) : IO UInt32 := do
  let fail := fun (msg : String) => do
    IO.eprintln (ciLine s!"sandbox: {msg}")
    IO.eprintln usage
    return (2 : UInt32)
  match args with
  | "author" :: more =>
    match ← (prepare more).toBaseIO with
    | .error e => fail (toString e)
    | .ok (policy, cmd, cmdArgs) =>
      flushParentStdoutBeforeChild
      match ← Sandbox.spawn policy cmd cmdArgs with
      | .error rs => fail (Sandbox.Refusal.describe rs)
      | .ok child => launch "author" forward child
  | "build" :: more =>
    match ← (prepareBuild more).toBaseIO with
    | .error e => fail (toString e)
    | .ok (policy, cmd, cmdArgs, output) =>
      IO.eprintln (ciLine s!"sandbox build: no network, and only {output} is writable")
      flushParentStdoutBeforeChild
      match ← Sandbox.spawn policy cmd cmdArgs with
      | .error rs => fail (Sandbox.Refusal.describe rs)
      | .ok child =>
        match ← launch "build" (forwardLines · ·) child with
        | 0 => checkOutput output
        | code => return code
  | _ => fail "expected sandbox author or sandbox build"

end MitosGate.SandboxCli
