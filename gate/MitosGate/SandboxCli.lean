module

public import MitosGate.Sandbox
public import MitosGate.Util

@[expose] public section

/-! `lake exe mitos-gate sandbox author [--scratch <dir>] accept --workspace <dir> [accept options...]`

Runs `mitos-gate accept --workspace <dir> [accept options...]` under the author policy
(`Sandbox.author`). `lake exe` builds `mitos-gate` first and prints its build lines on standard
error. The steps, in order:

1. A root caller is refused (`euidOf`).
2. The repository is the fourth parent of the gate binary, `<repo>/.lake/build/bin/mitos-gate`. A
   relative `--scratch` or `--workspace` is taken from there (`fromRepo`), and each must exist.
   A second `--workspace` among the accept options is refused.
3. The toolchain is the real path of what `lean --print-prefix` prints in the repository, less its
   one newline (`prefixOf`).
4. Without `--scratch`, a new directory under `TMPDIR` is made and kept. The scratch directory's
   path is printed either way.
5. `Sandbox.authorPolicy` checks the paths, and `Sandbox.checkedArgv` the launch.
6. The command runs with `/dev/null` on its standard input. Its standard output and error are copied
   to this process's as they come, and its exit code is this process's. Exit 124, the policy's time
   limit, adds a line that says so.

Exit 2 with a `sandbox: ` line and the usage: a refusal before step 6, and nothing ran. -/

namespace MitosGate.SandboxCli

open System (FilePath)

def usage : String :=
  "usage: lake exe mitos-gate sandbox author [--scratch <dir>] accept --workspace <dir> [accept options...]"

/-- The effective user id in the text of `/proc/self/status`: the second number of its first `Uid:`
line, which the kernel writes as `Uid:\t<real>\t<effective>\t<saved>\t<filesystem>`. Any other
shape gives `none`. -/
def euidOf (status : String) : Option Nat :=
  match (status.splitOn "\n").find? (·.startsWith "Uid:") with
  | some line =>
    match line.splitOn "\t" with
    | ["Uid:", _, e, _, _] => if e.all Char.isDigit then e.toNat? else none
    | _ => none
  | none => none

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

#guard euidOf "Name:\tx\nUid:\t1000\t1000\t1000\t1000\nGid:\t1\t1\t1\t1\n" == some 1000
#guard euidOf "Uid:\t1000\t0\t1000\t1000\n" == some 0
#guard euidOf "Uid:\t0\t1000\t0\t0\n" == some 1000
#guard euidOf "Uid:\t0\t0\t0\t0\nUid:\t5\t5\t5\t5\n" == some 0
#guard euidOf "Uid:\t1000\t\t1000\t1000\n" == none
#guard euidOf "Uid:\t1000\t1000\t1000\n" == none
#guard euidOf "Uid:\t1000\t+1\t1000\t1000\n" == none && euidOf "Uid:\t1\t1_0\t1\t1\n" == none
#guard euidOf "Gid:\t0\t0\t0\t0\n" == none
#guard euidOf " Uid:\t0\t0\t0\t0\n" == none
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

/-- The real path of `p`, or a refusal that names `what`. -/
def resolve (p : FilePath) (what : String) : IO String := do
  try return (← IO.FS.realPath p).toString
  catch _ => throw <| IO.userError s!"{what} does not exist"

/-- Steps 1 to 5: the vector to launch, or the refusal. -/
def prepare (args : List String) : IO (Array String) := do
  match euidOf (← IO.FS.readFile "/proc/self/status") with
  | some 0 => throw <| IO.userError "run it as a normal user, not root"
  | some _ => pure ()
  | none => throw <| IO.userError "cannot read the effective user id from /proc/self/status"
  let some repo := (← IO.appPath).parent >>= (·.parent) >>= (·.parent) >>= (·.parent)
    | throw <| IO.userError "cannot find the repository from the gate binary's path"
  let repo : FilePath := ⟨← resolve repo "the repository"⟩
  let (scratch, more) ← IO.ofExcept (scratchArg args)
  let scratch ← scratch.mapM fun s => resolve (fromRepo repo s) "scratch directory"
  let (ws, rest) ← IO.ofExcept (acceptArgs more)
  let workspace ← resolve (fromRepo repo ws) "workspace directory"
  let rest ← IO.ofExcept (acceptOptions rest)
  let out ← try IO.Process.output { cmd := "lean", args := #["--print-prefix"], cwd := some repo }
    catch e => throw <| IO.userError s!"could not read toolchain prefix: {e}"
  unless out.exitCode == 0 do
    throw <| IO.userError s!"could not read toolchain prefix: lean exited with {out.exitCode}: {trim out.stderr}"
  let toolchain ← resolve (← IO.ofExcept (prefixOf out.stdout)) "the toolchain prefix"
  let scratch ← match scratch with
    | some s => pure s
    | none => pure (← IO.FS.realPath (← IO.FS.createTempDir)).toString
  IO.eprintln (ciLine s!"sandbox author: scratch {scratch}")
  let policy ← Sandbox.authorPolicy repo.toString toolchain workspace scratch
  let gate := repo / ".lake" / "build" / "bin" / "mitos-gate"
  Sandbox.checkedArgv policy gate.toString (#["accept", "--workspace", workspace] ++ rest.toArray)

/-- Step 6: run the vector and copy its output. -/
def launch (v : Array String) : IO UInt32 := do
  let cmd :: args := v.toList | throw <| IO.userError "an empty command"
  flushParentStdoutBeforeChild
  let child ← IO.Process.spawn
    { cmd, args := args.toArray, stdin := .null, stdout := .piped, stderr := .piped }
  let err ← IO.asTask (forward child.stderr (← IO.getStderr)) .dedicated
  forward child.stdout (← IO.getStdout)
  let copied ← IO.wait err
  let code ← child.wait
  IO.ofExcept copied
  if code == 124 then IO.eprintln "sandbox author: stopped at the author policy's time limit"
  return code

/-- The `sandbox` case of `gate/Main.lean`. -/
def run (args : List String) : IO UInt32 := do
  let fail := fun (msg : String) => do
    IO.eprintln (ciLine s!"sandbox: {msg}")
    IO.eprintln usage
    return (2 : UInt32)
  let "author" :: more := args | fail "expected sandbox author"
  match ← (prepare more).toBaseIO with
  | .error e => fail (toString e)
  | .ok v => launch v

end MitosGate.SandboxCli
