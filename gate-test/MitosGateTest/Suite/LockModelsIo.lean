module

public import MitosGate.Util
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
`mitos-gate lock-models` on a hostile model file: an I/O error on a model's content, on a model's
name and on a name with a `%` prints as one workflow command, with the hostile text escaped, and
writes no `models.lock`. These cases came from `Suite.RunLog`, which held them because `runlog`
printed its I/O errors the same way; they moved here when the run log was removed.

A file name that is not UTF-8 cannot be a Lean string, so `xargsRaw` gives such a name to `mv` and
`rm` through `xargs -0`, as bytes on its standard input.
-/

namespace MitosGateTest.Suite.LockModelsIo

open System (FilePath)

/-- How long one child process may run. -/
def childMs : Nat := 60000

/-- Run `cmd` on `items`, paths given as bytes that need not be UTF-8: `xargs -0` reads them from
standard input, each ended by a NUL. -/
def xargsRaw (cmd : Array String) (items : List ByteArray) : IO Unit := do
  MitosGate.flushParentStdoutBeforeChild
  let child ← do
    let (stdin, child) ← (← IO.Process.spawn {
      cmd := "xargs", args := #["-0"] ++ cmd, stdin := .piped, stdout := .piped,
      stderr := .piped }).takeStdin
    stdin.write (items.foldl (fun acc i => acc ++ i ++ ByteArray.mk #[0]) ByteArray.empty)
    stdin.flush
    pure child
  let out ← IO.asTask child.stdout.readToEnd .dedicated
  let err ← child.stderr.readToEnd
  let code ← child.wait
  discard <| IO.ofExcept out.get
  unless code == 0 do throw <| IO.userError s!"xargs {cmd} failed (exit {code}): {err}"

/-- The bytes of `dir / name`, then the byte 0xFF, then `ext`: a path that is not UTF-8. -/
def rawPath (dir : FilePath) (name ext : String) : ByteArray :=
  (dir / name).toString.toUTF8 ++ ByteArray.mk #[0xff] ++ ext.toUTF8

/-- The model file of the second `lock-models` workspace, whose name is not UTF-8. -/
def lockNameFile (tmp : FilePath) : ByteArray :=
  rawPath (tmp / "lockmodels" / "name" / "Models") "y\n::error::forged" ".lean"

/-- The lines of `text` as `grep` reads them: split at each newline, with no empty line after a
final one. -/
def lines (text : String) : List String :=
  if text.isEmpty then []
  else
    let ls := text.splitOn "\n"
    if text.endsWith "\n" then ls.dropLast else ls

/-- What follows the first `p` in `s`. -/
def after? (p : List Char) : List Char → Option (List Char)
  | [] => if p.isEmpty then some [] else none
  | s@(_ :: t) => if p.isPrefixOf s then some (s.drop p.length) else after? p t

/-- A pattern of `grep`: the literal pieces between its `.*`, and whether it is anchored at the
start (`^`) and at the end (`$`) of a line. -/
structure Pat where
  start : Bool
  parts : List String
  stop : Bool := false
  deriving Repr

/-- `^p0.*p1...`, with `$` when `stop`. -/
def starts (parts : List String) (stop : Bool := false) : Pat := { start := true, parts, stop }

/-- The pieces are in `rest` in order, each after the one before; with `stop`, the last one ends
`rest`. -/
def follow (stop : Bool) : List (List Char) → List Char → Bool
  | [], rest => !stop || rest.isEmpty
  | [p], rest => if stop then p.isSuffixOf rest else (after? p rest).isSome
  | p :: ps, rest =>
    match after? p rest with
    | some r => follow stop ps r
    | none => false

/-- `line` matches `pat`, as `grep` reads one line. -/
def Pat.matchesLine (pat : Pat) (line : String) : Bool :=
  let cs := line.toList
  match pat.start, pat.parts.map String.toList with
  | true, p :: ps => p.isPrefixOf cs && follow pat.stop ps (cs.drop p.length)
  | _, ps => follow pat.stop ps cs

/-- A line of `text` matches, as `grep -q` asks. -/
def Pat.matches (pat : Pat) (text : String) : Bool := (lines text).any pat.matchesLine

/-- `[[:space:]]`. -/
def blank (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\x0b' || c == '\x0c' || c == '\r'

/-- Run the gate binary in `tmp`, and return its exit code and its standard output and standard
error together. -/
def gate (ctx : Context) (tmp : FilePath) (args : Array String) : IO (UInt32 × String) := do
  let o ← Workspace.runGate ctx.root args (some tmp) (timeoutMs := some childMs)
  return (o.exitCode, o.stdout ++ o.stderr)

/-- `part`, the bytes of one character, is not in the output. -/
def noRaw (name what out part : String) : CheckM Unit :=
  expect name (!Workspace.has out part) s!"raw {what} in the output: {out}"

/-- With no `models.lock`, `mitos-gate lock-models --workspace ws` and `mode` exits 1 with one
line, which is the gate's one workflow command and matches `pat`, and writes no `models.lock`.
Returns the output. -/
def lockExpect (ctx : Context) (tmp : FilePath) (name : String) (ws : FilePath) (pat : Pat)
    (mode : Array String) : CheckM String := do
  let lock := ws / "models.lock"
  if ← lock.pathExists then IO.FS.removeFile lock
  let (got, out) ← gate ctx tmp (#["lock-models", "--workspace", ws.toString] ++ mode)
  let ls := lines (out.replace "\r" "\n")
  let cmds := ls.filter fun l =>
    let rest := l.toList.dropWhile blank
    "::".toList.isPrefixOf rest || "##[".toList.isPrefixOf rest
  if got != 1 then expect name false s!"exit {got}, expected 1; output: {out}"
  else if ls.length != 1 || cmds.length != 1 then
    expect name false
      s!"{ls.length} line(s) and {cmds.length} workflow command(s), expected the gate's one; output: {out}"
  else if !pat.matches out then expect name false s!"the output does not match {repr pat}; output: {out}"
  else if ← lock.pathExists then expect name false "models.lock was written"
  else expect name true
  return out

/-- `lock-models` on a model file that is not UTF-8 and on a model file whose name is not, each with
a newline and a workflow command in its name, and on a model file whose name holds a `%`. -/
def lockModels (ctx : Context) (tmp : FilePath) : CheckM Unit := do
  let ws := tmp / "lockmodels" / "content"
  IO.FS.createDirAll (ws / "Models")
  IO.FS.writeFile (ws / "Models" / "A.lean") "def a := 1\n"
  IO.FS.writeBinFile (ws / "Models" / "x\n::warning::forged-by-lock-models.lean") (ByteArray.mk #[0xff])
  for (label, mode) in [("lock-models", #[]), ("lock-models --check", #["--check"])] do
    discard <| lockExpect ctx tmp s!"{label}: an I/O error on a model's content prints safely" ws
      (starts ["::error::lock-models stopped on an I/O error: ",
        "/Models/x\\u{000A}::warning::forged-by-lock-models.lean"]) mode
  -- The name is not UTF-8, so Lean looks for a file named with U+FFFD, and the error says it is
  -- missing.
  let ws := tmp / "lockmodels" / "name"
  IO.FS.createDirAll (ws / "Models")
  IO.FS.writeFile (ws / "Models" / "A.lean") "def a := 1\n"
  IO.FS.writeFile (tmp / "lockmodels" / "plain") "def y := 1\n"
  xargsRaw #["mv", "--"] [(tmp / "lockmodels" / "plain").toString.toUTF8, lockNameFile tmp]
  for (label, mode) in [("lock-models", #[]), ("lock-models --check", #["--check"])] do
    let out ← lockExpect ctx tmp s!"{label}: an I/O error on a model's name prints safely" ws
      (starts ["::error::lock-models stopped on an I/O error: ",
        "/Models/y\\u{000A}::error::forged\\u{FFFD}.lean"] (stop := true)) mode
    noRaw s!"{label}: no raw U+FFFD in the output of the name case" "U+FFFD" out "�"
  let ws := tmp / "lockmodels" / "percent"
  IO.FS.createDirAll (ws / "Models")
  IO.FS.writeBinFile (ws / "Models" / "x%0A.lean") (ByteArray.mk #[0xff])
  discard <| lockExpect ctx tmp "lock-models: an I/O error escapes %" ws
    (starts ["::error::lock-models stopped on an I/O error: ", "/Models/x%250A.lean"]) #[]

/-- Every case in one scratch directory. Lean cannot name the file whose name is not UTF-8, so
`IO.FS.withTempDir` could not remove it: it is removed by its bytes first. -/
def run (ctx : Context) : CheckM Unit :=
  IO.FS.withTempDir fun tmp => do
    try
      lockModels ctx tmp
    finally
      xargsRaw #["rm", "-f", "--"] [lockNameFile tmp]

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.LockModelsIo
