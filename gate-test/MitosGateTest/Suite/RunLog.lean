module

public import MitosGate.Util
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
`mitos-gate runlog` on the gate binary: the cases of the retired `gate/runlog-test.sh`, in its
order and under its names. Each case writes a base and a head folder under one scratch directory and
runs the binary on them. The script's `expect` asked for an exit code and a line of standard output
and standard error together that matched a pattern of `grep -E`; a `Pat` here is such a pattern,
literal text with `.*` between the pieces and an optional `^` and `$`, so it reads a `.` of the
script's patterns as a `.`, not as any character. The script's checks that printed only on a
failure (a symlink's target printed, a raw control or format character, a line that is not an
annotation) are checks of their own here, named after the case they follow.

Two more blocks came with the script. `lock-models` prints its I/O error through
`RunLog.escapeData` and `oneLine`, as `runlog` does, so its four cases of a hostile model file are
here. Git replays what a rebase does to a day file and to record files, one per attempt: the suite
runs Git from Lean in two scratch repositories, as `Workspace.git` does, and runs the binary on
copies of `ops/runs` that `snap` takes out of a commit, as `ci-lane.sh prove` gives it the merge
base.

The cases of `pins`, after the script's, are new. Each pins a one-line mutant of the check that
every case of the script left green.

A file name that is not UTF-8 cannot be a Lean string, so `xargsRaw` gives such a name to `mv` and
`rm` through `xargs -0`, as bytes on its standard input.
-/

namespace MitosGateTest.Suite.RunLog

open System (FilePath)

/-- How long one child process may run. -/
def childMs : Nat := 60000

/-- One record on one line, as the script's `rec` printed it: `task` and `note` go into the JSON
as they are, unescaped, so a case can write JSON escapes into them. -/
def record (task : String) (attempt : Nat) (note : String := "") : String :=
  "{\"task\":\"" ++ task ++ "\",\"role\":\"builder\",\"model\":\"m\",\"attempt\":" ++
    toString attempt ++ ",\"iterations\":1,\"wall_min\":2,\"tokens\":null," ++
    "\"errors_by_kind\":{\"unsolved_goals\":1},\"lint_hits\":[],\"escalations\":[\"hint\"]," ++
    "\"outcome\":\"in-review\",\"note\":\"" ++ note ++ "\"}\n"

/-- The script's `put`: `record task attempt note` in `dir/day/<task>-builder-<attempt>.json`. -/
def put (dir : FilePath) (day task : String) (attempt : Nat) (note : String := "") : IO Unit := do
  IO.FS.createDirAll (dir / day)
  IO.FS.writeFile (dir / day / s!"{task}-builder-{attempt}.json") (record task attempt note)

/-- The script's `fresh`: an empty base and head folder under `tmp/name`. -/
def fresh (tmp : FilePath) (name : String) : IO (FilePath × FilePath) := do
  let b := tmp / name / "base"
  let h := tmp / name / "head"
  IO.FS.createDirAll b
  IO.FS.createDirAll h
  return (b, h)

/-- `ln -s target link`. -/
def symlink (target link : FilePath) : IO Unit :=
  Workspace.runOk "ln" #["-s", target.toString, link.toString]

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

/-- The file of the `ioerror` case, whose name is not UTF-8. -/
def ioerrorFile (tmp : FilePath) : ByteArray :=
  rawPath (tmp / "ioerror" / "head") "z\n::warning::injected" ".ndjson"

/-- The model file of the second `lock-models` workspace, whose name is not UTF-8. -/
def lockNameFile (tmp : FilePath) : ByteArray :=
  rawPath (tmp / "lockmodels" / "name" / "Models") "y\n::error::forged" ".lean"

/-- The file of the `%` pin of an I/O error, whose name is not UTF-8. -/
def ioerrorPctFile (tmp : FilePath) : ByteArray :=
  rawPath (tmp / "ioerrorpct" / "head") "p%0A" ".ndjson"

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

/-- A pattern of the script's `grep`: the literal pieces between its `.*`, and whether it was
anchored at the start (`^`) and at the end (`$`) of a line. -/
structure Pat where
  start : Bool
  parts : List String
  stop : Bool := false
  deriving Repr

/-- `^p0.*p1...`, with `$` when `stop`. -/
def starts (parts : List String) (stop : Bool := false) : Pat := { start := true, parts, stop }

/-- `p0.*p1...`, anywhere in a line. -/
def holds (parts : List String) : Pat := { start := false, parts }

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

/-- A character that the script's `LC_ALL=C grep -q $'[\x01-\x08\x0b-\x1f\x7f]'` finds. Every
byte of a character of more than one UTF-8 byte is 128 or more, so the check of characters finds
exactly the bytes that the script's check found. -/
def rawControl (c : Char) : Bool :=
  (1 ≤ c.toNat && c.toNat ≤ 8) || (0x0b ≤ c.toNat && c.toNat ≤ 0x1f) || c.toNat == 0x7f

/-- `[[:space:]]`. -/
def blank (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\x0b' || c == '\x0c' || c == '\r'

/-- A line that `^[[:space:]]*::` matches: one that starts a workflow command. -/
def startsCommand (l : String) : Bool := "::".toList.isPrefixOf (l.toList.dropWhile blank)

/-- A line that `^[0-9]* run-log problem(s)` matches. -/
def summaryLine (l : String) : Bool :=
  " run-log problem(s)".toList.isPrefixOf (l.toList.dropWhile Char.isDigit)

/-- Run the gate binary in `tmp`, and return its exit code and its standard output and standard
error together, as the script's `>"$out" 2>&1` kept them. -/
def gate (ctx : Context) (tmp : FilePath) (args : Array String) : IO (UInt32 × String) := do
  let o ← Workspace.runGate ctx.root args (some tmp) (timeoutMs := some childMs)
  return (o.exitCode, o.stdout ++ o.stderr)

/-- The script's `expect`: `mitos-gate runlog args` exits `code`, and a line of its output matches
`pat`. Returns the output, which the checks after some cases read. -/
def expectRunlog (ctx : Context) (tmp : FilePath) (name : String) (code : UInt32) (pat : Pat)
    (args : Array String) : CheckM String := do
  let (got, out) ← gate ctx tmp (#["runlog"] ++ args)
  if got != code then expect name false s!"exit {got}, expected {code}; output: {out}"
  else expect name (pat.matches out) s!"the output does not match {repr pat}; output: {out}"
  return out

/-- The script's `raw`: `part`, the bytes of one character, is not in the output. -/
def noRaw (name what out part : String) : CheckM Unit :=
  expect name (!Workspace.has out part) s!"raw {what} in the output: {out}"

/-- Every line of the output is an annotation or the summary. -/
def onlyAnnotations (name out : String) : CheckM Unit :=
  expect name ((lines out).all fun l => l.startsWith "::error " || summaryLine l)
    s!"a line that is not an annotation or the summary: {out}"

/-- The checks of the day files (`*.ndjson`) and of what a run-log folder may hold. -/
def dayFiles (ctx : Context) (tmp : FilePath) : CheckM Unit := do
  let run := expectRunlog ctx tmp
  let both (b h : FilePath) : Array String := #["--base", b.toString, "--head", h.toString]
  let head (h : FilePath) : Array String := #["--head", h.toString]

  let (b, h) ← fresh tmp "append"
  IO.FS.writeFile (b / "d1.ndjson") (record "A" 1 ++ record "B" 1)
  IO.FS.writeFile (h / "d1.ndjson") (record "A" 1 ++ record "B" 1 ++ record "C" 1 ++ record "A" 2)
  discard <| run "an appended day-file line fails" 1
    (starts [s!"::error file={h}/d1.ndjson,line=3::line 3 is not in the merge-base version: a day file may not gain a line"])
    (both b h)

  let (b, h) ← fresh tmp "edit"
  IO.FS.writeFile (b / "d1.ndjson") (record "A" 1 ++ record "B" 1 ++ record "C" 1)
  IO.FS.writeFile (h / "d1.ndjson") (record "A" 1 ++ record "B" 1 "corrected" ++ record "C" 1)
  discard <| run "an edited line fails at its line" 1
    (starts [s!"::error file={h}/d1.ndjson,line=2::line 2 of the merge-base version differs from this file"])
    (both b h)

  let (b, h) ← fresh tmp "delete"
  IO.FS.writeFile (b / "d1.ndjson") (record "A" 1 ++ record "B" 1 ++ record "C" 1)
  IO.FS.writeFile (h / "d1.ndjson") (record "A" 1 ++ record "C" 1)
  discard <| run "a deleted line fails at its line" 1
    (starts [s!"::error file={h}/d1.ndjson,line=2::"]) (both b h)

  let (b, h) ← fresh tmp "delfile"
  IO.FS.writeFile (b / "d1.ndjson") (record "A" 1)
  IO.FS.writeFile (b / "d2.ndjson") (record "B" 1)
  IO.FS.writeFile (h / "d1.ndjson") (record "A" 1)
  discard <| run "a deleted file fails" 1
    (starts [s!"::error file={h}/d2.ndjson,line=1::", "the file was deleted"]) (both b h)

  let (_, h) ← fresh tmp "dup"
  IO.FS.writeFile (h / "d1.ndjson")
    (record "A" 1 ++ record "B" 1 "first" ++ record "C" 1 ++ record "B" 1 "second")
  discard <| run "a union-produced duplicate fails at the second record" 1
    (starts [s!"::error file={h}/d1.ndjson,line=4::a second record for task \"B\", role \"builder\", attempt 1; the first is at {h}/d1.ndjson:2"])
    (head h)

  let (_, h) ← fresh tmp "dupfiles"
  IO.FS.writeFile (h / "d1.ndjson") (record "A" 1)
  IO.FS.writeFile (h / "d2.ndjson") (record "A" 1 "again")
  discard <| run "a duplicate across two files fails" 1
    (starts [s!"::error file={h}/d2.ndjson,line=1::a second record"]) (head h)

  let (_, h) ← fresh tmp "samerole"
  IO.FS.writeFile (h / "d1.ndjson") (record "A" 1 ++ record "A" 2 ++
    (record "A" 1).replace "\"builder\"" "\"verifier\"" ++ record "B" 1)
  discard <| run "the key is task, role and attempt" 0
    (starts ["run log OK: 1 file(s), 4 record(s)"]) (head h)

  let (_, h) ← fresh tmp "json"
  IO.FS.writeFile (h / "d1.ndjson") (record "A" 1 ++ "{\"task\":\"B\",\"role\":\"builder\",\n")
  discard <| run "invalid JSON fails at its line" 1
    (starts [s!"::error file={h}/d1.ndjson,line=2::the line is not valid JSON"]) (head h)

  let (_, h) ← fresh tmp "notobj"
  IO.FS.writeFile (h / "d1.ndjson") "[\"task\",\"A\"]\n"
  discard <| run "a JSON value that is not an object fails" 1
    (holds ["line=1::the line is not a JSON object"]) (head h)

  let (_, h) ← fresh tmp "blank"
  IO.FS.writeFile (h / "d1.ndjson") (record "A" 1 ++ "\n" ++ record "B" 1)
  discard <| run "a blank line fails" 1 (holds ["line=2::the line is not valid JSON"]) (head h)

  let (_, h) ← fresh tmp "missing"
  IO.FS.writeFile (h / "d1.ndjson") ((record "A" 1).replace "\"wall_min\":2," "")
  discard <| run "a missing field fails" 1 (holds ["line=1::field \"wall_min\" is missing"]) (head h)

  let (_, h) ← fresh tmp "type"
  IO.FS.writeFile (h / "d1.ndjson") (
    (record "A" 1).replace "\"attempt\":1" "\"attempt\":\"1\"" ++
    (record "B" 1).replace "\"lint_hits\":[]" "\"lint_hits\":[1]" ++
    (record "C" 1).replace "\"tokens\":null" "\"tokens\":-3" ++
    (record "D" 1).replace "\"note\":\"\"" "\"note\":7")
  discard <| run "a wrong type fails (attempt)" 1
    (holds ["line=1::field \"attempt\" must be a natural number"]) (head h)
  discard <| run "a wrong type fails (lint_hits)" 1
    (holds ["line=2::field \"lint_hits\" must be an array of strings"]) (head h)
  discard <| run "a wrong type fails (tokens)" 1
    (holds ["line=3::field \"tokens\" must be a natural number or null"]) (head h)
  discard <| run "a wrong type fails (note)" 1
    (holds ["line=4::field \"note\" must be a string"]) (head h)

  let (_, h) ← fresh tmp "outcome"
  IO.FS.writeFile (h / "d1.ndjson") ((record "A" 1).replace "\"in-review\"" "\"done\"")
  discard <| run "an unknown outcome fails" 1
    (holds ["line=1::field \"outcome\" is \"done\", not one of"]) (head h)

  let (_, h) ← fresh tmp "optional"
  IO.FS.writeFile (h / "d1.ndjson")
    (((record "A" 1).replace ",\"note\":\"\"" "").replace "\"tokens\":null" "\"tokens\":120000")
  discard <| run "note is optional and tokens may be a number" 0 (starts ["run log OK"]) (head h)

  let (b, h) ← fresh tmp "newfile"
  IO.FS.writeFile (b / "d1.ndjson") (record "A" 1)
  IO.FS.writeFile (h / "d1.ndjson") (record "A" 1)
  IO.FS.writeFile (h / "d2.ndjson") (record "B" 1 ++ record "C" 1)
  discard <| run "a new day file fails" 1
    (starts [s!"::error file={h}/d2.ndjson,line=1::a new day file. Each attempt's record goes in its own file"])
    (both b h)

  let (b, h) ← fresh tmp "order"
  IO.FS.writeFile (b / "d1.ndjson") (record "A" 1 ++ record "B" 1 ++ record "C" 1)
  IO.FS.writeFile (h / "d1.ndjson") (record "C" 1 ++ record "A" 1 ++ record "B" 1)
  discard <| run "a reordered day file fails" 1
    (starts [s!"::error file={h}/d1.ndjson,line=1::line 1 of the merge-base version differs"])
    (both b h)

  let (b, h) ← fresh tmp "nonl"
  IO.FS.writeFile (b / "d1.ndjson") ((record "A" 1).replace "\n" "")
  IO.FS.writeFile (h / "d1.ndjson") ((record "A" 1).replace "\n" "")
  discard <| run "a last line without a newline is a line" 0
    (starts ["run log OK: 1 file(s), 1 record(s)"]) (both b h)

  let (_, h) ← fresh tmp "other"
  IO.FS.writeFile (h / "d1.ndjson") (record "A" 1)
  IO.FS.writeFile (h / "README.md") "not json\n"
  discard <| run "README.md is not read" 0 (starts ["run log OK: 1 file(s), 1 record(s)"]) (head h)
  IO.FS.createDir (h / "sub")
  IO.FS.writeFile (h / "sub" / "x.ndjson") "not json\n"
  discard <| run "a day file in a folder does not belong" 1
    (starts [s!"::error file={h}/sub/x.ndjson,line=1::does not belong in a run-log folder"]) (head h)

  let (_, h) ← fresh tmp "hidden"
  IO.FS.writeFile (h / ".ndjson") "not json\n"
  discard <| run "a name ending in .ndjson is read, dot or not" 1
    (holds [s!"file={h}/.ndjson,line=1::the line is not valid JSON"]) (head h)

  let (_, h) ← fresh tmp "linkdir"
  IO.FS.writeFile (h / "d1.ndjson") (record "A" 1)
  symlink h (tmp / "linkdir" / "runs")
  discard <| run "a symlinked directory is refused" 1
    (starts ["::error::run-log directory ", " is missing, or is not a plain directory"])
    (head (tmp / "linkdir" / "runs"))

  let (_, h) ← fresh tmp "symlink"
  IO.FS.writeFile (tmp / "symlink" / "outside") "secret\n"
  symlink (tmp / "symlink" / "outside") (h / "d1.ndjson")
  let out ← run "a symlink is refused, not read" 1 (holds ["line=1::not a regular file"]) (head h)
  expect "a symlink is refused, not read: its target is not printed" (!Workspace.has out "secret")
    s!"the symlink's target was printed: {out}"

  let (_, h) ← fresh tmp "utf8"
  IO.FS.writeBinFile (h / "d1.ndjson") (ByteArray.mk #[0xff, 0xfe, 0x0a])
  discard <| run "invalid UTF-8 fails" 1 (holds ["line=1::not valid UTF-8"]) (head h)

/-- The checks of the record files, one per attempt in a folder named by its date. -/
def recordFiles (ctx : Context) (tmp : FilePath) : CheckM Unit := do
  let run := expectRunlog ctx tmp
  let both (b h : FilePath) : Array String := #["--base", b.toString, "--head", h.toString]
  let head (h : FilePath) : Array String := #["--head", h.toString]
  let day := "2026-11-10"

  let (b, h) ← fresh tmp "files"
  IO.FS.writeFile (b / "d1.ndjson") (record "A" 1)
  put b day "B" 1
  IO.FS.writeFile (h / "d1.ndjson") (record "A" 1)
  put h day "B" 1
  put h day "C" 1
  put h "2026-11-11" "B" 2
  IO.FS.writeFile (h / "README.md") "not json\n"
  discard <| run "record files pass next to a day file" 0
    (starts ["run log OK: 4 file(s), 4 record(s)",
      "every day file matches the merge base and every record file is kept (2 file(s) compared)"])
    (both b h)
  IO.FS.writeFile (h / "2026-11-11" / "A-red-team-1.json")
    ((record "A" 1).replace "\"builder\"" "\"red-team\"")
  discard <| run "the role is part of the name" 0 (starts ["run log OK: 5 file(s), 5 record(s)"])
    (both b h)

  let (_, h) ← fresh tmp "nonl1"
  IO.FS.createDirAll (h / day)
  IO.FS.writeFile (h / day / "A-builder-1.json") ((record "A" 1).replace "\n" "")
  discard <| run "a record file without a final newline passes" 0
    (starts ["run log OK: 1 file(s), 1 record(s)"]) (head h)

  let (_, h) ← fresh tmp "twolines"
  IO.FS.createDirAll (h / day)
  IO.FS.writeFile (h / day / "A-builder-1.json") (record "A" 1 ++ record "A" 1)
  discard <| run "a record file with two lines fails" 1
    (starts [s!"::error file={h}/{day}/A-builder-1.json,line=1::a record file holds one record on one line"])
    (head h)

  let (_, h) ← fresh tmp "emptyfile"
  IO.FS.createDirAll (h / day)
  IO.FS.writeFile (h / day / "A-builder-1.json") ""
  discard <| run "an empty record file fails" 1
    (starts [s!"::error file={h}/{day}/A-builder-1.json,line=1::a record file holds one record on one line"])
    (head h)

  let (_, h) ← fresh tmp "blankafter"
  IO.FS.createDirAll (h / day)
  IO.FS.writeFile (h / day / "A-builder-1.json") (record "A" 1 ++ "\n")
  discard <| run "a blank line after the record fails" 1
    (holds ["line=1::a record file holds one record on one line"]) (head h)

  let (_, h) ← fresh tmp "badjson"
  IO.FS.createDirAll (h / day)
  IO.FS.writeFile (h / day / "A-builder-1.json") "{\"task\":\"A\",\n"
  discard <| run "a record file that is not JSON fails" 1
    (starts [s!"::error file={h}/{day}/A-builder-1.json,line=1::the line is not valid JSON"])
    (head h)

  let (_, h) ← fresh tmp "badname"
  IO.FS.createDirAll (h / day)
  IO.FS.writeFile (h / day / "A-builder-2.json") (record "A" 1)
  discard <| run "a file not named by its record's key fails" 1
    (starts [s!"::error file={h}/{day}/A-builder-2.json,line=1::the file must be named \"A-builder-1.json\", from its record's task, role and attempt"])
    (head h)

  let (_, h) ← fresh tmp "unsafe"
  IO.FS.createDirAll (h / day)
  IO.FS.writeFile (h / day / "a b-builder-1.json") (record "a b" 1)
  discard <| run "a task with a blank fails" 1
    (holds [s!"file={h}/{day}/a b-builder-1.json,line=1::task \"a b\" must start with a letter or a digit"])
    (head h)
  discard <| run "unsafe names are refused one by one" 1 (starts ["1 run-log problem"]) (head h)
  IO.FS.writeFile (h / day / ".x-builder-1.json") (record ".x" 1)
  discard <| run "a task that starts with a dot fails" 1
    (holds [s!"file={h}/{day}/.x-builder-1.json,line=1::task \".x\" must start"]) (head h)
  IO.FS.writeFile (h / day / "P1-builder-1.json") (record "P1/2" 1)
  discard <| run "a task with a slash fails" 1
    (holds [s!"file={h}/{day}/P1-builder-1.json,line=1::task \"P1/2\" must start"]) (head h)
  IO.FS.writeFile (h / day / "B--1.json") ((record "B" 1).replace "\"builder\"" "\"\"")
  discard <| run "an empty role fails" 1
    (holds [s!"file={h}/{day}/B--1.json,line=1::role \"\" must not be empty"]) (head h)

  let (_, h) ← fresh tmp "notdate"
  IO.FS.createDirAll (h / "notes")
  IO.FS.writeFile (h / "notes" / "A-builder-1.json") (record "A" 1)
  discard <| run "a record file outside a date folder fails" 1
    (starts [s!"::error file={h}/notes/A-builder-1.json,line=1::a record file must be in a folder named by its date"])
    (head h)

  let (_, h) ← fresh tmp "stray"
  IO.FS.writeFile (h / "d1.ndjson") (record "A" 1)
  IO.FS.writeFile (h / "notes.txt") "x\n"
  discard <| run "a stray file fails" 1
    (starts [s!"::error file={h}/notes.txt,line=1::does not belong in the run log"]) (head h)
  IO.FS.removeFile (h / "notes.txt")
  IO.FS.createDirAll (h / day / "sub")
  discard <| run "a folder in a day folder fails" 1
    (starts [s!"::error file={h}/{day}/sub,line=1::does not belong in a run-log folder"]) (head h)
  IO.FS.removeDir (h / day / "sub")
  IO.FS.writeFile (h / day / ".hidden") "x\n"
  discard <| run "a stray file in a day folder fails" 1
    (starts [s!"::error file={h}/{day}/.hidden,line=1::does not belong in a run-log folder"]) (head h)

  let (_, h) ← fresh tmp "readmedir"
  IO.FS.createDir (h / "README.md")
  IO.FS.writeFile (h / "README.md" / "A-builder-1.json") (record "A" 1)
  discard <| run "a README.md that is a folder is not skipped" 1
    (starts [s!"::error file={h}/README.md/A-builder-1.json,line=1::a record file must be in a folder named by its date"])
    (head h)

  let (_, h) ← fresh tmp "readmelink"
  symlink "/dev/null" (h / "README.md")
  discard <| run "a README.md that is a symlink fails" 1
    (starts [s!"::error file={h}/README.md,line=1::does not belong in the run log"]) (head h)

  let (_, h) ← fresh tmp "jsondir"
  IO.FS.createDirAll (h / day / "A-builder-1.json")
  discard <| run "a folder named like a record file fails" 1
    (starts [s!"::error file={h}/{day}/A-builder-1.json,line=1::not a regular file"]) (head h)

  let (_, h) ← fresh tmp "symlinkrec"
  IO.FS.writeFile (tmp / "symlinkrec" / "outside") "secret\n"
  IO.FS.createDirAll (h / day)
  symlink (tmp / "symlinkrec" / "outside") (h / day / "A-builder-1.json")
  let out ← run "a symlinked record file is refused, not read" 1
    (starts [s!"::error file={h}/{day}/A-builder-1.json,line=1::not a regular file"]) (head h)
  expect "a symlinked record file is refused, not read: its target is not printed"
    (!Workspace.has out "secret") s!"the symlinked record file's target was printed: {out}"

  let (_, h) ← fresh tmp "symlinkfolder"
  IO.FS.createDirAll (tmp / "symlinkfolder" / "real")
  IO.FS.writeFile (tmp / "symlinkfolder" / "real" / "A-builder-1.json") (record "A" 1)
  symlink (tmp / "symlinkfolder" / "real") (h / day)
  discard <| run "a symlinked day folder is refused, not read" 1
    (starts [s!"::error file={h}/{day},line=1::does not belong in the run log"]) (head h)

  let (_, h) ← fresh tmp "dupdays"
  put h day "A" 1 "first"
  put h "2026-11-11" "A" 1 "second"
  discard <| run "one attempt on two days fails" 1
    (starts [s!"::error file={h}/2026-11-11/A-builder-1.json,line=1::a second record for task \"A\", role \"builder\", attempt 1; the first is at {h}/{day}/A-builder-1.json:1"])
    (head h)

  let (_, h) ← fresh tmp "duplegacy"
  IO.FS.writeFile (h / "d1.ndjson") (record "A" 1)
  put h day "A" 1 "again"
  discard <| run "one attempt in a day file and a record file fails" 1
    (starts [s!"::error file={h}/{day}/A-builder-1.json,line=1::a second record for task \"A\", role \"builder\", attempt 1; the first is at {h}/d1.ndjson:1"])
    (head h)

  let (b, h) ← fresh tmp "changed"
  put b day "A" 1 "first"
  put h day "A" 1 "second"
  discard <| run "a changed base record file fails" 1
    (starts [s!"::error file={h}/{day}/A-builder-1.json,line=1::this record file is on the base branch and was changed. A record file never changes"])
    (both b h)

  let (b, h) ← fresh tmp "deleted"
  put b day "A" 1
  put b day "B" 1
  put h day "B" 1
  discard <| run "a deleted base record file fails" 1
    (starts [s!"::error file={h}/{day}/A-builder-1.json,line=1::this record file is on the base branch and was deleted"])
    (both b h)

  let (b, h) ← fresh tmp "moved"
  put b day "A" 1
  put h "2026-11-11" "A" 1
  discard <| run "a base record file moved to another day fails" 1
    (starts [s!"::error file={h}/{day}/A-builder-1.json,line=1::this record file is on the base branch and was deleted"])
    (both b h)

  let (b, h) ← fresh tmp "basesymlink"
  IO.FS.createDirAll (b / day)
  symlink "/dev/null" (b / day / "A-builder-1.json")
  put h day "A" 1
  discard <| run "a merge-base record file that cannot be read fails" 1
    (starts [s!"::error file={h}/{day}/A-builder-1.json,line=1::the merge-base copy: not a regular file"])
    (both b h)

/-- The script's `$evil`: JSON escapes of a newline, a workflow command, an escape sequence, a bidi
override, an encoded newline, a comma and four invisible characters, written into the JSON as text. -/
def evil : String :=
  "x\\n::warning::injected\\u001b[2J\\u202e%0A,y\\u200b\\u200d\\u00ad\\u2800"

/-- Hostile strings in a record, in file and folder names and in an I/O error. -/
def hostile (ctx : Context) (tmp : FilePath) : CheckM Unit := do
  let run := expectRunlog ctx tmp
  let head (h : FilePath) : Array String := #["--head", h.toString]
  let noControl (name out : String) : CheckM Unit :=
    expect name (!out.toList.any rawControl) s!"a raw control character in the output: {out}"

  let (_, h) ← fresh tmp "hostile"
  IO.FS.writeFile (h / "a,b::c.ndjson") (record evil 1 ++ record evil 1 "again")
  let out ← run "a hostile string prints safely" 1
    (starts ["::error file=", "a%2Cb%3A%3Ac.ndjson,line=2::a second record for task \"x\\u{000A}::warning::injected\\u{001B}[2J\\u{202E}%250A,y\\u{200B}\\u{200D}\\u{00AD}\\u{2800}\""])
    (head h)
  noControl "hostile: no raw control character in the output" out
  onlyAnnotations "hostile: every line is an annotation or the summary" out
  noRaw "hostile: no raw bidi override U+202E in the output" "bidi override U+202E" out "‮"
  noRaw "hostile: no raw zero-width space U+200B in the output" "zero-width space U+200B" out "​"
  noRaw "hostile: no raw zero-width joiner U+200D in the output" "zero-width joiner U+200D" out "‍"
  noRaw "hostile: no raw soft hyphen U+00AD in the output" "soft hyphen U+00AD" out "­"
  noRaw "hostile: no raw braille blank U+2800 in the output" "braille blank U+2800" out "⠀"

  let (_, h) ← fresh tmp "hostilerec"
  let folder := "d\n::warning::injected‮"
  IO.FS.createDirAll (h / "2026-11-10")
  IO.FS.createDirAll (h / folder)
  IO.FS.writeFile (h / "2026-11-10" / "x\n::warning::injected‮,a:b.json") (record evil 1)
  IO.FS.writeFile (h / folder / "A-builder-1.json") (record "A" 1)
  discard <| run "a hostile record file prints safely" 1
    (starts ["::error file=", "/2026-11-10/x\\u{000A}%3A%3Awarning%3A%3Ainjected\\u{202E}%2Ca%3Ab.json,line=1::task \"x\\u{000A}::warning::injected\\u{001B}[2J\\u{202E}%250A,y"])
    (head h)
  let out ← run "a hostile folder name prints safely" 1
    (starts ["::error file=", "/d\\u{000A}%3A%3Awarning%3A%3Ainjected\\u{202E}/A-builder-1.json,line=1::a record file must be in a folder named by its date"])
    (head h)
  noControl "hostilerec: no raw control character in the output" out
  onlyAnnotations "hostilerec: every line is an annotation or the summary" out
  noRaw "hostilerec: no raw bidi override U+202E in the output" "bidi override U+202E" out "‮"

  -- A file name with a newline, a workflow command and a byte that is not UTF-8. Lean reads the
  -- name back with U+FFFD for that byte, so reading the file throws an I/O error that names the
  -- path. The error must be one `::error::` line, through `oneLine`, not printed raw.
  let (_, h) ← fresh tmp "ioerror"
  IO.FS.writeFile (tmp / "ioerror" / "plain") (record "A" 1)
  xargsRaw #["mv", "--"] [(tmp / "ioerror" / "plain").toString.toUTF8, ioerrorFile tmp]
  let out ← run "an I/O error prints safely" 1
    (starts ["::error::the run-log check stopped on an I/O error: ",
      "/z\\u{000A}::warning::injected\\u{FFFD}.ndjson"] (stop := true))
    (head h)
  expect "ioerror: every line is an annotation" ((lines out).all (·.startsWith "::error::"))
    s!"a line that is not an annotation: {out}"
  noRaw "ioerror: no raw U+FFFD in the output" "U+FFFD" out "�"

def pilotEvidence (ctx : Context) (tmp : FilePath) : CheckM Unit := do
  let (b, h) ← fresh tmp "pilot"
  let changes := tmp / "changes"
  let check := expectRunlog ctx tmp
  let flags := #["--changes", changes.toString, "--base", b.toString, "--head", h.toString]
  IO.FS.writeFile changes "run/Main.lean\n"
  discard <| check "ordinary CLI" 0 (holds ["run log OK"]) flags
  let closeout := #["--expect-pilot", "P3-013", "1", "--head", h.toString]
  discard <| check "no plugin and no attempt" 1 (holds ["consecutive"]) closeout
  IO.FS.writeFile changes "reports/phase-3-pilot.md\n"
  discard <| check "incomplete pilot report" 1 (holds ["missing P3-013"]) flags
  let day := "2026-12-12"
  IO.FS.createDirAll (h / day)
  IO.FS.createDirAll (b / day)
  for (task, path) in [("P3-013", "Plugins/GoImport.lean"), ("P3-014", "accepted/GhaUses.json"),
      ("P3-015", "Plugins/GoEnv.lean")] do
    IO.FS.writeFile changes s!"examples/acme/{path}\n"
    let missing := holds [s!"missing new {task}"]
    discard <| check s!"missing {task}" 1 missing flags
    let file := s!"{task}-builder-1.json"
    let write := IO.FS.writeFile (h / day / file)
    let measured := (record task 1).replace "null" "500"
    write (record task 1)
    discard <| check s!"unmetered {task}" 1 (holds ["positive pilot token"]) flags
    write measured
    discard <| check s!"no gates {task}" 1 (holds ["accept_gates"]) flags
    let attempt := measured.replace "500" "500,\"accept_gates\":[7]"
    write (attempt.replace "[7]" "[7,2]")
    discard <| check s!"extra gate {task}" 1 (holds ["accept_gates"]) flags
    write (attempt.replace "[7]" "[8]")
    discard <| check s!"bad gate {task}" 1 (holds ["accept_gates"]) flags
    write (attempt.replace "in-review" "stuck")
    discard <| check s!"measured {task}" 0 (holds ["run log OK"]) flags
    IO.FS.writeFile (b / day / file) (attempt.replace "in-review" "stuck")
    discard <| check s!"stale {task}" 1 missing flags
  IO.FS.writeFile changes "reports/phase-3-pilot.md\n"
  discard <| check "report with three attempts" 0 (holds ["run log OK"]) flags
  discard <| check "stuck without plugin" 0 (holds ["run log OK"]) closeout
  let two := #["--expect-pilot", "P3-013", "2", "--head", h.toString]
  discard <| check "missing second attempt" 1 (holds ["consecutive"]) two
  let write := IO.FS.writeFile (h / day / "P3-013-builder-2.json")
  let counter := ((record "P3-013" 2).replace "in-review" "counterexample").replace
    "null" "null,\"accept_gates\":[7]"
  write counter
  discard <| check "unmetered counterexample" 1 (holds ["positive pilot token"]) two
  write (counter.replace "null" "125")
  discard <| check "counterexample without plugin" 0 (holds ["run log OK"]) two
  IO.FS.removeFile (h / day / "P3-013-builder-1.json")
  discard <| check "missing first attempt" 1 (holds ["consecutive"]) closeout
  IO.FS.removeFile (h / day / "P3-013-builder-2.json")
  IO.FS.writeFile (h / day / "P3-013-reviewer-1.json")
    ((record "P3-013" 1).replace "builder" "reviewer")
  discard <| check "a reviewer is not an author" 1 (holds ["consecutive"]) closeout

/-- The command line: a missing or unknown argument, and a missing directory. -/
def args (ctx : Context) (tmp : FilePath) : CheckM Unit := do
  let run := expectRunlog ctx tmp
  let (b, h) ← fresh tmp "args"
  discard <| run "--head is required" 2 (holds ["runlog needs --head"]) #["--base", b.toString]
  discard <| run "an unknown argument is refused" 2 (holds ["unknown or incomplete argument"])
    #["--head", h.toString, "--bogus"]
  let out ← run "an unknown argument prints safely" 2
    (starts ["unknown or incomplete argument \"--x\\u{000A}::warning::injected\\u{200B}\""] (stop := true))
    #["--head", h.toString, "--x\n::warning::injected​"]
  expect "args: no line starts a workflow command" (!(lines out).any startsCommand)
    s!"a line starts a workflow command: {out}"
  noRaw "args: no raw zero-width space U+200B in the output" "zero-width space U+200B" out "​"
  discard <| run "a missing directory fails" 1 (starts ["::error::run-log directory ", " is missing"])
    #["--head", (tmp / "nope").toString]
  discard <| run "a missing base directory fails" 1
    (starts ["::error::run-log directory ", " is missing"])
    #["--base", (tmp / "nope").toString, "--head", h.toString]
  let out ← run "a missing directory's name prints safely" 1
    (starts ["::error::run-log directory \"nope\\u{000A}::warning::injected\\u{200B}\" is missing"])
    #["--head", "nope\n::warning::injected​"]
  noRaw "missingdir: no raw zero-width space U+200B in the output" "zero-width space U+200B" out "​"

/-- The script's `lockexpect`: with no `models.lock`, `mitos-gate lock-models --workspace ws` and
`mode` exits 1 with one line, which is the gate's one workflow command and matches `pat`, and
writes no `models.lock`. Returns the output. -/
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
a newline and a workflow command in its name. -/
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

/-- Git in the scratch repository `repo` with the flags of `Workspace.git`; the caller reads the
exit code. -/
def gitOut (repo : FilePath) (args : Array String) : IO IO.Process.Output :=
  Workspace.runProc "git" (#["-C", repo.toString, "-c", "user.name=mitos-test",
    "-c", "user.email=mitos-test@example.invalid", "-c", "commit.gpgsign=false",
    "-c", "core.hooksPath=/dev/null", "-c", "init.defaultBranch=main"] ++ args)
    (timeoutMs := some childMs)

/-- The repository's `.gitattributes` files, where they exist, copied into `repo`. -/
def copyAttributes (root repo : FilePath) : IO Unit := do
  for rel in [".gitattributes", "ops/.gitattributes", "ops/runs/.gitattributes"] do
    let src := root / rel
    if (← src.pathExists) && !(← src.isDir) then
      IO.FS.writeBinFile (repo / rel) (← IO.FS.readBinFile src)

/-- The script's `snap`: `ops/runs` of `rev` in a fresh `tmp/name`, through Git's `archive` and `tar`. -/
def snap (repo tmp : FilePath) (name rev : String) : IO Unit := do
  let dir := tmp / name
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  let tar := tmp / s!"{name}.tar"
  discard <| Workspace.git repo #["archive", "--format=tar", "-o", tar.toString, rev, "ops/runs"]
  Workspace.runOk "tar" #["-x", "-f", tar.toString, "-C", dir.toString]
  IO.FS.removeFile tar

/-- The script's `gate`: `snap` `base` and `head` as `tmp/name-base` and `tmp/name-head`, then run
`mitos-gate runlog` on their `ops/runs`. -/
def replayGate (ctx : Context) (repo tmp : FilePath) (name base head : String) : IO String := do
  snap repo tmp s!"{name}-base" base
  snap repo tmp s!"{name}-head" head
  let (_, out) ← gate ctx tmp #["runlog", "--base", s!"{tmp}/{name}-base/ops/runs",
    "--head", s!"{tmp}/{name}-head/ops/runs"]
  return out

/-- The script's `verbatim_patch_id_against_main`: `git patch-id --verbatim` of the diff from the
merge base of `main` and `rev` to `rev`, with no attributes file. -/
def patchId (repo : FilePath) (rev : String) : IO String := do
  let mb ← Workspace.git repo #["merge-base", "main", rev]
  let d ← gitOut repo #["-c", "core.attributesFile=/dev/null", "diff", "--no-color", "--no-ext-diff",
    "--no-textconv", "--no-renames", "--full-index", "--src-prefix=a/", "--dst-prefix=b/", mb, rev]
  unless d.exitCode == 0 do throw <| IO.userError s!"git diff failed (exit {d.exitCode}): {d.stderr}"
  let p ← MitosGate.runOutput "git" #["patch-id", "--verbatim"] (some repo) (some d.stdout)
  unless p.exitCode == 0 do
    throw <| IO.userError s!"git patch-id failed (exit {p.exitCode}): {p.stderr}"
  return (p.stdout.splitOn " ").headD ""

/-- An edit to a day file, rebased over an append to it. -/
def replayDayFile (ctx : Context) (tmp : FilePath) : CheckM Unit := do
  let repo := tmp / "replay"
  IO.FS.createDirAll (repo / "ops" / "runs")
  copyAttributes ctx.root repo
  let g (args : Array String) : IO Unit := discard <| Workspace.git repo args
  let d1 := repo / "ops" / "runs" / "d1.ndjson"
  g #["init", "-q", "-b", "main"]
  IO.FS.writeFile d1 (record "A" 1 ++ record "B" 1 "wrong")
  g #["add", "-A"]
  g #["commit", "-qm", "base"]
  g #["checkout", "-qb", "pr"]
  IO.FS.writeFile d1 (record "A" 1 ++ record "B" 1 "corrected")
  g #["commit", "-qam", "pr: correct B in place"]
  g #["checkout", "-q", "main"]
  IO.FS.writeFile d1 ((← IO.FS.readFile d1) ++ record "C" 1)
  g #["commit", "-qam", "main: append C"]
  snap repo tmp "pr-base" (← Workspace.git repo #["merge-base", "main", "pr"])
  snap repo tmp "pr-head" "pr"
  discard <| expectRunlog ctx tmp "replay: the PR's edit fails equality" 1
    (starts [s!"::error file={tmp}/pr-head/ops/runs/d1.ndjson,line=2::line 2 of the merge-base version differs"])
    #["--base", s!"{tmp}/pr-base/ops/runs", "--head", s!"{tmp}/pr-head/ops/runs"]
  g #["checkout", "-q", "pr"]
  let r ← gitOut repo #["rebase", "-q", "main"]
  let name := "replay: an edit rebased over an append stops on a conflict"
  if r.exitCode == 0 then expect name false s!"the rebase succeeded: {r.stdout}{r.stderr}"
  else
    let st ← gitOut repo #["status", "--porcelain"]
    expect name ((lines st.stdout).contains "UU ops/runs/d1.ndjson")
      s!"no conflict in the day file: {st.stdout}"
  discard <| gitOut repo #["rebase", "--abort"]

/-- Record files, one per attempt, rebased as a PR branch is rebased onto `main` (`checkout
--detach`, then `rebase` onto `main`), with the repository's `.gitattributes`. -/
def replayFiles (ctx : Context) (tmp : FilePath) : CheckM Unit := do
  let repo := tmp / "replay-files"
  let runs := repo / "ops" / "runs"
  IO.FS.createDirAll runs
  IO.FS.createDirAll (repo / "src")
  copyAttributes ctx.root repo
  let g (args : Array String) : IO Unit := discard <| Workspace.git repo args
  g #["init", "-q", "-b", "main"]
  IO.FS.writeFile (repo / "src" / "a.txt") "one\ntwo\nthree\n"
  IO.FS.writeFile (runs / "2026-11-09.ndjson") (record "M" 1)
  put runs "2026-11-09" "N" 1
  g #["add", "-A"]
  g #["commit", "-qm", "base"]

  g #["checkout", "-qb", "pr"]
  IO.FS.writeFile (repo / "src" / "a.txt") "one\ntwo\nthree\nfour\n"
  put runs "2026-11-10" "X" 1 "first"
  g #["add", "-A"]
  g #["commit", "-qm", "pr: a change and its record"]
  put runs "2026-11-10" "X" 1 "corrected"
  g #["commit", "-qam", "pr: correct its own record"]
  let before ← patchId repo "pr"
  g #["checkout", "-q", "main"]
  put runs "2026-11-10" "Y" 1
  put runs "2026-11-10" "Z" 3
  put runs "2026-11-11" "W" 1
  g #["add", "-A"]
  g #["commit", "-qm", "main: three records"]
  g #["checkout", "-q", "--detach", "pr"]
  let r ← gitOut repo #["rebase", "-q", "main"]
  let idName := "files replay: the change id is kept over the rebase"
  let oneName := "files replay: one file holds the corrected record"
  let passName := "files replay: the rebased PR passes"
  if r.exitCode != 0 then
    for n in [idName, oneName, passName] do
      expect n false s!"the rebase stopped: {r.stdout}{r.stderr}"
    g #["rebase", "--abort"]
  else
    let after ← patchId repo "HEAD"
    expect idName (before == after && !before.isEmpty) s!"the change id changed, {before} -> {after}"
    let names ← Workspace.git repo #["ls-tree", "-r", "--name-only", "HEAD", "ops/runs"]
    let n := ((lines names).filter (·.endsWith "/X-builder-1.json")).length
    let shown ← gitOut repo #["show", "HEAD:ops/runs/2026-11-10/X-builder-1.json"]
    expect oneName (n == 1 && shown.exitCode == 0 && Workspace.has shown.stdout "\"note\":\"corrected\"")
      s!"{n} file(s) for X, or not the corrected one: {shown.stdout}"
    let out ← replayGate ctx repo tmp "rf" "main" "HEAD"
    expect passName
      ((starts ["run log OK: 6 file(s), 6 record(s)", "kept (5 file(s) compared)"]).matches out)
      s!"the rebased PR does not pass: {out}"

  g #["checkout", "-q", "-B", "same", "main"]
  put runs "2026-11-11" "V" 1 "from-pr"
  g #["add", "-A"]
  g #["commit", "-qm", "same: V"]
  g #["checkout", "-q", "main"]
  put runs "2026-11-11" "V" 1 "from-main"
  g #["add", "-A"]
  g #["commit", "-qm", "main: V"]
  g #["checkout", "-q", "--detach", "same"]
  let r ← gitOut repo #["rebase", "-q", "main"]
  let name := "same-day replay: the rebase stops on an add/add conflict"
  if r.exitCode == 0 then expect name false "the rebase succeeded"
  else
    let st ← gitOut repo #["status", "--porcelain"]
    expect name ((lines st.stdout).contains "AA ops/runs/2026-11-11/V-builder-1.json")
      s!"no add/add conflict: {st.stdout}"
  discard <| gitOut repo #["rebase", "--abort"]

  g #["checkout", "-q", "-B", "other", "main~1"]
  put runs "2026-11-12" "V" 1 "from-other"
  g #["add", "-A"]
  g #["commit", "-qm", "other: V on another day"]
  g #["checkout", "-q", "--detach", "other"]
  let r ← gitOut repo #["rebase", "-q", "main"]
  let name := "other-day replay: the rebased PR fails on the duplicate key"
  if r.exitCode != 0 then
    expect name false s!"the rebase stopped: {r.stdout}{r.stderr}"
    g #["rebase", "--abort"]
  else
    let out ← replayGate ctx repo tmp "ro" "main" "HEAD"
    expect name
      ((starts [s!"::error file={tmp}/ro-head/ops/runs/2026-11-12/V-builder-1.json,line=1::a second record for task \"V\""]).matches out)
      s!"no duplicate-key error: {out}"

  g #["checkout", "-q", "-B", "ident", "main"]
  put runs "2026-11-12" "U" 1 "same"
  g #["add", "-A"]
  g #["commit", "-qm", "ident: U"]
  g #["checkout", "-q", "main"]
  put runs "2026-11-12" "U" 1 "same"
  g #["add", "-A"]
  g #["commit", "-qm", "main: U"]
  g #["checkout", "-q", "--detach", "ident"]
  let r ← gitOut repo #["rebase", "-q", "main"]
  let name := "identical replay: the commit is dropped, one file remains"
  if r.exitCode != 0 then expect name false s!"the rebase stopped: {r.stdout}{r.stderr}"
  else
    let headId ← Workspace.git repo #["rev-parse", "HEAD"]
    let mainId ← Workspace.git repo #["rev-parse", "main"]
    expect name (headId == mainId) s!"the commit was kept: HEAD {headId}, main {mainId}"

/-- Cases the script lacked. Each pins a one-line mutant of the check that every case of the script
left green: a mutant that makes an empty day file a blank line, prints a long task whole or without
its `...`, refuses `_` in a name, takes any characters for the digits of a date, drops an outcome,
skips the type of `model`, `iterations`, `errors_by_kind` or `escalations`, reads a top-level
`*.json` as a day file, reports the merge base's stray files, reports an unreadable day file twice,
or leaves a `%` of a name unescaped in an error. -/
def pins (ctx : Context) (tmp : FilePath) : CheckM Unit := do
  let run := expectRunlog ctx tmp
  let both (b h : FilePath) : Array String := #["--base", b.toString, "--head", h.toString]
  let head (h : FilePath) : Array String := #["--head", h.toString]

  let (_, h) ← fresh tmp "emptyday"
  IO.FS.writeFile (h / "d1.ndjson") ""
  discard <| run "an empty day file holds no record" 0
    (starts ["run log OK: 1 file(s), 0 record(s)"]) (head h)

  let (_, h) ← fresh tmp "longtask"
  let task := "a " ++ String.ofList (List.replicate 70 'x')
  IO.FS.createDirAll (h / "2026-11-10")
  IO.FS.writeFile (h / "2026-11-10" / s!"{task}-builder-1.json") (record task 1)
  discard <| run "a long task is cut at 60 characters in its message" 1
    (holds [s!"task \"{String.ofList (task.toList.take 60)}\"... must start with a letter or a digit"])
    (head h)

  let (_, h) ← fresh tmp "underscore"
  put h "2026-11-10" "a_b" 1
  discard <| run "a task with an underscore passes" 0
    (starts ["run log OK: 1 file(s), 1 record(s)"]) (head h)

  let (_, h) ← fresh tmp "notdigits"
  put h "2026-1x-10" "A" 1
  discard <| run "a record file in a folder shaped like a date but not of digits fails" 1
    (starts [s!"::error file={h}/2026-1x-10/A-builder-1.json,line=1::a record file must be in a folder named by its date"])
    (head h)

  let (_, h) ← fresh tmp "outcomes"
  IO.FS.writeFile (h / "d1.ndjson") (String.join
    (["in-review", "merged", "stuck", "counterexample", "abandoned"].map fun o =>
      (record o 1).replace "\"in-review\"" s!"\"{o}\""))
  discard <| run "each of the five outcomes passes" 0
    (starts ["run log OK: 1 file(s), 5 record(s)"]) (head h)

  let (_, h) ← fresh tmp "fields"
  IO.FS.writeFile (h / "d1.ndjson") (
    (record "A" 1).replace "\"model\":\"m\"" "\"model\":1" ++
    (record "B" 1).replace "\"iterations\":1" "\"iterations\":-1" ++
    (record "C" 1).replace "{\"unsolved_goals\":1}" "{\"unsolved_goals\":\"1\"}" ++
    (record "D" 1).replace "{\"unsolved_goals\":1}" "[1]" ++
    (record "E" 1).replace "\"escalations\":[\"hint\"]" "\"escalations\":[1]")
  discard <| run "a wrong type fails (model)" 1
    (holds ["line=1::field \"model\" must be a string"]) (head h)
  discard <| run "a wrong type fails (iterations)" 1
    (holds ["line=2::field \"iterations\" must be a natural number"]) (head h)
  discard <| run "a wrong type fails (a count of errors_by_kind)" 1
    (holds ["line=3::field \"errors_by_kind\" must be an object of natural numbers"]) (head h)
  discard <| run "a wrong type fails (errors_by_kind)" 1
    (holds ["line=4::field \"errors_by_kind\" must be an object of natural numbers"]) (head h)
  discard <| run "a wrong type fails (escalations)" 1
    (holds ["line=5::field \"escalations\" must be an array of strings"]) (head h)

  let (_, h) ← fresh tmp "toplevel"
  IO.FS.writeFile (h / "A-builder-1.json") (record "A" 1)
  discard <| run "a record file at the top of the run log fails" 1
    (starts [s!"::error file={h}/A-builder-1.json,line=1::does not belong in the run log"]) (head h)

  let (b, h) ← fresh tmp "basestray"
  IO.FS.writeFile (b / "d1.ndjson") (record "A" 1)
  IO.FS.writeFile (b / "notes.txt") "x\n"
  IO.FS.createDirAll (b / "2026-11-10")
  IO.FS.writeFile (b / "2026-11-10" / "notes.txt") "x\n"
  IO.FS.writeFile (h / "d1.ndjson") (record "A" 1)
  discard <| run "a stray file of the merge base is not a problem of the head" 0
    (starts ["run log OK: 1 file(s), 1 record(s)", "(1 file(s) compared)"]) (both b h)

  let (b, h) ← fresh tmp "badonbase"
  IO.FS.writeFile (b / "d1.ndjson") (record "A" 1)
  IO.FS.writeBinFile (h / "d1.ndjson") (ByteArray.mk #[0xff, 0x0a])
  discard <| run "an unreadable day file that is on the merge base is one problem" 1
    (starts ["1 run-log problem(s)"]) (both b h)

  discard <| run "a missing directory's name escapes %" 1
    (starts ["::error::run-log directory \"nope%250A\" is missing"]) #["--head", "nope%0A"]

  let (_, h) ← fresh tmp "ioerrorpct"
  IO.FS.writeFile (tmp / "ioerrorpct" / "plain") (record "A" 1)
  xargsRaw #["mv", "--"] [(tmp / "ioerrorpct" / "plain").toString.toUTF8, ioerrorPctFile tmp]
  discard <| run "an I/O error escapes %" 1
    (starts ["::error::the run-log check stopped on an I/O error: ", "/p%250A\\u{FFFD}.ndjson"]
      (stop := true))
    (head h)

  let ws := tmp / "lockmodels" / "percent"
  IO.FS.createDirAll (ws / "Models")
  IO.FS.writeBinFile (ws / "Models" / "x%0A.lean") (ByteArray.mk #[0xff])
  discard <| lockExpect ctx tmp "lock-models: an I/O error escapes %" ws
    (starts ["::error::lock-models stopped on an I/O error: ", "/Models/x%250A.lean"]) #[]

/-- Every case in one scratch directory. Lean cannot name the three files whose names are not UTF-8,
so `IO.FS.withTempDir` could not remove them: they are removed by their bytes first. -/
def run (ctx : Context) : CheckM Unit :=
  IO.FS.withTempDir fun tmp => do
    try
      pilotEvidence ctx tmp
      dayFiles ctx tmp
      recordFiles ctx tmp
      hostile ctx tmp
      args ctx tmp
      lockModels ctx tmp
      replayDayFile ctx tmp
      replayFiles ctx tmp
      pins ctx tmp
    finally
      xargsRaw #["rm", "-f", "--"] [ioerrorFile tmp, lockNameFile tmp, ioerrorPctFile tmp]

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.RunLog
