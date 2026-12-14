module

public import MitosGate.Util
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
`mitos-gate content-id` on the gate binary: the cases of the retired `gate/content-id-test.sh`, in
its order and under its names. The suite runs Git from Lean in three scratch repositories, as
`Workspace.git` does, and runs the binary in them, with the environment changes a case makes.

The script's checks that printed only on a failure (the graft hides the merge-base from plain
Git, and the config repository's PR changes 9 entries) are checks of their own here, named as the
script named them. A `config:` case's name says what `git patch-id --verbatim`, the old rule, gave
with that config: the same id, another one, or none; only the content id decides the case.

The shell references hash what Git prints as bytes, so a blob byte that is not UTF-8 reaches
`sha256sum` as the script's pipe gave it: `latin1` reads one byte as one character, and `bytes`
writes it back.
-/

namespace MitosGateTest.Suite.ContentId

open System (FilePath)
open Workspace (has chomp)

/-- How long one run of the binary may take. -/
def childMs : Nat := 60000

/-- `s` as bytes, one per character, for fixtures and references with bytes that are not UTF-8. -/
def bytes (s : String) : ByteArray :=
  s.foldl (fun b c => b.push c.toNat.toUInt8) .empty

/-- `b` read one byte to one character. -/
def latin1 (b : ByteArray) : String :=
  b.foldl (fun s x => s.push (Char.ofNat x.toNat)) ""

/-- Run `cmd` with `input`, or an empty pipe, on its standard input, and return its exit code and
its standard output as bytes. Standard error is dropped, as the script's `2>/dev/null` dropped it.
The write end of the pipe is closed when the block that holds it ends. -/
def runBin (cmd : String) (args : Array String) (env : Array (String × Option String) := #[])
    (input : Option ByteArray := none) : IO (UInt32 × ByteArray) := do
  MitosGate.flushParentStdoutBeforeChild
  let (child, out) ← do
    let (h, child) ← (← IO.Process.spawn
      { cmd, args, env, stdin := .piped, stdout := .piped, stderr := .null }).takeStdin
    let out ← IO.asTask child.stdout.readBinToEnd .dedicated
    if let some b := input then
      h.write b
      h.flush
    pure (child, out)
  let code ← child.wait
  let out ← IO.ofExcept (← IO.wait out)
  return (code, out)

/-- One run-log record, with no newline. -/
def recordLine (task : String) (attempt : Nat) : String :=
  "{\"task\":\"" ++ task ++ "\",\"role\":\"builder\",\"attempt\":" ++ toString attempt ++ "}"

/-- The script's `rec`: one run-log record on one line. -/
def record (task : String) (attempt : Nat) : String := recordLine task attempt ++ "\n"

/-- The script's `lean`: 19 definitions, a theorem whose proof is `line`, and 19 more. -/
def leanText (line : String) : String :=
  String.join ((List.range 19).map fun i => s!"def v{i + 1} : Nat := {i + 1}\n") ++
    "theorem t (h : True) : True := by\n" ++ line ++ "\n" ++
    String.join ((List.range 19).map fun i => s!"def v{i + 22} : Nat := {i + 22}\n")

/-- The script's `blk`: the six lines of one checks block. -/
def blk : String :=
  "  run lint\n  run build\n  run proofs\n  run axioms\n  run cheats\n  run lock\n"

/-- The script's `paranoid`: `run axioms` becomes `run axioms --paranoid`. -/
def paranoid (s : String) : String :=
  "\n".intercalate ((s.splitOn "\n").map fun l =>
    if l == "  run axioms" then "  run axioms --paranoid" else l)

/-- A shell function named `name` around `body`. -/
def fn (name body : String) : String := s!"{name}() " ++ "{\n" ++ body ++ "}\n"

/-- The id is 64 lowercase hex digits. -/
def isId (s : String) : Bool :=
  s.length == 64 && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

#guard isId (String.ofList (List.replicate 64 'a'))
#guard !isId (String.ofList (List.replicate 63 'a'))
#guard !isId (String.ofList (List.replicate 64 'A'))

/-- The script's `sed -n 's/^rest \([0-9a-f]*\) .*/\1/p'`: the hex digits of each `rest` line. -/
def restOf (err : String) : String :=
  let hex (c : Char) := c.isDigit || ('a' ≤ c && c ≤ 'f')
  let found := (err.splitOn "\n").filterMap fun l =>
    if l.startsWith "rest " then
      let cs := l.toList.drop 5
      let h := cs.takeWhile hex
      if (cs.drop h.length).head? == some ' ' then some (String.ofList h) else none
    else none
  "\n".intercalate found

#guard restOf "merge-base 1\nrest ab12 (3 file(s))\n" == "ab12"
#guard restOf "rest ab12\n" == ""

/-- The scratch repositories of one run, and the gate binary of `root`. -/
structure Fx where
  root : FilePath
  tmp : FilePath
  /-- The repository the next Git call and run of the binary use, as the script's `repo`. -/
  repo : IO.Ref FilePath
  /-- The standard error of the last run of the binary, as the script's `out`. -/
  out : IO.Ref String

namespace Fx

/-- The flags of `Workspace.git`. -/
def flags (repo : FilePath) : Array String :=
  #["-C", repo.toString, "-c", "user.name=mitos-test", "-c", "user.email=mitos-test@example.invalid",
    "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", "-c", "init.defaultBranch=main"]

/-- The script's `g`, which fails on a non-zero exit. -/
def g (fx : Fx) (args : Array String) : IO String := do
  Workspace.git (← fx.repo.get) args

/-- Git in the repository with `env`, its standard output as bytes, whatever it exits with. -/
def gBin (fx : Fx) (args : Array String) (env : Array (String × Option String) := #[]) :
    IO (UInt32 × ByteArray) := do
  runBin "git" (flags (← fx.repo.get) ++ args) env

/-- Write `text` to `rel` in the repository. -/
def put (fx : Fx) (rel text : String) : IO Unit := do
  Workspace.writeFile (← fx.repo.get) rel text

/-- Append `text` to `rel` in the repository. -/
def append (fx : Fx) (rel text : String) : IO Unit := do
  let p := (← fx.repo.get) / rel
  IO.FS.writeBinFile p ((← IO.FS.readBinFile p) ++ bytes text)

/-- Write the bytes of `text`, one per character, to `rel`. -/
def putBytes (fx : Fx) (rel text : String) : IO Unit := do
  IO.FS.writeBinFile ((← fx.repo.get) / rel) (bytes text)

/-- Run `cmd`, such as `chmod` or `ln`, in the repository. -/
def sh (fx : Fx) (cmd : String) (args : Array String) : IO Unit := do
  Workspace.runOk cmd args (some (← fx.repo.get))

/-- A fresh repository at `tmp/name` on `main`, which the next calls use. -/
def init (fx : Fx) (name : String) : IO Unit := do
  let r := fx.tmp / name
  IO.FS.createDirAll r
  fx.repo.set r
  discard <| fx.g #["init", "-q", "-b", "main"]

/-- The binary in the repository, or in `cwd`, with `env`; its exit code and standard output and
error. -/
def gate (fx : Fx) (args : Array String) (env : Array (String × Option String) := #[])
    (cwd : Option FilePath := none) : IO IO.Process.Output := do
  let dir ← match cwd with
    | some d => pure d
    | none => fx.repo.get
  Workspace.runGate fx.root (#["content-id"] ++ args) (some dir) env (some childMs)

/-- The script's `cid`: the id the binary prints, or the empty string. Its standard error is kept
for a failed case. -/
def cid (fx : Fx) (base head : String) (env : Array (String × Option String) := #[])
    (cwd : Option FilePath := none) : IO String := do
  let o ← fx.gate #[base, head] env cwd
  fx.out.set o.stderr
  return chomp o.stdout

/-- The `rest` hash that `--verbose` prints for `base` and `head`. -/
def rest (fx : Fx) (base head : String) : IO String := do
  let o ← fx.gate #["--verbose", base, head]
  fx.out.set o.stderr
  return restOf o.stderr

/-- The first field of each line of `git patch-id` over `diff`, as the script's `cut -d' ' -f1`. -/
def patchId (fx : Fx) (diff : ByteArray) (verbatim : Bool)
    (env : Array (String × Option String) := #[]) : IO String := do
  let (_, p) ← runBin "git" (flags (← fx.repo.get) ++
    (if verbatim then #["patch-id", "--verbatim"] else #["patch-id"])) env (some diff)
  let ls := ((latin1 p).splitOn "\n").filter (!·.isEmpty)
  return chomp ("\n".intercalate (ls.map fun l => (l.splitOn " ").headD ""))

/-- The script's `verbatim_patch_id`: `git patch-id --verbatim` of the diff from the merge-base of
`a` and `b` to `b`, with `env`, or the empty string. -/
def verbatimPatchId (fx : Fx) (a b : String) (env : Array (String × Option String) := #[]) :
    IO String := do
  let (c, mb) ← fx.gBin #["merge-base", a, b] env
  if c != 0 then return ""
  let (_, d) ← fx.gBin #["diff", chomp (latin1 mb), b] env
  fx.patchId d true env

/-- The script's `pdiff`: the diff with every option of the binary's own. -/
def pdiffArgs : Array String :=
  #["-c", "core.quotePath=true", "-c", "diff.suppressBlankEmpty=false", "diff", "--patch",
    "--no-color", "--no-ext-diff", "--no-textconv", "--no-renames", "--text", "--full-index",
    "--diff-algorithm=myers", "--indent-heuristic", "--unified=3", "--inter-hunk-context=0",
    "--src-prefix=a/", "--dst-prefix=b/", "--no-relative", "--ignore-submodules=none",
    "--submodule=short", "-O/dev/null"]

/-- SHA-256 of `b`, from `sha256sum`. -/
def sha256 (b : ByteArray) : IO String := do
  let (code, out) ← runBin "sha256sum" #["-"] #[] (some b)
  unless code == 0 do throw <| IO.userError s!"sha256sum failed (exit {code})"
  return ((latin1 out).splitOn " ").headD ""

/-- The script's shell reference: `pdiff args | grep -av '^index ' | sed 's/^@@ .*/@@ k/' |
sha256sum`, on Git's bytes. -/
def shellRef (fx : Fx) (args : Array String) (k : Nat) : IO String := do
  let (code, d) ← fx.gBin (pdiffArgs ++ args)
  unless code == 0 do throw <| IO.userError s!"git diff {args} failed (exit {code})"
  let ls := (latin1 d).splitOn "\n"
  let ls := if ls.getLast? == some "" then ls.dropLast else ls
  let kept := (ls.filter (!·.startsWith "index ")).map fun l =>
    if l.startsWith "@@ " then s!"@@ {k}" else l
  sha256 (bytes (String.join (kept.map (· ++ "\n"))))

end Fx

/-- The script's `same`: both ids are the same and not empty. -/
def same (fx : Fx) (name a b : String) : CheckM Unit := do
  expect name (!a.isEmpty && a == b) s!"ids: {repr a} {repr b}; {← fx.out.get}"

/-- The script's `differ`: both ids are there and differ. -/
def differ (fx : Fx) (name a b : String) : CheckM Unit := do
  expect name (!a.isEmpty && !b.isEmpty && a != b) s!"ids: {repr a} {repr b}; {← fx.out.get}"

/-- The script's `refused`: exit 1, no id, and one line of standard error that holds `part`. -/
def refused (fx : Fx) (name part base head : String) : CheckM Unit := do
  let o ← fx.gate #[base, head]
  let id := chomp o.stdout
  let ls := o.stderr.splitOn "\n"
  let ls := if ls.getLast? == some "" then ls.dropLast else ls
  expect name (o.exitCode == 1 && id.isEmpty && ls.length == 1 && has o.stderr part)
    s!"exit {o.exitCode}, id {repr id}, stderr {repr o.stderr}, want {repr part}"

/-! ## The first repository: what changes the id, and what does not -/

/-- The changes of the script's loop, each a name and an edit of the repository. -/
def changes (fx : Fx) : List (String × IO Unit) :=
  let d1 := "ops/runs/d1.ndjson"
  [("binary byte", fx.putBytes "blob.bin" "bin\x00arY\xFF\r\n"),
   ("carriage return", fx.put "B.lean" "b1\r\nb2\n"),
   ("mode", fx.sh "chmod" #["+x", "tool.sh"]),
   ("symlink", do fx.sh "rm" #["tool.sh"]; fx.sh "ln" #["-s", "A.lean", "tool.sh"]),
   ("new empty file", fx.put "empty.txt" ""),
   ("deleted file", fx.sh "rm" #["B.lean"]),
   ("file under ops/runs/sub", fx.put "ops/runs/sub/x.ndjson" "x\n"),
   ("appended day-file record", fx.append d1 (record "D" 1)),
   ("new day file", fx.put "ops/runs/d2.ndjson" (record "E" 1)),
   ("edited day-file record", fx.put d1 (record "A" 2 ++ record "B" 1)),
   ("deleted day-file line", fx.put d1 (record "B" 1)),
   ("deleted day file", fx.sh "rm" #[d1]),
   ("day-file mode", fx.sh "chmod" #["+x", d1]),
   ("day-file symlink", fx.sh "ln" #["-s", "../../A.lean", "ops/runs/d3.ndjson"]),
   ("day-file type", do fx.sh "rm" #[d1]; fx.sh "ln" #["-s", "../../A.lean", d1])]

/-- The base and the PR, and the id of the PR. -/
def basics (fx : Fx) : CheckM String := do
  fx.init "repo"
  let r ← fx.repo.get
  IO.FS.createDirAll (r / "src")
  fx.put "A.lean" (leanText "  exact h")
  fx.put "B.lean" "b1\nb2\n"
  fx.put "ops/runs/d1.ndjson" (record "A" 1 ++ record "B" 1)
  fx.putBytes "blob.bin" "bin\x00ary\xFF\r\n"
  fx.put "tool.sh" "x\n"
  discard <| fx.g #["add", "-A"]
  discard <| fx.g #["commit", "-qm", "base"]
  discard <| fx.g #["tag", "base"]
  discard <| fx.g #["checkout", "-qb", "pr"]
  fx.put "A.lean" (leanText "  exact h.elim")
  discard <| fx.g #["commit", "-qam", "pr"]
  let idPr ← fx.cid "main" "pr"
  expect "the id is 64 hex digits" (isId idPr) s!"({idPr}); {← fx.out.get}"
  same fx "the id is the same on a second run" idPr (← fx.cid "main" "pr")
  same fx "the base can be a name or a commit id" idPr
    (← fx.cid (← fx.g #["rev-parse", "main"]) (← fx.g #["rev-parse", "pr"]))
  discard <| fx.g #["checkout", "-qb", "ws", "base"]
  fx.put "A.lean" (leanText " exact h.elim")
  discard <| fx.g #["commit", "-qam", "ws"]
  differ fx "a whitespace-only change in a .lean file changes the id" idPr (← fx.cid "main" "ws")
  let mbw ← fx.g #["merge-base", "main", "ws"]
  let mbp ← fx.g #["merge-base", "main", "pr"]
  let plain (mb head : String) : IO String := do
    let (_, d) ← fx.gBin #["diff", mb, head, "--", "A.lean"]
    fx.patchId d false
  same fx "  (git patch-id without --verbatim cannot see it)" (← plain mbp "pr") (← plain mbw "ws")
  for (name, change) in changes fx do
    discard <| fx.g #["checkout", "-qB", "var", "pr"]
    change
    discard <| fx.g #["add", "-A"]
    discard <| fx.g #["commit", "-qm", "var"]
    differ fx s!"a change changes the id: {name}" idPr (← fx.cid "main" "var")
  return idPr

/-- Replace refs and a graft, which the binary turns off. -/
def replaced (fx : Fx) (idPr : String) : CheckM Unit := do
  discard <| fx.g #["replace", ← fx.g #["rev-parse", "pr:A.lean"], ← fx.g #["rev-parse", "base:B.lean"]]
  same fx "a replace ref for a head blob does not change the id" idPr (← fx.cid "main" "pr")
  discard <| fx.g #["replace", ← fx.g #["rev-parse", "pr"], ← fx.g #["rev-parse", "ws"]]
  same fx "a replace ref for the head commit does not change the id" idPr (← fx.cid "main" "pr")
  for r in (← fx.g #["replace", "-l"]).splitOn "\n" do
    unless r.isEmpty do discard <| fx.g #["replace", "-d", r]
  let grafts := (← fx.repo.get) / ".git" / "info" / "grafts"
  IO.FS.writeFile grafts ((← fx.g #["rev-parse", "pr"]) ++ "\n")
  let (c, _) ← fx.gBin #["merge-base", "main", "pr"]
  expect "  (the graft should hide the merge-base from plain git)" (c != 0)
    "git merge-base main pr found a merge-base through the graft"
  same fx "a graft in info/grafts does not change the id" idPr (← fx.cid "main" "pr")
  IO.FS.removeFile grafts

/-- Run-log records: a final newline, a carriage return and the order of lines. -/
def runLog (fx : Fx) : CheckM Unit := do
  let d1 := "ops/runs/d1.ndjson"
  discard <| fx.g #["checkout", "-qB", "eol1", "base"]
  fx.append d1 (record "D" 1)
  discard <| fx.g #["commit", "-qam", "eol1"]
  discard <| fx.g #["checkout", "-qB", "eol2", "base"]
  fx.append d1 (recordLine "D" 1)
  discard <| fx.g #["commit", "-qam", "eol2"]
  differ fx "a run-log record with and without a final newline gives two ids"
    (← fx.cid "main" "eol1") (← fx.cid "main" "eol2")
  discard <| fx.g #["checkout", "-qB", "eol3", "base"]
  fx.append d1 (recordLine "D" 1 ++ "\r\n")
  discard <| fx.g #["commit", "-qam", "eol3"]
  differ fx "a run-log record with and without a carriage return gives two ids"
    (← fx.cid "main" "eol1") (← fx.cid "main" "eol3")
  discard <| fx.g #["checkout", "-qB", "order", "base"]
  fx.put d1 (record "A" 1 ++ record "D" 1 ++ record "B" 1 ++ record "C" 1)
  discard <| fx.g #["commit", "-qam", "order1"]
  let o1 ← fx.cid "main" "order"
  fx.put d1 (record "A" 1 ++ record "B" 1 ++ record "C" 1 ++ record "D" 1)
  discard <| fx.g #["commit", "-qam", "order2"]
  differ fx "reordering day-file lines changes the id" o1 (← fx.cid "main" "order")

/-- Rebases over `main`: a file the PR does not touch, lines above the hunk, and its context. -/
def rebases (fx : Fx) (idPr : String) : CheckM Unit := do
  discard <| fx.g #["checkout", "-q", "main"]
  fx.put "B.lean" "b1\nb2\nb3\n"
  discard <| fx.g #["commit", "-qam", "main: B.lean"]
  discard <| fx.g #["checkout", "-qB", "rebased", "pr"]
  discard <| fx.g #["rebase", "-q", "main"]
  same fx "a rebase over a file the PR does not touch keeps the id" idPr (← fx.cid "main" "rebased")
  discard <| fx.g #["checkout", "-q", "main"]
  let a ← IO.FS.readFile ((← fx.repo.get) / "A.lean")
  fx.put "A.lean" (String.join ((List.range 10).map fun i => s!"-- header {i + 1}\n") ++ a)
  discard <| fx.g #["commit", "-qam", "main: lines at the top of A.lean"]
  discard <| fx.g #["checkout", "-qB", "moved", "pr"]
  discard <| fx.g #["rebase", "-q", "main"]
  same fx "a rebase that moves the PR's hunk keeps the id" idPr (← fx.cid "main" "moved")
  discard <| fx.g #["checkout", "-q", "main"]
  let a ← IO.FS.readFile ((← fx.repo.get) / "A.lean")
  fx.put "A.lean" ("\n".intercalate ((a.splitOn "\n").map fun l =>
    if l == "def v19 : Nat := 19" then "def v19 : Nat := 190" else l))
  discard <| fx.g #["commit", "-qam", "main: context of the PR's hunk"]
  discard <| fx.g #["checkout", "-qB", "ctx", "pr"]
  discard <| fx.g #["rebase", "-q", "main"]
  differ fx "a main change in the hunk's context changes the id" idPr (← fx.cid "main" "ctx")

/-! ## The second repository: where the hunk's lines sit in the base -/

/-- `text` without the line `  run axioms` inside `lax()` (`inLax`) or before it. -/
def dropAxioms (inLax : Bool) (text : String) : String := Id.run do
  let mut seen := false
  let mut out := #[]
  for l in text.splitOn "\n" do
    if l == "lax() {" then seen := true
    unless l == "  run axioms" && seen == inLax do out := out.push l
  return "\n".intercalate out.toList

def position (fx : Fx) : CheckM Unit := do
  fx.init "pos"
  fx.put "check.sh" (fn "strict" blk)
  discard <| fx.g #["add", "-A"]
  discard <| fx.g #["commit", "-qm", "base"]
  discard <| fx.g #["checkout", "-qb", "pr"]
  fx.put "check.sh" (fn "strict" (paranoid blk))
  discard <| fx.g #["commit", "-qam", "pr: strict() checks axioms with --paranoid"]
  let idPos ← fx.cid "main" "pr"
  discard <| fx.g #["checkout", "-q", "main"]
  fx.put "check.sh" (fn "strict" blk ++ fn "lax" blk)
  discard <| fx.g #["commit", "-qam", "main: lax() with the same checks"]
  discard <| fx.g #["checkout", "-qb", "rebased", "pr"]
  discard <| fx.g #["rebase", "-q", "main"]
  same fx "a rebase over a copy of the hunk's lines below it keeps the id" idPos
    (← fx.cid "main" "rebased")
  discard <| fx.g #["checkout", "-qb", "other", "main"]
  fx.put "check.sh" (fn "strict" blk ++ fn "lax" (paranoid blk))
  discard <| fx.g #["commit", "-qam", "the same line in lax() instead"]
  differ fx "the same hunk in the other copy changes the id (verifier's rebase pair)"
    (← fx.cid "main" "rebased") (← fx.cid "main" "other")
  same fx "  (git patch-id --verbatim cannot see it)" (← fx.verbatimPatchId "main" "rebased")
    (← fx.verbatimPatchId "main" "other")
  let check := (← fx.repo.get) / "check.sh"
  discard <| fx.g #["checkout", "-qb", "h1", "main"]
  IO.FS.writeFile check (dropAxioms true (← IO.FS.readFile check))
  discard <| fx.g #["commit", "-qam", "drop axioms from lax()"]
  discard <| fx.g #["checkout", "-qb", "h2", "main"]
  IO.FS.writeFile check (dropAxioms false (← IO.FS.readFile check))
  discard <| fx.g #["commit", "-qam", "drop axioms from strict()"]
  differ fx "one deletion in strict() and in lax() gives two ids (verifier's pair)"
    (← fx.cid "main" "h1") (← fx.cid "main" "h2")
  same fx "  (git patch-id --verbatim cannot see it)" (← fx.verbatimPatchId "main" "h1")
    (← fx.verbatimPatchId "main" "h2")
  for (h, k) in [("h1", 1), ("h2", 0)] do
    let ref ← fx.shellRef #["main", h] k
    same fx s!"the marker of {h} is @@ {k} (shell reference)" ref (← fx.rest "main" h)
  discard <| fx.g #["checkout", "-q", "main"]
  fx.put "check.sh" (fn "pre" blk ++ fn "strict" blk ++ fn "lax" blk)
  discard <| fx.g #["commit", "-qam", "main: pre() with the same checks, above strict()"]
  discard <| fx.g #["checkout", "-qb", "above", "rebased"]
  discard <| fx.g #["rebase", "-q", "main"]
  differ fx "a rebase over a copy of the hunk's lines above it changes the id" idPos
    (← fx.cid "main" "above")

/-! ## The third repository: Git config, attributes and environment that change a plain diff -/

/-- A case of the script's `cfgcase`: what it sets up, the environment of its runs, the directory
the binary runs in, and how it undoes the set-up. -/
structure Cfg where
  name : String
  setup : IO Unit := pure ()
  env : Array (String × Option String) := #[]
  cwd : Option FilePath := none
  teardown : IO Unit := pure ()

/-- The script's config keys, each set in the repository's own config. -/
def configKeys : List (String × String) :=
  [("diff.noprefix", "true"), ("diff.mnemonicPrefix", "true"), ("diff.renames", "false"),
   ("diff.renames", "copies"), ("color.diff", "always"), ("color.ui", "always"),
   ("diff.algorithm", "histogram"), ("diff.algorithm", "patience"), ("diff.indentHeuristic", "false"),
   ("diff.context", "8"), ("diff.interHunkContext", "10"), ("diff.suppressBlankEmpty", "true"),
   ("core.quotePath", "false"), ("diff.relative", "true"), ("diff.external", "false"),
   ("core.bigFileThreshold", "1"), ("diff.ignoreSubmodules", "all"), ("diff.submodule", "log"),
   ("diff.srcPrefix", "x/"), ("diff.dstPrefix", "y/"), ("core.abbrev", "7")]

def cfgCases (fx : Fx) (repo : FilePath) : List Cfg :=
  let gc (args : Array String) : IO Unit := discard <| fx.g (#["config"] ++ args)
  let attrs := repo / ".git" / "info" / "attributes"
  let tmp := fx.tmp
  configKeys.map (fun (k, v) => { name := s!"{k}={v}", setup := gc #[k, v], teardown := gc #["--unset", k] }) ++
  [{ name := "diff.orderFile"
     setup := do
       IO.FS.writeFile (tmp / "order") "A.lean\nblank.txt\n"
       gc #["diff.orderFile", (tmp / "order").toString]
     teardown := gc #["--unset", "diff.orderFile"] },
   { name := "a global config file"
     setup := IO.FS.writeFile (tmp / "global") "[diff]\n\tnoprefix = true\n\trenames = true\n"
     env := #[("GIT_CONFIG_GLOBAL", some (tmp / "global").toString)] },
   { name := "config from GIT_CONFIG_COUNT"
     env := #[("GIT_CONFIG_COUNT", some "1"), ("GIT_CONFIG_KEY_0", some "diff.noprefix"),
       ("GIT_CONFIG_VALUE_0", some "true")] },
   { name := "GIT_DIFF_OPTS=-u9", env := #[("GIT_DIFF_OPTS", some "-u9")] },
   { name := "GIT_EXTERNAL_DIFF", env := #[("GIT_EXTERNAL_DIFF", some "false")] },
   { name := "attributes: *.lean -diff"
     setup := IO.FS.writeFile attrs "*.lean -diff\n"
     teardown := IO.FS.removeFile attrs },
   { name := "attributes: * binary"
     setup := IO.FS.writeFile attrs "* binary\n"
     teardown := IO.FS.removeFile attrs },
   { name := "attributes: a textconv driver"
     setup := do
       IO.FS.writeFile attrs "*.lean diff=up\n"
       gc #["diff.up.textconv", "tr a-z A-Z <"]
     teardown := do
       IO.FS.removeFile attrs
       gc #["--unset", "diff.up.textconv"] },
   { name := "attributes: a function-name pattern"
     setup := do
       IO.FS.writeFile attrs "*.lean diff=fn\n"
       gc #["diff.fn.xfuncname", "^def.*"]
     teardown := do
       IO.FS.removeFile attrs
       gc #["--unset", "diff.fn.xfuncname"] },
   { name := "core.attributesFile with -diff"
     setup := do
       IO.FS.writeFile (tmp / "attrs") "*.lean -diff\n"
       gc #["core.attributesFile", (tmp / "attrs").toString]
     teardown := gc #["--unset", "core.attributesFile"] },
   { name := "run from a subdirectory"
     setup := IO.FS.createDirAll (repo / "dir")
     cwd := some (repo / "dir") }]

/-- The config repository's base and PR: a change to each kind of entry. -/
def cfgRepo (fx : Fx) : IO Unit := do
  fx.init "cfg"
  let r ← fx.repo.get
  IO.FS.createDirAll (r / "ops" / "runs")
  fx.put "A.lean" (leanText "  exact h")
  fx.put "blank.txt" "one\n\ntwo\n\nthree\nfour\nfive\nsix\nseven\n"
  fx.put "old-name.txt"
    (String.join ((List.range 30).map fun i => s!"line {i + 1} of a file the PR renames\n"))
  fx.putBytes "blob.bin" "bin\x00ary\xFF\n"
  fx.put "tool.sh" "x\n"
  fx.put "ops/runs/d1.ndjson" (record "A" 1)
  discard <| fx.g #["add", "-A"]
  IO.FS.createDirAll (r / "sub")
  discard <| fx.g #["update-index", "--add", "--cacheinfo",
    "160000,0123456789012345678901234567890123456789,sub"]
  discard <| fx.g #["commit", "-qm", "base"]
  discard <| fx.g #["checkout", "-qb", "pr"]
  fx.put "A.lean" (leanText "  exact h.elim")
  fx.put "blank.txt" "one\n\ntwo\n\nTHREE\nfour\nfive\nsix\nseven\n"
  discard <| fx.g #["mv", "old-name.txt", "new-name.txt"]
  fx.append "new-name.txt" "one more line\n"
  fx.putBytes "blob.bin" "bin\x00arY\xFF\n"
  fx.sh "chmod" #["+x", "tool.sh"]
  fx.put "néw\tt\"q.txt" "crlf\r\n"
  fx.append "ops/runs/d1.ndjson" (record "B" 1)
  discard <| fx.g #["add", "-A"]
  discard <| fx.g #["update-index", "--cacheinfo",
    "160000,9876543210987654321098765432109876543210,sub"]
  discard <| fx.g #["commit", "-qm", "pr"]

def configs (fx : Fx) : CheckM Unit := do
  cfgRepo fx
  let repo ← fx.repo.get
  let raw ← fx.g #["diff", "--raw", "--no-renames", "main", "pr"]
  let n := (raw.splitOn "\n").filter (!·.isEmpty) |>.length
  expect "config variants: the PR should change 9 entries" (n == 9) s!"{n} entries:\n{raw}"
  let plain ← fx.cid "main" "pr"
  let plainOld ← fx.verbatimPatchId "main" "pr"
  expect "config variants: the plain id" (isId plain) s!"({plain}); {← fx.out.get}"
  for c in cfgCases fx repo do
    c.setup
    let id ← fx.cid "main" "pr" c.env c.cwd
    let o ← fx.verbatimPatchId "main" "pr" c.env
    c.teardown
    let o := if o == plainOld then "same" else if o.isEmpty then "EMPTY" else "differs"
    same fx s!"config: {c.name} (old rule: {o})" plain id

/-- What the id is made of, against shell references, and the refusals. -/
def made (fx : Fx) : CheckM Unit := do
  discard <| fx.g #["checkout", "-qB", "norl", "pr"]
  discard <| fx.g #["checkout", "-q", "main", "--", "ops/runs/d1.ndjson"]
  discard <| fx.g #["commit", "-qm", "no run-log change"]
  let mb ← fx.g #["merge-base", "main", "norl"]
  let ref ← fx.shellRef #[mb, "norl"] 0
  same fx "rest is the SHA-256 of the normalized diff (shell reference)" ref (← fx.rest "main" "norl")
  let pre ← Fx.sha256 (bytes s!"rest {ref}\nruns\n")
  same fx "the id is the SHA-256 of 'rest <rest>' and an empty runs list" pre (← fx.cid "main" "norl")
  let mb ← fx.g #["merge-base", "main", "pr"]
  let ref ← fx.shellRef #[mb, "pr"] 0
  same fx "rest includes the day-file diff" ref (← fx.rest "main" "pr")
  let pre ← Fx.sha256 (bytes s!"rest {ref}\nruns\n")
  same fx "the day-file diff contributes to the id" pre (← fx.cid "main" "pr")
  differ fx "removing the day-file diff changes the id" (← fx.cid "main" "norl") (← fx.cid "main" "pr")
  let o ← fx.gate #["main"]
  expect "one argument is a usage error" (o.exitCode == 2) s!"(exit {o.exitCode}) {o.stdout}{o.stderr}"
  refused fx "a name that is not a commit is refused" "\"nope\" is not a commit in this repository"
    "main" "nope"
  refused fx "a name that starts with - is refused" "\"--output=x\" is not a revision" "main" "--output=x"
  discard <| fx.g #["checkout", "-q", "--orphan", "other"]
  discard <| fx.g #["commit", "-qm", "unrelated root"]
  refused fx "commits with no merge-base are refused" "no merge-base" "main" "other"

def run (ctx : Context) : CheckM Unit := do
  IO.FS.withTempDir fun tmp => do
    let fx : Fx :=
      { root := ← IO.FS.realPath ctx.root, tmp := ← IO.FS.realPath tmp,
        repo := ← IO.mkRef tmp, out := ← IO.mkRef "" }
    let idPr ← basics fx
    replaced fx idPr
    runLog fx
    rebases fx idPr
    position fx
    configs fx
    made fx

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.ContentId
