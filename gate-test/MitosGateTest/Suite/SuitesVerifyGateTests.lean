module

public import MitosGate.ContentId
public import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
`mitos-gate suites verify` on the `gate-tests` inventory, as `prove` runs it on the three
`gate-tests` lanes: the receiver's refusals of a checkout, a job status, a run id, a record, the
shard evidence and the shard directories it is given. Each case starts from a scratch Git checkout
of executable `gate/NN-test.sh` scripts, one named with a space, and a complete record of every
shard written here by hand, which `suites verify` accepts, and changes one thing.

These cases were the receiver tests of `.github/scripts/gate-tests.test.py`, which made the first
record with `gate-tests.py run`. That file keeps the tests of the executor, of the executor and the
receiver together, and of the workflow.
-/

namespace MitosGateTest.Suite.SuitesVerifyGateTests

open MitosGate
open System (FilePath)

def runId : String := "12345"

def pad (w n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (w - s.length) '0') ++ s

/-- A scratch checkout under `base`: `repo/` holds the suites, `bundles/` the shard records. -/
structure Fix where
  base : FilePath
  names : List String

def Fix.root (f : Fix) : FilePath := f.base / "repo"
def Fix.output (f : Fix) : FilePath := f.base / "bundles"
def Fix.shard (f : Fix) (k : Nat) : FilePath := f.output / s!"gate-tests-{k}"

def suiteName (i : Nat) : String := s!"gate/{pad 2 i}{if i == 1 then " space" else ""}-test.sh"

def commit (repo : FilePath) (msg : String) : IO Unit := do
  discard <| Workspace.git repo #["add", "-A"]
  discard <| Workspace.git repo #["commit", "-qm", msg]

/-- `count` executable suites in a fresh checkout, committed. -/
def makeFix (base : FilePath) (count : Nat) : IO Fix := do
  let root := base / "repo"
  IO.FS.createDirAll (root / "gate")
  discard <| Workspace.git root #["init", "-q"]
  let names := (List.range count).map suiteName
  for (name, i) in names.zip (List.range count) do
    Workspace.writeFile root name s!"#!/bin/sh\nprintf \"%s\\n\" \"{name}\" >> \"$MARKER\"\nprintf \"ran {i}\\n\"\n"
    Workspace.runOk "chmod" #["755", (root / name).toString]
  commit root "fixture"
  return { base, names }

/-- The record of every shard `k/shards`: the suites at the positions `k` modulo `shards`, each
passed with its log, as `gate-tests.py run` writes them. -/
def writeShards (f : Fix) (shards : Nat) : IO Unit := do
  let commitId ← Workspace.git f.root #["rev-parse", "HEAD"]
  let tree ← Workspace.git f.root #["rev-parse", "HEAD^{tree}"]
  for k in List.range shards do
    let dir := f.shard k
    IO.FS.createDirAll dir
    let mut lines := #["version=1", s!"run={runId}", s!"commit={commitId}", s!"tree={tree}", s!"shard={k}/{shards}"]
    let mut pos := 0
    for (name, i) in f.names.zip (List.range f.names.length) do
      unless i % shards == k do continue
      let log := s!"{pad 3 pos}.log"
      IO.FS.writeFile (dir / log) s!"ran {i}\n"
      let digest ← ContentId.sha256Hex (← IO.FS.readBinFile (f.root / name))
      lines := lines.push s!"{name}\t{digest}\t0\t{log}"
      pos := pos + 1
    IO.FS.writeFile (dir / "record.tsv") (String.intercalate "\n" lines.toList ++ "\n")

/-- Run `suites verify` as `prove` runs it, with the shard directories `dirs` or every shard's. -/
def verify (ctx : Context) (f : Fix) (status := "success") (checksEval := "success") (shards := 3)
    (dirs : Option (List String) := none) (cwd : Option FilePath := none)
    (env : Array (String × Option String) := #[("GITHUB_RUN_ID", some runId)]) : IO IO.Process.Output :=
  let ds := dirs.getD ((List.range shards).map (f.shard · |>.toString))
  Workspace.runGate ctx.root (#["suites", "verify", "--root", f.root.toString, "--job",
    s!"checks-eval={checksEval}", "--job", s!"gate-tests={status}", "--shards", toString shards] ++ ds.toArray)
    (some (cwd.getD f.root)) env (timeoutMs := some 60000)

/-- Why a run that should verify did not. -/
def good (r : IO.Process.Output) : Option String :=
  if r.exitCode == 0 then none else some s!"exit {r.exitCode}: {r.stderr}{r.stdout}"

/-- Why a run that should be refused was not: it exited 0, said it verified, or gave another
reason than `reason`. -/
def bad (r : IO.Process.Output) (reason : String := "") : Option String :=
  if r.exitCode == 0 then some s!"accepted: {r.stdout}"
  else if Workspace.has r.stdout "gate-tests: verified" then some s!"said it verified: {r.stdout}"
  else if !reason.isEmpty && !Workspace.has r.stderr reason then some s!"not {repr reason}: {r.stderr}"
  else none

def expectNone (name : String) (why : Option String) : CheckM Unit :=
  expect name why.isNone (why.getD "")

/-- Run `act` on a fresh checkout of `count` suites with every shard of `shards` recorded. -/
def withFix (count : Nat) (shards : Nat) (act : Fix → IO α) : IO α :=
  IO.FS.withTempDir fun tmp => do
    let base ← IO.FS.realPath tmp
    let f ← makeFix base count
    writeShards f shards
    act f

def replaceFirst (s pat rep : String) : String :=
  match s.splitOn pat with
  | a :: rest@(_ :: _) => a ++ rep ++ pat.intercalate rest
  | _ => s

def run (ctx : Context) : CheckM Unit := do
  for (name, label, reason) in [
      ("a suite deleted from the checkout is refused", "deleted", "inventory differs from Git HEAD"),
      ("a suite changed in the checkout, its digest forged in the record, is refused", "dirty-forged-digest",
        "differs from the checkout"),
      ("a suite committed without its executable bit is refused, though the checkout has it", "head-100644",
        "not executable in the checkout"),
      ("a suite that is not executable in the checkout is refused", "unexecutable", "not an executable regular suite"),
      ("a suite that is a symbolic link is refused", "symlink", "not an executable regular suite"),
      ("a suite that Git does not track is refused", "untracked", "inventory differs from Git HEAD"),
      ("a gate directory that is a symbolic link is refused", "symlink-gate-dir",
        "gate directory is not a regular directory")] do
    let why ← withFix 4 3 fun f => do
      if let some w := good (← verify ctx f) then return some s!"the complete record: {w}"
      let first := f.root / f.names[0]!
      match label with
      | "deleted" => IO.FS.removeFile (f.root / f.names.getLast!)
      | "dirty-forged-digest" =>
        let old ← ContentId.sha256Hex (← IO.FS.readBinFile first)
        IO.FS.writeFile first ((← IO.FS.readFile first) ++ "echo tampered\n")
        let new ← ContentId.sha256Hex (← IO.FS.readBinFile first)
        let record := f.shard 0 / "record.tsv"
        IO.FS.writeFile record ((← IO.FS.readFile record).replace old new)
      | "head-100644" =>
        discard <| Workspace.git f.root #["update-index", "--chmod=-x", f.names[0]!]
        discard <| Workspace.git f.root #["commit", "-qm", "drop exec bit"]
        Workspace.runOk "chmod" #["755", first.toString]
        let commitId ← Workspace.git f.root #["rev-parse", "HEAD"]
        let tree ← Workspace.git f.root #["rev-parse", "HEAD^{tree}"]
        for k in List.range 3 do
          let rec_ := f.shard k / "record.tsv"
          let ls := ((← IO.FS.readFile rec_).splitOn "\n").filter (· != "")
          let ls := (ls.set 2 s!"commit={commitId}").set 3 s!"tree={tree}"
          IO.FS.writeFile rec_ ("\n".intercalate ls ++ "\n")
      | "unexecutable" => Workspace.runOk "chmod" #["644", first.toString]
      | "symlink" =>
        IO.FS.removeFile first
        Workspace.runOk "ln" #["-s", (f.root / f.names[1]!).toString, first.toString]
      | "untracked" =>
        Workspace.writeFile f.root "gate/extra-test.sh" "#!/bin/sh\ntrue\n"
        Workspace.runOk "chmod" #["755", (f.root / "gate/extra-test.sh").toString]
      | _ =>
        Workspace.runOk "mv" #[(f.root / "gate").toString, (f.base / "real-gate").toString]
        Workspace.runOk "ln" #["-s", (f.base / "real-gate").toString, (f.root / "gate").toString]
      return bad (← verify ctx f) reason
    expectNone name why

  let statuses := ["failure", "cancelled", "skipped", "timed_out", "", "unknown"]
  let rows ← withFix 7 3 fun f => do
    let mut out : Array (String × Option String) := #[]
    for s in statuses do
      out := out.push (s!"a gate-tests job that ended {repr s} is refused", bad (← verify ctx f (status := s)) "not success")
      out := out.push (s!"a checks-eval job that ended {repr s} is refused",
        bad (← verify ctx f (checksEval := s)) "not success")
    for id in ["0", "", "abc"] do
      out := out.push (s!"GITHUB_RUN_ID {repr id} is refused",
        bad (← verify ctx f (env := #[("GITHUB_RUN_ID", some id)])) "positive decimal run id")
    let record := f.shard 0 / "record.tsv"
    let content ← IO.FS.readFile record
    let lines := (content.splitOn "\n").dropLast
    let editRow (i : Nat) (fn : List String → List String) : String :=
      let cols := (lines[5 + i]!).splitOn "\t"
      "\n".intercalate (lines.set (5 + i) ("\t".intercalate (fn cols))) ++ "\n"
    let join (ls : List String) := "\n".intercalate ls ++ "\n"
    let zeros (n : Nat) := String.ofList (List.replicate n '0')
    let changes : List (String × String) := [
      ("version", replaceFirst content "version=1\n" "version=2\n"),
      ("boolean-version", replaceFirst content "version=1\n" "version=true\n"),
      ("run", replaceFirst content s!"run={runId}\n" "run=6789\n"),
      ("commit", join ([lines[0]!, lines[1]!, s!"commit={zeros 40}"] ++ lines.drop 3)),
      ("tree", join (lines.take 3 ++ [s!"tree={zeros 40}"] ++ lines.drop 4)),
      ("index", replaceFirst content "shard=0/3\n" "shard=1/3\n"),
      ("count", replaceFirst content "shard=0/3\n" "shard=0/4\n"),
      ("leading-zero-shard", replaceFirst content "shard=0/3\n" "shard=00/3\n"),
      ("boolean-index", replaceFirst content "shard=0/3\n" "shard=false/3\n"),
      ("extra-header", join (lines.take 5 ++ ["extra=unknown"] ++ lines.drop 5)),
      ("duplicate-header", "version=1\n" ++ content),
      ("missing-header", join (lines.take 3 ++ lines.drop 4)),
      ("omitted-suite", join lines.dropLast),
      ("duplicated-suite", join (lines ++ [lines[5]!])),
      ("wrong-suite", editRow 0 fun c => [f.names[1]!, c[1]!, c[2]!, c[3]!]),
      ("digest", editRow 0 fun c => [c[0]!, zeros 64, c[2]!, c[3]!]),
      ("uppercase-digest", editRow 0 fun c => [c[0]!, String.ofList (c[1]!.toList.map Char.toUpper), c[2]!, c[3]!]),
      ("nonzero", editRow 0 fun c => [c[0]!, c[1]!, "1", c[3]!]),
      ("leading-zero-exit", editRow 0 fun c => [c[0]!, c[1]!, "00", c[3]!]),
      ("boolean-exit", editRow 0 fun c => [c[0]!, c[1]!, "false", c[3]!]),
      ("float-exit", editRow 0 fun c => [c[0]!, c[1]!, "0.0", c[3]!]),
      ("log-traversal", editRow 0 fun c => [c[0]!, c[1]!, c[2]!, "../outside"]),
      ("row-extra-column", editRow 0 fun c => c ++ ["extra"]),
      ("row-missing-column", editRow 0 fun c => c.take 3),
      ("reordered", join (lines.take 5 ++ (lines.drop 5).reverse)),
      ("crlf", content.replace "\n" "\r\n"),
      ("no-trailing-newline", String.ofList content.toList.dropLast),
      ("trailing-blank-line", content ++ "\n"),
      ("empty-file", "")]
    for (label, text) in changes do
      if text == content then
        out := out.push (s!"a record with the mutation {label} is refused", some "the mutation changes nothing")
        continue
      IO.FS.writeFile record text
      out := out.push (s!"a record with the mutation {label} is refused", bad (← verify ctx f))
    IO.FS.writeBinFile record (ByteArray.mk #[0xff, 0xfe, 0xfd])
    out := out.push ("a record with the mutation non-utf8 is refused", bad (← verify ctx f))
    IO.FS.writeFile record content
    out := out.push ("the restored record verifies on a second run attempt",
      good (← verify ctx f (env := #[("GITHUB_RUN_ID", some runId), ("GITHUB_RUN_ATTEMPT", some "2")])))
    return out
  for (name, why) in rows do expectNone name why

  for (name, label) in [
      ("a shard whose log is missing is refused", "missing-log"),
      ("a shard whose log is a symbolic link is refused", "symlink-log"),
      ("a shard with no record is refused", "missing-record"),
      ("a shard whose record was never renamed into place is refused", "partial"),
      ("a shard with an extra file is refused", "extra-file"),
      ("a shard with a subdirectory is refused", "subdir-in-shard"),
      ("an extra shard directory is refused", "extra-shard"),
      ("a missing shard is refused", "missing-shard"),
      ("a shard directory that is a symbolic link is refused", "symlink-shard")] do
    let why ← withFix 4 3 fun f => do
      let shard := f.shard 0
      match label with
      | "missing-log" => IO.FS.removeFile (shard / "000.log")
      | "symlink-log" =>
        IO.FS.removeFile (shard / "000.log")
        Workspace.runOk "ln" #["-s", (f.shard 1 / "000.log").toString, (shard / "000.log").toString]
      | "missing-record" => IO.FS.removeFile (shard / "record.tsv")
      | "partial" => IO.FS.rename (shard / "record.tsv") (shard / "record.tmp")
      | "extra-file" => IO.FS.writeFile (shard / "extra") ""
      | "subdir-in-shard" => IO.FS.createDir (shard / "sub")
      | "extra-shard" => IO.FS.createDir (f.output / "gate-tests-3")
      | "missing-shard" => IO.FS.removeDirAll shard
      | _ =>
        IO.FS.removeDirAll shard
        Workspace.runOk "ln" #["-s", (f.shard 1).toString, shard.toString]
      return bad (← verify ctx f)
    expectNone name why

  let rows ← withFix 4 3 fun f => do
    let sym := f.base / "sym_bundles"
    Workspace.runOk "ln" #["-s", f.output.toString, sym.toString]
    let other := f.base / "other"
    IO.FS.createDirAll other
    Workspace.runOk "cp" #["-R", (f.shard 2).toString, (other / "gate-tests-2").toString]
    return [
      ("shard directories under a symlinked parent are refused",
        bad (← verify ctx f (dirs := some ((List.range 3).map (s!"{sym}/gate-tests-{·}")))) "share one regular parent"),
      ("shard directories named through a symlinked parent and .. are refused",
        bad (← verify ctx f (dirs := some ((List.range 3).map (s!"{sym}/gate-tests-0/../gate-tests-{·}"))))),
      ("a shard directory named with an inner /./ is refused",
        bad (← verify ctx f (dirs := some [s!"{f.output}/./gate-tests-0", (f.shard 1).toString, (f.shard 2).toString]))),
      ("a shard directory given twice is refused",
        bad (← verify ctx f (dirs := some [(f.shard 0).toString, (f.shard 0).toString, (f.shard 2).toString]))
          "unique shard directories"),
      ("shard directories under two parents are refused",
        bad (← verify ctx f (dirs := some [(f.shard 0).toString, (f.shard 1).toString, (other / "gate-tests-2").toString]))
          "share one regular parent")]
  for (name, why) in rows do expectNone name why

  let rows ← withFix 1 1 fun f => do
    let fake := f.base / "fake_parent"
    IO.FS.createDirAll fake
    IO.FS.writeFile (fake / ".poison") ""
    Workspace.runOk "ln" #["-s", (f.shard 0).toString, (fake / "escape").toString]
    let start ← IO.monoMsNow
    let large ← verify ctx f (shards := 50000) (dirs := some [(f.shard 0).toString])
    let elapsed := (← IO.monoMsNow) - start
    return [
      ("a relative shard directory verifies",
        good (← verify ctx f (shards := 1) (dirs := some ["bundles/gate-tests-0"]) (cwd := some f.base))),
      ("a relative shard directory with a trailing slash verifies",
        good (← verify ctx f (shards := 1) (dirs := some ["bundles/gate-tests-0/"]) (cwd := some f.base))),
      ("a shard directory that escapes its parent through a symlink and .. is refused",
        bad (← verify ctx f (shards := 1) (dirs := some [s!"{fake}/escape/../gate-tests-0"]))),
      ("a shard directory named with a leading ./ is refused",
        bad (← verify ctx f (shards := 1) (dirs := some ["./gate-tests-0"]) (cwd := some f.output))),
      ("a huge --shards is refused at once",
        if large.exitCode != 1 then some s!"exit {large.exitCode}: {large.stderr}{large.stdout}"
        else if !Workspace.has large.stderr "expected positive shard count matching directory count" then
          some s!"stderr: {large.stderr}"
        -- ~100 ms idle, over 500 ms on loaded CI, ~21 s if it enumerated 50000 shard names
        else if elapsed ≥ 5000 then some s!"large --shards check took {elapsed} ms"
        else none)]
  for (name, why) in rows do expectNone name why

def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.SuitesVerifyGateTests
