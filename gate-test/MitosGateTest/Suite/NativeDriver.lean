module

public import MitosGateTest.Native
public import MitosGateTest.Suite.SuitesVerifyGateTests
meta import MitosGateTest.Suite

@[expose] public section

/-!
The native executor, on real Git checkouts. Suite.SuitesVerifyGateTests exercises
the receiver independently with hand-written records. Here the *actual* child
must run once, and write its own correctly ordered, independently verifiable row.
-/

namespace MitosGateTest.Suite.NativeDriver

open MitosGate MitosGate.SuitesRecord MitosGate.SuitesVerify MitosGate.IndexMod
open MitosGateTest.Suite.SuitesVerifyGateTests
open System (FilePath)

def fixture (count : Nat) (act : Fix → IO α) : IO α :=
  IO.FS.withTempDir fun dir => do
    let f ← makeFix (← IO.FS.realPath dir) (max count 1) (localMarker := true)
    if count == 0 then
      IO.FS.removeFile (f.root / suiteName 0)
      Workspace.writeFile f.root "gate/unrelated" ""
      commit f.root "no scripts"
      return ← act { f with names := [] }
    IO.FS.createDir f.output
    act f

def execute (f : Fix) (s : Shard) (out : Option FilePath := none)
    (inventory : Option (List SuiteEntry) := none) : IO (UInt32 × String) := do
  let discover := match inventory with
    | some entries => pure entries
    | none => SuitesCli.discoverInventory f.root gateScripts
  let action := Native.execute f.root discover
    f.names s f.base.toString (out.getD (f.shard s.residue)) (some runId)
  try
    let (text, code) ← IO.FS.withIsolatedStreams action
    return (code, text)
  catch e => return (1, toString e)

def shard (k n : Nat) : IO Shard := do
  let some sh := Shard.mk? n k | throw <| IO.userError "invalid fixture shard"
  return sh

def roundTrip (ctx : Context) (f : Fix) (count : Nat) : IO (Option String) := do
  -- The successful partition fixtures have a known, immutable script list.
  -- Build it once per checkout. The real executor still rechecks identity,
  -- paths, modes and bytes at each boundary, and the compiled receiver
  -- independently rediscovers every script from Git. The production and
  -- mutation cases below always use full discovery on both sides.
  let entries ← f.names.mapM fun (path : String) => do
    let digest ← ContentId.sha256Hex (← IO.FS.readBinFile (f.root / path))
    if safe : isSafeField path then
      if valid : isLowerHex 64 digest then
        return (⟨path, ⟨digest, valid⟩, safe⟩ : SuiteEntry)
    throw <| IO.userError "unsafe partition fixture"
  let mut order := []
  for k in List.range count do
    let (code, text) ← execute f (← shard k count) (inventory := some entries)
    if code != 0 then return some text
    let expected := (f.names.zipIdx.filter (·.2 % count == k)).map Prod.fst
    order := order ++ expected
    let .present _ record _ ← SuitesCli.readSlot (f.shard k) | return some "no record"
    if record.rows.map (·.path) != expected then return some "wrong assignment"
  let markers := ((← IO.FS.readFile (f.root / "markers")).splitOn "\n").dropLast
  if markers != order then return some "not every suite actually ran once in order"
  return good (← verify ctx f (shards := count))

def executorCases (ctx : Context) : CheckM Unit := do
  for n in [1, 2, 3, 4, 7, 27, 28] do
    let why ← fixture n fun f => roundTrip ctx f (min n 3)
    expectNone s!"every child runs once and verifies ({n} scripts)" why
  for n in [1, 2] do
    let result ← fixture n fun f => do execute f (← shard 0 3)
    expect s!"{n} scripts cannot fill 3 shards" (result.1 != 0 && result.2.contains "would be empty") result.2
  let why ← fixture 4 fun f => do
    let added := "gate/00-added-test.sh"
    IO.FS.removeFile (f.root / f.names.head!)
    Workspace.writeFile f.root added s!"#!/bin/sh\necho {added} >> markers\n"
    Workspace.runOk "chmod" #["755", (f.root / added).toString]
    commit f.root "replace suite"
    roundTrip ctx { f with names := added :: f.names.tail } 3
  expectNone "a committed replacement is in the next run" why
  let why ← fixture 7 fun f => do
    Workspace.writeFile f.root "gate/.hidden-test.sh" "#!/bin/sh\nexit 99\n"
    Workspace.runOk "chmod" #["755", (f.root / "gate/.hidden-test.sh").toString]
    commit f.root "hidden suite"
    let glob ← Workspace.runProc "bash" #["-c", "printf '%s\\n' gate/*-test.sh"] (some f.root) #[("LC_ALL", some "C")]
    if glob.exitCode != 0 || (glob.stdout.splitOn "\n").dropLast != f.names then return some "glob differs"
    if (← SuitesCli.discoverInventory f.root gateScripts).map (·.path) != f.names then
      return some "driver discovery differs from shell glob"
    roundTrip ctx f 3
  expectNone "hidden scripts are outside the original shell glob" why
  for (body, code) in [("#!/bin/sh\nexit 9\n", 9), ("#!/not-a-real-interpreter\n", 127), ("exit 0\n", 127),
      ("#!/bin/sh\nkill -TERM $$\n", 143)] do
    let why ← fixture 7 fun f => do
      Workspace.writeFile f.root f.names.head! body
      commit f.root "failure"
      let (status, text) ← execute f (← shard 0 3)
      if status == 0 then return some text
      let .present _ record _ ← SuitesCli.readSlot (f.shard 0) | return some "missing failure record"
      if record.rows.map (·.exitCode) != [code, 0, 0] then return some text
      if (← IO.FS.readFile (f.root / "markers")) != s!"{f.names[3]!}\n{f.names[6]!}\n" then
        return some "later scripts did not run"
      return none
    expectNone s!"failure {code} is recorded and subsequent scripts still run" why
  let why ← fixture 1 fun f => do
    Workspace.writeFile f.root f.names.head! "#!/bin/sh\nprintf 'ok a case\\r\\n'\nprintf 'detail\\377' >&2\n"
    commit f.root "output"
    let (status, text) ← execute f Plan.allShard
    let raw ← IO.FS.readBinFile (f.shard 0 / "000.log")
    if status != 0 || !text.contains "ok a case  [" || raw != "ok a case\r\ndetail".toUTF8.push 255 then
      return some text
    return none
  expectNone "raw bytes include stderr, CRLF, binary data and no console timing" why

def tamperCases (ctx : Context) : CheckM Unit := do
  for edit in ["empty", "dirty", "unexecutable", "symlink", "deleted", "untracked", "mode-in-git",
      "before-next", "after-last", "identity", "output-moved"] do
    let why ← fixture (if edit == "empty" then 0 else 4) fun f => do
      let file := f.root / suiteName 0
      match edit with
      | "dirty" => IO.FS.writeFile file "echo changed\n"
      | "unexecutable" => Workspace.runOk "chmod" #["644", file.toString]
      | "symlink" =>
        IO.FS.removeFile file
        Workspace.runOk "ln" #["-s", (f.root / suiteName 1).toString, file.toString]
      | "deleted" => IO.FS.removeFile file
      | "untracked" =>
        Workspace.writeFile f.root "gate/new-test.sh" "#!/bin/sh\ntrue\n"
        Workspace.runOk "chmod" #["755", (f.root / "gate/new-test.sh").toString]
      | "mode-in-git" =>
        discard <| Workspace.git f.root #["update-index", "--chmod=-x", suiteName 0]
        discard <| Workspace.git f.root #["commit", "-qm", "mode"]
      | "empty" => pure ()
      | _ =>
        let (target, body) := match edit with
          | "before-next" => (file, "echo changed >> gate/03-test.sh")
          | "after-last" => (f.root / suiteName 3, "echo changed >> gate/02-test.sh")
          | "identity" => (file, "git -c user.name=Fixture -c user.email=fixture@example.invalid commit --allow-empty -qm moved")
          | _ => (file, "mv ../bundles/gate-tests-0 ../moved; ln -s ../moved ../bundles/gate-tests-0")
        IO.FS.writeFile target ("#!/bin/sh\n" ++ body ++ "\n")
        commit f.root "mutation"
      let (code, text) ← execute f (← shard 0 3)
      if code == 0 || (← (f.shard 0 / "record.tsv").pathExists) then return some text
      if edit == "empty" && !text.contains "inventory is empty" then return some text
      if edit == "before-next" && !text.contains "changed during execution" then return some text
      if edit == "before-next" && (← (f.root / "markers").pathExists) then return some "ran changed suite"
      return none
    expectNone s!"{edit} refuses a complete record" why
  for c in ["\t", "\n", "\r"] do
    let why ← fixture 1 fun f => do
      IO.FS.rename (f.root / suiteName 0) (f.root / s!"gate/00{c}bad-test.sh")
      commit f.root "unsafe"
      let (code, text) ← execute f Plan.allShard
      if code != 1 || !text.contains "unsafe suite path" || (← (f.shard 0 / "record.tsv").pathExists) then
        return some text
      return none
    expectNone s!"unsafe path containing {repr c} is rejected" why
  let why ← fixture 1 fun f => do
    let (code, text) ← execute f Plan.allShard
    if code != 0 then return some text
    let outside := f.base.parent.getD "."
    Workspace.runOk "ln" #["-s", outside.toString, (f.base / "escape").toString]
    for dir in [f.shard 0, f.base, outside / "outside", f.base / "escape" / "outside"] do
      if (← execute f Plan.allShard (some dir)).1 == 0 then return some s!"accepted {dir}"
    return none
  expectNone "the output must be fresh and contained in RUNNER_TEMP" why
  let why ← fixture 7 fun f => do
    if let some w ← roundTrip ctx f 3 then return some w
    let file := f.shard 0 / "record.tsv"
    let lines := (← IO.FS.readFile file).splitOn "\n"
    IO.FS.writeFile file ("\n".intercalate lines.dropLast.dropLast ++ "\n")
    IO.FS.removeFile (f.shard 0 / "002.log")
    return bad (← verify ctx f) "expected 3 suite rows"
  expectNone "omitting the final child and log together fails independent verification" why

def plans : CheckM Unit := do
  let required := Native.required
  expect "a cutover is complete" (Native.covers required [] required none (some 1))
  expect "zero capacity cannot stand for retirement" (!Native.covers required [] required (some 0) (some 1))
  expect "both drivers together may cover the inventory" (Native.covers required
    (required.take 1) (required.drop 1) (some 1) (some 1))
  expect "the two remaining children cannot fill three shards"
    (!Native.covers required [] required none (some 3))
  expect "neither driver may omit a child" (!Native.covers required [] required.tail none (some 1))
  expect "the two drivers cannot claim the same child" (!Native.covers required
    (required.take 1) required (some 1) (some 1))
  let mut ok := true
  for n in List.range 16 do
    let names := (List.range n).map toString
    for count in [1, 2, 3, 4, 5] do
      let groups := Native.partitions names (some count)
      unless Native.capacity names (some count) == decide (n ≥ count) do ok := false
      for k in List.range count do
        let oracle := ((List.range n).map (k + · * count)).filter (· < n)
        unless groups[k]? == some (oracle.map toString) do ok := false
  expect "240 residue selections and 80 capacity decisions agree with strided indices" ok

/-- Use the installed executable and production file names, including the
real Python command lines. Exercise the actual files that the production driver must cover. -/
def children (ctx : Context) : CheckM Unit := do
  for edit in ["clean", "deleted", "mode", "git-mode", "dirty", "linked", "parent-link", "extra", "retired", "failed", "before", "after"] do
    let why ← IO.FS.withTempDir fun tmp => do
      let base ← IO.FS.realPath tmp
      let root := base / "repo"
      IO.FS.createDir (base / "logs")
      let out := base / "logs/gate-tests-0"
      let land := ".github/scripts/land-command/test_land.py"
      let workflow := "gate/workflow-tree-check.py"
      Workspace.writeFile root land ("import os, sys\nassert sys.flags.isolated and sys.dont_write_bytecode\n" ++
        "assert sys.argv == ['.github/scripts/land-command/test_land.py', '-v']\n" ++
        "assert os.getcwd() == os.environ['EXPECTED_ROOT']\nprint('land')\n" ++
        (if edit == "failed" then "sys.exit(9)\n" else if edit == "before" then
          "open('gate/workflow-tree-check.py','a').write('# changed')\n" else ""))
      Workspace.writeFile root workflow ("import os, sys\n" ++
        "assert sys.argv == ['gate/workflow-tree-check.py', os.getcwd()+'/.lake/build/bin/mitos-gate']\n" ++
        "print('tree')\n" ++ (if edit == "after" then "open(__file__,'a').write('# changed')\n" else ""))
      discard <| Workspace.git root #["init", "-q"]
      commit root "native"
      match edit with
      | "deleted" => IO.FS.removeFile (root / land)
      | "mode" => Workspace.runOk "chmod" #["755", (root / land).toString]
      | "git-mode" =>
        discard <| Workspace.git root #["update-index", "--chmod=+x", land]
        discard <| Workspace.git root #["commit", "-qm", "mode"]
      | "parent-link" =>
        IO.FS.rename (root / ".github/scripts") (root / "other")
        Workspace.runOk "ln" #["-s", (root / "other").toString, (root / ".github/scripts").toString]
      | "extra" | "retired" =>
        let name := if edit == "retired" then "gate/vendor-test.sh" else "gate/other-test.sh"
        Workspace.writeFile root name "#!/bin/sh\nexit 0\n"
        Workspace.runOk "chmod" #["755", (root / name).toString]
        commit root edit
      | "dirty" => Workspace.writeFile root workflow "print('forged')\n"
      | "linked" =>
        IO.FS.rename (root / land) (root / "copy")
        Workspace.runOk "ln" #["-s", (root / "copy").toString, (root / land).toString]
      | _ => pure ()
      let result ← Workspace.runProc (ctx.root / ".lake/build/bin/mitos-test").toString
        #["--native", "--shard", "0/1", "--record-dir", out.toString] (some root)
        #[("GITHUB_RUN_ID", some runId), ("RUNNER_TEMP", some base.toString), ("EXPECTED_ROOT", some root.toString)]
        (some 20000)
      if edit != "clean" && edit != "failed" then
        if result.exitCode == 0 || (← (out / "record.tsv").pathExists) then return some "accepted mutation"
        if edit == "before" && (← (out / "001.log").pathExists) then return some "started workflow"
        return none
      let .present _ record _ ← SuitesCli.readSlot out | return some result.stderr
      if record.rows.map (·.path) != [land, workflow] ||
          record.rows.map (·.exitCode) != [if edit == "failed" then 9 else 0, 0] ||
          result.exitCode != (if edit == "failed" then 1 else 0) then return some (result.stdout ++ result.stderr)
      for (text, i) in ["land\n", "tree\n"].zipIdx do
        unless (← IO.FS.readFile (out / logFileName i)) == text do return some s!"unexpected log {i}"
      let verifyNative := Workspace.runGate ctx.root
        #["suites", "verify", "--native", "--job", "lane=success", "--shards", "1", out.toString]
        (some root) #[("GITHUB_RUN_ID", some runId)] (some 20000)
      if edit == "failed" then return bad (← verifyNative) "exited 9"
      if let some e := good (← verifyNative) then return some e
      let wrongPrefix ← Workspace.runGate ctx.root
        #["suites", "verify", "--native", "--prefix", "lean-tests", "--job", "lane=success",
          "--shards", "1", out.toString] (some root) #[("GITHUB_RUN_ID", some runId)] (some 20000)
      if let some e := bad wrongPrefix "--native requires the gate-tests prefix" then return some e
      let file := out / "record.tsv"
      let raw ← IO.FS.readFile file
      let first :: second :: _ := record.rows | return some "short native record"
      for (label, rows) in [("missing", record.rows.tail), ("duplicate", record.rows.set 1 first),
          ("retired record", [first, { second with path := "gate/vendor-test.sh", safePath := by decide }, second]),
          ("wrong digest", record.rows.set 0 { first with digest := second.digest }),
          ("failed", record.rows.set 1 { second with exitCode := 1 })] do
        IO.FS.writeFile file (renderRecord { record with rows })
        if let some e := bad (← verifyNative) then return some s!"{label}: {e}"
      IO.FS.writeFile file raw
      Workspace.writeFile root workflow "print('changed after execution')\n"
      return bad (← verifyNative) "differs from the checkout"
    expectNone s!"direct native child {edit}" why

def run (ctx : Context) : CheckM Unit := do
  plans
  children ctx
  expectEq "the console times passing cases" (Native.timed "ok   a case\n" 123) "ok   a case  [123 ms]\n"
  expectEq "the console times failed cases" (Native.timed "FAIL a case: why\n" 2000) "FAIL a case: why  [2000 ms]\n"
  for line in ["== gate/x-test.sh\n", "  | detail\n", "3 passed\n", "no newline"] do
    expectEq s!"noncase line {repr line} is unchanged" (Native.timed line 5) line
  for arg in ["3/3", "0/0", "-1/3", "a/3", "00/1", "00/3", "0/01"] do
    let (_, code) ← IO.FS.withIsolatedStreams (Native.run ctx.root ["--shard", arg])
    expectEq s!"invalid shard {arg}" code 2
  let (_, rc) ← IO.FS.withIsolatedStreams (Native.run ctx.root ["verify", "--job", "success", "--shards", "3", "out"])
  expectEq "the execution route cannot verify its own evidence" rc 2
  executorCases ctx
  tamperCases ctx

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.NativeDriver
