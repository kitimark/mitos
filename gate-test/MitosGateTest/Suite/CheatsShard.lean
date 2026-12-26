module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
`mitos-gate cheats --list --shard k/n` splits the cheat corpus into stable, non-empty shards whose
union is `eval/cheats/`, and refuses an empty shard, a huge modulus and a run of another case
directory. `mitos-gate cheats aggregate` publishes the merged logs of three shard records only when
every shard is there, exited 0, recorded its partition and both modes of each case, passed every
table row, and each job before it succeeded; a symlinked shard directory or log, or a directory in
place of a log, is not evidence. The aggregate cases run on records written in a scratch directory
for a three-case corpus there.
-/

namespace MitosGateTest.Suite.CheatsShard

open System (FilePath)

def gateTimeoutMs : Nat := 120000

def lines (s : String) : List String :=
  (s.splitOn "\n").filter (!·.isEmpty)

def sorted (l : List String) : List String :=
  l.mergeSort (fun a b => decide (a ≤ b))

/-- The case directories of `eval/cheats/`, as `find -mindepth 1 -maxdepth 1 -type d ! -name '.*'`
lists them: directories, not symlinks to one, whose names do not start with a dot. -/
def caseDirs (root : FilePath) : IO (List String) := do
  let mut out := []
  for e in ← (root / "eval" / "cheats").readDir do
    if e.fileName.startsWith "." then continue
    if (← e.path.symlinkMetadata).type == .dir then out := e.fileName :: out
  return sorted out

/-- One shard record of the aggregate's input: its exit, the case it ran, both modes timed, both
logs, and a table that rejected the case. -/
def fillShard (work : FilePath) (k : Nat) (name : String) (exit : Nat := 0) : IO Unit := do
  let dir := work / "shards" / s!"cheat-shard-logs-{k}"
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "shard-exit") s!"{exit}\n"
  IO.FS.writeFile (dir / "shard-cases") s!"{name}\n"
  IO.FS.writeFile (dir / "timing.tsv")
    s!"case\tmode\tstart_ms\tend_ms\texit\ttimed_out\n{name}\tlint\t0\t1\t1\tfalse\n{name}\tcomparator\t1\t2\t1\tfalse\n"
  IO.FS.writeFile (dir / s!"{name}.lint.log") "ran\n"
  IO.FS.writeFile (dir / s!"{name}.comparator.log") "ran\n"
  IO.FS.writeFile (dir / "table.txt") s!"CASE FULL\n{name} REJECTED\n"

def removeAll (p : FilePath) : IO Unit := do
  if ← p.pathExists then IO.FS.removeDirAll p

/-- Three good shard records, `one`, `three` and `two`, and no merged output. -/
def fillGood (work : FilePath) : IO Unit := do
  for d in ["shards", "merged", "merged.work", "merged.old"] do removeAll (work / d)
  fillShard work 0 "one"
  fillShard work 1 "three"
  fillShard work 2 "two"

/-- Run `cheats aggregate` on the three shard directories, the first named with `suffix`. -/
def aggregate (root work tiny : FilePath) (checks := "success") (shards := "success")
    (suffix := "") (skipped : Array String := #[]) : IO IO.Process.Output :=
  Workspace.runGate root (#["cheats", "aggregate"] ++ skipped ++ #["--checks", checks, "--shards", shards,
    "--merged", (work / "merged").toString, "--cases", tiny.toString,
    (work / "shards" / "cheat-shard-logs-0").toString ++ suffix,
    (work / "shards" / "cheat-shard-logs-1").toString,
    (work / "shards" / "cheat-shard-logs-2").toString]) (some root) (timeoutMs := some gateTimeoutMs)

/-- Why an aggregate run did not end as wanted: `none` wants exit 0, `some reason` a non-zero exit
with `reason` in the standard error. -/
def aggregateWrong (title : String) (want : Option String) (out : IO.Process.Output) : Option String :=
  match want with
  | none => if out.exitCode == 0 then none else some s!"{title} exited {out.exitCode}: {out.stderr}"
  | some reason =>
    if out.exitCode == 0 then some s!"{title} was accepted"
    else if Workspace.has out.stderr reason then none
    else some s!"{title} said {out.stderr}"

def run (ctx : Context) : CheckM Unit := do
  let root := ctx.root
  let gate (args : Array String) : IO IO.Process.Output :=
    Workspace.runGate root args (some root) (timeoutMs := some gateTimeoutMs)
  let listShard (shard : String) : IO IO.Process.Output := gate #["cheats", "--list", "--shard", shard]

  let a ← listShard "0/3"
  let b ← listShard "0/3"
  let one ← listShard "1/3"
  let two ← listShard "2/3"
  let got := sorted (lines a.stdout ++ lines one.stdout ++ lines two.stdout)
  let want ← caseDirs root
  let why :=
    if [a, b, one, two].any (·.exitCode != 0) then "a listing failed"
    else if a.stdout != b.stdout then "shard 0 changed between two listings"
    else if (lines a.stdout).isEmpty then "shard 0 is empty on the real corpus"
    else if (lines one.stdout).isEmpty || (lines two.stdout).isEmpty then "a real residue is empty"
    else if got != want then "the three shards are not the case directory"
    else ""
  expect "the real corpus is one stable partition" why.isEmpty why

  IO.FS.withTempDir fun work => do
    let dir := work / "cases"
    let heavy := "model_include_str_src"
    let slow := "missing_obligation"
    let other := "corpus_slow"
    let listing (s : String) := gate #["cheats", "--list", "--shard", s, "--cases", dir.toString]
    for name in [other, slow, heavy] do IO.FS.createDirAll (dir / name)
    let agg := aggregate root work dir "success" "success" ""
    for (k, name) in [(0, other), (1, slow), (2, heavy)] do fillShard work k name
    let w := aggregateWrong "stale order" (some "case list is not the partition") (← agg)
    expect "the old alphabetic partition fails even with complete evidence" w.isNone (w.getD "")
    removeAll (work / "shards")
    for (k, name) in [(0, heavy), (1, slow), (2, other)] do
      fillShard work k name
      let out ← listing s!"{k}/3"
      expectEq s!"planned shard {k}" (out.exitCode, lines out.stdout) (0, [name])
    let w := aggregateWrong "planned order" none (← agg)
    expect "aggregate independently derives the three-way order" w.isNone (w.getD "")
    let out ← listing "0/2"
    expectEq "other shard counts retain alphabetical order" (out.exitCode, lines out.stdout)
      (0, [other, heavy])
    IO.FS.createDirAll (dir / "z-new")
    IO.FS.createDirAll (dir / "a-new")
    IO.FS.createDirAll (dir / "corpus_lean_file")
    for (k, want) in [(0, [heavy, "corpus_lean_file"]), (1, [slow, "a-new"]), (2, [other, "z-new"])] do
      let out ← listing s!"{k}/3"
      expectEq s!"missing hints and new cases on shard {k}" (out.exitCode, lines out.stdout) (0, want)

  -- The old three-worker plan has complete evidence for both modes but
  -- assigns these cases to the wrong workers. Exercise each exchanged row.
  for (costly, short, third) in
      [("lib_dyadic_interval", "corpus_lean_file", "corpus_model_gap"),
       ("corpus_stale_triage", "plugin_partial", "lib_dyadic_interval_query")] do
    IO.FS.withTempDir fun work => do
      let dir := work / "cases"
      let agg := aggregate root work dir "success" "success" ""
      for (k, name) in [(0, short), (1, costly), (2, third)] do
        IO.FS.createDirAll (dir / name)
        fillShard work k name
      let w := aggregateWrong "previous hints" (some "case list is not the partition") (← agg)
      expect s!"previous worker for {costly} fails" w.isNone (w.getD "")
      removeAll (work / "shards")
      for (k, name) in [(0, costly), (1, short), (2, third)] do fillShard work k name
      let w := aggregateWrong "rebalanced hints" none (← agg)
      expect s!"rebalanced evidence for {costly} passes" w.isNone (w.getD "")

  IO.FS.withTempDir fun work => do
    let tiny := work / "tiny"
    IO.FS.createDirAll (tiny / "one")
    IO.FS.createDirAll (tiny / "two")
    let r ← gate #["cheats", "--list", "--shard", "2/3", "--cases", tiny.toString]
    expect "N larger than the case count fails" (r.exitCode != 0 &&
      Workspace.has r.stderr "shard 2 would be empty, and mitos-gate cheats with no names runs the whole corpus")
      s!"exit {r.exitCode}: {r.stderr}"

    IO.FS.createDirAll (tiny / "three")
    let mut listed := ""
    for s in ["0/3", "1/3", "2/3"] do
      listed := listed ++ (← gate #["cheats", "--list", "--shard", s, "--cases", tiny.toString]).stdout
    expectEq "three cases are one per shard" (Workspace.chomp listed) "one\nthree\ntwo"

    let r ← gate #["cheats", "--list", "--shard", "0/10000000000", "--cases", tiny.toString]
    expect "a huge modulus is refused without walking it"
      (r.exitCode != 0 && Workspace.has r.stderr "shard 3 would be empty") s!"exit {r.exitCode}: {r.stderr}"

    let r ← gate #["cheats", "--shard", "0/3", "--cases", tiny.toString]
    expect "a shard does not run a directory other than eval/cheats"
      (r.exitCode != 0 && Workspace.has r.stderr "only lists") s!"exit {r.exitCode}: {r.stderr}"

    let agg (checks := "success") (shards := "success") (suffix := "") :=
      aggregate root work tiny checks shards suffix
    let merged := work / "merged"

    fillGood work
    let r ← agg
    let mut why : Array String := #[]
    if let some w := aggregateWrong "complete records" none r then why := why.push w
    unless Workspace.has r.stdout "cheat corpus: all 3 cases behave as expected" do
      why := why.push "verdict line missing"
    unless ← (merged / "one.lint.log").pathExists do why := why.push "lint log was not published"
    unless ← (merged / "two.comparator.log").pathExists do why := why.push "comparator log was not published"
    let timing ← if ← (merged / "timing.tsv").pathExists then IO.FS.readFile (merged / "timing.tsv") else pure ""
    unless Workspace.has timing "false\t0" do why := why.push "timing has no shard column"
    if let some w := aggregateWrong "republish" none (← agg) then why := why.push w
    unless ← (merged / "one.lint.log").pathExists do why := why.push "republish dropped a log"
    expect "a complete record publishes, and a second run replaces it" why.isEmpty (", ".intercalate why.toList)

    removeAll (work / "shards" / "cheat-shard-logs-1")
    let w := aggregateWrong "missing shard" (some "missing shard") (← agg)
    expect "a missing shard fails" w.isNone (w.getD "")

    fillGood work
    IO.FS.writeFile (work / "shards/cheat-shard-logs-2/shard-exit") "1\n"
    let w := aggregateWrong "bad exit" (some "exited 1") (← agg)
    expect "a nonzero shard exit fails" w.isNone (w.getD "")

    fillGood work
    IO.FS.writeFile (work / "shards/cheat-shard-logs-0/shard-cases") "one\nextra\n"
    let w := aggregateWrong "extra name" (some "not the partition") (← agg)
    expect "an extra recorded name fails" w.isNone (w.getD "")

    fillGood work
    IO.FS.writeFile (work / "shards/cheat-shard-logs-0/timing.tsv")
      "case\tmode\tstart_ms\tend_ms\texit\ttimed_out\none\tlint\t0\t1\t1\tfalse\n"
    let w := aggregateWrong "timing drop" (some "drops one") (← agg)
    expect "a dropped timing mode fails" w.isNone (w.getD "")

    fillGood work
    IO.FS.writeFile (work / "shards/cheat-shard-logs-0/timing.tsv")
      "one\tlint\t0\t1\t1\tfalse\none\tcomparator\t1\t2\t1\tfalse\n"
    let w := aggregateWrong "headerless timing" (some "shard 0 timing.tsv does not start with its header") (← agg)
    expect "a timing file without its header fails" w.isNone (w.getD "")

    -- With skipped cases, the runner and the aggregate split the cases that are left.
    let skip (cs : List String) := (cs.flatMap fun c => ["--skip", "eval/cheats/" ++ c]).toArray
    let list (cs : List String) (k : Nat) := gate (
      #["cheats", "--list", "--shard", s!"{k}/3", "--cases", tiny.toString] ++ skip cs)
    for c in ["four", "five"] do IO.FS.createDirAll (tiny / c)
    for d in ["shards", "merged"] do removeAll (work / d)
    for (k, name) in [(0, "five"), (1, "four"), (2, "two")] do
      let out ← list ["three", "one"] k
      expectEq s!"shard {k} without the skipped cases" (out.exitCode, lines out.stdout) (0, [name])
      fillShard work k name
    let agg' (cs : List String) := aggregate root work tiny (skipped := skip cs)
    let out ← agg' ["three", "one"]
    expect "the cases that are left are accepted" (aggregateWrong "skipped cases" none out).isNone out.stderr
    for said in ["all 3 cases behave", "Skipped one, which", "Skipped three, which"] do
      expectContains "it says what was skipped" out.stdout said
    for (title, cs) in [("no skip", []), ("one of two skips", ["one"]), ("another skip", ["one", "two"])] do
      let w := aggregateWrong title (some "not the partition") (← agg' cs)
      expect s!"records without two cases fail with {title}" w.isNone (w.getD "")
    for (title, cs, reason) in [("an unknown case", ["one", "gone"], "no cheat case to skip is called gone"),
        ("a repeated case", ["one", "one"], "skipped twice")] do
      let w := aggregateWrong title (some reason) (← agg' cs)
      expect s!"a skip of {title} fails" w.isNone (w.getD "")
    let mut every := []
    for k in [0, 1, 2] do every := every ++ lines (← list ["five", "four", "one", "three", "two"] k).stdout
    expectEq "when every case can be skipped, each shard still runs one" every ["five", "four", "one"]
    for c in ["four", "five"] do IO.FS.removeDir (tiny / c)

    fillGood work
    let ws := [aggregateWrong "checks failed" (some "checks=failure") (← agg (checks := "failure")),
      aggregateWrong "shards cancelled" (some "shards=cancelled") (← agg (shards := "cancelled")),
      aggregateWrong "shards skipped" (some "shards=skipped") (← agg (shards := "skipped"))].filterMap id
    expect "a failed, cancelled, or skipped job fails" ws.isEmpty (", ".intercalate ws)

    fillGood work
    IO.FS.writeFile (work / "shards/cheat-shard-logs-0/table.txt") "CASE FULL\none REJECTED  <-- FAIL\n"
    let w := aggregateWrong "table fail" (some "marks it failed") (← agg)
    expect "a failed table row fails" w.isNone (w.getD "")

    fillGood work
    IO.FS.removeFile (work / "shards/cheat-shard-logs-0/one.lint.log")
    Workspace.runOk "ln" #["-s", "one.comparator.log", (work / "shards/cheat-shard-logs-0/one.lint.log").toString]
    let w := aggregateWrong "symlink log" (some "has no lint log") (← agg)
    expect "a symlink is not a log" w.isNone (w.getD "")

    fillGood work
    let w := aggregateWrong "real shard dir named with /." none (← agg (suffix := "/."))
    expect "a real shard directory named with /. is still a shard" w.isNone (w.getD "")

    fillGood work
    IO.FS.rename (work / "shards/cheat-shard-logs-0") (work / "shards/real-0")
    Workspace.runOk "ln" #["-s", "real-0", (work / "shards/cheat-shard-logs-0").toString]
    for (name, title, suffix) in [
        ("a symlinked shard directory is not a shard", "symlinked shard dir", ""),
        ("a symlinked shard directory named with a slash is not a shard", "symlinked shard dir with a slash", "/"),
        ("a symlinked shard directory named with /. is not a shard", "symlinked shard dir with /.", "/."),
        ("a symlinked shard directory named with /./ is not a shard", "symlinked shard dir with /./", "/./")] do
      let w := aggregateWrong title (some "missing shard") (← agg (suffix := suffix))
      expect name w.isNone (w.getD "")

    fillGood work
    IO.FS.removeFile (work / "shards/cheat-shard-logs-0/one.lint.log")
    IO.FS.createDirAll (work / "shards/cheat-shard-logs-0/one.lint.log")
    let w := aggregateWrong "directory log" (some "has no lint log") (← agg)
    expect "a directory in place of a log is not a log" w.isNone (w.getD "")

    fillGood work
    IO.FS.createDirAll (tiny / "four")
    let w := aggregateWrong "dropped directory name" (some "not the partition") (← agg)
    IO.FS.removeDir (tiny / "four")
    expect "a case the records omit fails" w.isNone (w.getD "")

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.CheatsShard
