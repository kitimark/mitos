module

public import Lean.CoreM
public import Std.Async.Timer
public import Lean.Util.CollectAxioms
public import MitosGate.Accept
public import MitosGate.AuditView
public import MitosGate.Base.Lookup
public import MitosGate.Cheats
public import MitosGate.CheatsAggregate
public import MitosGate.CheatsFixture
public import MitosGate.CheatsShard
public import MitosGate.Parallel
public import MitosGate.Util

@[expose] public section

namespace MitosGate.CheatsRun

open Cheats

structure Options where
  jobs : Nat := 4
  timeout : Nat := 600
  cases : List String := []
  shard : Option String := none
  listOnly : Bool := false
  casesDir : Option String := none

def plainName (s : String) : Bool :=
  !s.isEmpty && !s.startsWith "." && !s.contains '/'

def parseArgs : List String → Options → Except String Options
  | [], o => .ok o
  | "--shard" :: v :: rest, o =>
    if o.shard.isSome then .error "--shard is given twice"
    else parseArgs rest { o with shard := some v }
  | "--list" :: rest, o => parseArgs rest { o with listOnly := true }
  | "--cases" :: v :: rest, o =>
    if o.casesDir.isSome then .error "--cases is given twice"
    else parseArgs rest { o with casesDir := some v }
  | "--jobs" :: v :: rest, o =>
    match v.toNat? with
    | some n =>
      if 1 ≤ n then parseArgs rest { o with jobs := n } else .error "--jobs must be at least 1"
    | none => .error s!"--jobs {v} is not a number"
  | "--timeout" :: v :: rest, o =>
    match v.toNat? with
    | some n =>
      if 1 ≤ n then parseArgs rest { o with timeout := n } else .error "--timeout must be at least 1"
    | none => .error s!"--timeout {v} is not a number"
  | a :: rest, o =>
    if a.startsWith "-" then .error s!"unknown or incomplete option {a}"
    else if !plainName a then .error s!"{a} is not the name of a directory in eval/cheats/"
    else if o.cases.contains a then .error s!"case {a} is given twice"
    else parseArgs rest { o with cases := o.cases ++ [a] }

def listCases (dir : System.FilePath) : IO (List String) := do
  let mut names := #[]
  for e in ← dir.readDir do
    if !e.fileName.startsWith "." && (← e.path.isDir) then names := names.push e.fileName
  return (names.qsort (· < ·)).toList

/-- Measured seconds of a case, both runs added: for each run, `lint` and `comparator`, the mean
over the cheat shards' job logs of two successful `ci` runs on 23 Dec 2026, after lint got a run of
its own (#1484). Only cases of 20 s or more are listed; every other case counts as `otherSeconds`,
the median of the rest. These numbers decide only which shard runs a case, never discovery or a
verdict, and a stale number can only unbalance the shards. -/
def caseSeconds : List (String × Nat) :=
  [("corpus_slow", 52), ("model_include_str_src", 36), ("lib_dyadic_interval", 34),
   ("corpus_model_gap", 32), ("corpus_reads", 32), ("runtime_diverges", 32), ("corpus_extra", 31),
   ("plugin_partial", 28), ("model_include_str", 27), ("lib_dyadic_interval_query", 26),
   ("model_toolchain_root", 25), ("corpus_class", 24), ("lib_inclusion", 24),
   ("model_lake_config", 24), ("model_notation", 24), ("plugin_private_obligation", 22),
   ("lib_inclusion_query", 21), ("lib_trace_term", 21), ("missing_obligation", 21),
   ("model_implemented_by", 21), ("lib_aesop_add_rule", 20), ("lib_hint_admit", 20),
   ("lib_qed_try_tactic", 20), ("lib_stop_closed", 20), ("model_type_coercion", 20),
   ("plugin_dotdot_surface", 20), ("plugin_not_a_module", 20)]

def otherSeconds : Nat := 14

def weight (name : String) : Nat := (caseSeconds.lookup name).getD otherSeconds

/-- Rows of `n` names, every second row reversed, so `byMod` deals the names out back and forth
(0, 1, 2, 2, 1, 0, ...) and no shard takes the heaviest name of every row. -/
def snake (n : Nat) (flip : Bool) (xs : List String) : List String :=
  if _h : n = 0 then xs
  else match xs with
    | [] => []
    | x :: rest =>
      let row := (x :: rest).take n
      (if flip then row.reverse else row) ++ snake n (!flip) ((x :: rest).drop n)
termination_by xs.length
decreasing_by simp; omega

theorem snake_perm (n : Nat) (flip : Bool) (xs : List String) : (snake n flip xs).Perm xs := by
  rw [snake.eq_def]
  split
  · exact List.Perm.refl _
  · match xs with
    | [] => exact List.Perm.refl _
    | x :: rest =>
      have hrow : (if flip then ((x :: rest).take n).reverse else (x :: rest).take n).Perm
          ((x :: rest).take n) := by
        split
        · exact List.reverse_perm _
        · exact List.Perm.refl _
      have ih := snake_perm n (!flip) ((x :: rest).drop n)
      exact (hrow.append ih).trans (by rw [List.take_append_drop])
termination_by xs.length
decreasing_by simp; omega

/-- Heaviest first, ties by name, then dealt out back and forth. The order depends only on the
names and the table, so the worker and the verifier derive the same partition. -/
def shardOrder (n : Nat) (names : List String) : List String :=
  snake n false (names.mergeSort fun a b => weight b < weight a || (weight a == weight b && a ≤ b))

#guard snake 3 false ["a", "b", "c", "d", "e", "f", "g"] == ["a", "b", "c", "f", "e", "d", "g"]
#guard snake 0 false ["b", "a"] == ["b", "a"]
#guard shardOrder 3 ["admit", "corpus_slow", "missing_obligation", "runtime_diverges"] ==
  ["corpus_slow", "runtime_diverges", "missing_obligation", "admit"]

theorem shardOrder_perm (n : Nat) (names : List String) :
    (shardOrder n names).Perm names :=
  (snake_perm n false _).trans (List.mergeSort_perm _ _)

theorem shardOrder_exactly_once {n : Nat} (hn : 0 < n) {names : List String}
    (hd : names.Nodup) {name : String} (h : name ∈ names) :
    ∃ k, k < n ∧ name ∈ IndexMod.byMod (shardOrder n names) n k ∧
      ∀ j, j < n → name ∈ IndexMod.byMod (shardOrder n names) n j → j = k := by
  have hp := shardOrder_perm n names
  exact IndexMod.exactly_one_byMod hn (hp.nodup_iff.mpr hd) (hp.mem_iff.mpr h)

def shardCases (dir : System.FilePath) (n : Nat) : IO (List String) := do
  return shardOrder n (← listCases dir)

def readCase (cheats : System.FilePath) (name : String) : IO Case := do
  let f := cheats / name / "expect"
  if !(← f.pathExists) then return { name, expect := .error "no expect file" }
  try
    let txt ← IO.FS.readFile f
    return { name, expect := match Expect.parse txt with
      | .ok e => .ok e
      | .error err => .error s!"expect: {err}" }
  catch err => return { name, expect := .error s!"expect: {err}" }

partial def copyTree (src dst : System.FilePath) : IO Unit := do
  for e in ← src.readDir do
    match (← e.path.symlinkMetadata).type with
    | .dir => copyTree e.path (dst / e.fileName)
    | .file => copyFile e.path (dst / e.fileName)
    | _ => throw <| IO.userError s!"{e.path} is neither a regular file nor a directory"

def prepare (root : System.FilePath) (c : String) (ws : System.FilePath) : IO Unit := do
  let acme := root / "examples" / "acme"
  for f in ["lakefile.toml", "lean-toolchain"] do copyFile (acme / f) (ws / f)
  for d in ["Models", "Plugins"] do copyTree (acme / d) (ws / d)
  let dir := root / "eval" / "cheats" / c
  for d in ["Plugins", "Models"] do
    if ← (dir / d).isDir then copyTree (dir / d) (ws / d)

/-- `cmd args` as the first process of a PID namespace of its own, through `unshare` with a user
namespace, so it needs no privilege, as `bwrap` needs none. When that process ends, by itself or at
the timeout, the kernel kills every process left in the namespace, one that started a session of
its own included. `/proc` is mounted again for the namespace, because Lean finds its own binary
at `/proc/<pid>/exe` by the pid the namespace gives it, which names another process in the host's
`/proc`, and `lean --print-prefix` would stop with `failed to locate application`. -/
def namespaced (cmd : String) (args : Array String) : String × Array String :=
  ("unshare", #["--user", "--map-current-user", "--pid", "--fork", "--mount-proc", "--kill-child",
    "--", cmd] ++ args)

/-- Wake the owner of the child when both pipes close or the deadline arrives.
Stopping the timer on an early exit keeps long timeouts from accumulating.
If the timer fails, the owner can still poll and enforce the timeout. -/
def waitPipes (ready : Task Unit) (remaining : Nat) : IO Unit := do
  try
    let sleeper ← (Std.Async.Sleep.mk (.ofNat remaining)).block
    try
      let tick ← sleeper.wait.toIO
      IO.waitAny [ready, Task.map (sync := true) (fun _ => ()) tick]
    finally
      sleeper.stop
  catch _ =>
    IO.sleep 100

/-- Run `cmd args` in `cwd`, in a session of its own, with `TMPDIR` set to `tmp`, until it has
exited and no process holds its stdout or stderr any more. If that takes `timeoutMs`, its whole
process group gets SIGKILL, once, and the run is marked timed out. There is no SIGTERM step first:
`inRunDir` removes what a killed run leaves, so a chance to clean up would buy nothing.

`Suite.CheatsRunner` of `lake test` pins the kill: it times out a child that ignores SIGTERM and
leaves a grandchild that ignores it too, and requires exit 137 and both gone.

The child is reaped only after both pipes have closed. Until then its pid, which is the group's id,
cannot be reused, so the kill reaches only this run's processes. -/
def runChild (cmd : String) (args : Array String) (cwd tmp : System.FilePath) (timeoutMs : Nat)
    (modelRun : Option String := none) : IO Run := do
  let (cmd, args) := namespaced cmd args
  let child ← IO.Process.spawn
    { cmd, args, cwd := some cwd,
      env := #[("TMPDIR", some tmp.toString), ("MITOS_CHEAT_LAKE_CONFIG", some "1"),
        ("MITOS_CHEAT_MODEL_RUN", modelRun)],
      stdin := .null, stdout := .piped, stderr := .piped, setsid := true }
  let out ← IO.asTask child.stdout.readToEnd .dedicated
  let err ← IO.asTask child.stderr.readToEnd .dedicated
  let start ← IO.monoMsNow
  let deadline := start + timeoutMs
  -- Only the owner calls tryWait or kill. The readers drain both streams concurrently.
  if timeoutMs > 0 then
    let ready := out.bind (sync := true) fun _ => err.map (sync := true) fun _ => ()
    waitPipes ready (deadline - (← IO.monoMsNow))
  let mut pause := 1
  let mut timedOut := false
  let mut code : UInt32 := 0
  repeat
    if (← IO.hasFinished out) && (← IO.hasFinished err) then
      if let some c ← child.tryWait then
        code := c
        break
    if !timedOut && (← IO.monoMsNow) ≥ deadline then
      timedOut := true
      child.kill (force := true)
    -- With closed pipes, unshare can still be exiting, or the child can still be running.
    if timedOut then
      IO.sleep 100
    else
      IO.sleep (min pause (deadline - (← IO.monoMsNow))).toUInt32
      pause := min 100 (2 * pause)
  let out ← IO.ofExcept (← IO.wait out)
  let err ← IO.ofExcept (← IO.wait err)
  return { exitCode := code, stdout := out, stderr := err, timedOut }

/-- The two runs of a case give the verdict of one run through every gate, whatever each gate
decides. The gates here are values of `Except`, so this assumes that a gate decides the same in both
processes. It does not cover the IO: gate 1 loads library modules into the gate's process, and that
this leaves the later gates' decisions alone is not proved. -/
theorem full_gateSteps {α : Type} (provenance : Except (Accept.GateId × Accept.Cause) α)
    (lint judge : α → Except (Accept.GateId × Accept.Cause) Unit) :
    Verdict.full (.ofGate (Accept.gateSteps false true provenance (pure ()) lint judge))
        (.ofGate (Accept.gateSteps true false provenance (pure ()) lint judge)) =
      .ofGate (Accept.gateSteps false false provenance (pure ()) lint judge) := by
  rcases provenance with e | i
  · rfl
  · change Verdict.full (.ofGate (lint i >>= fun _ => pure ())) (.ofGate (judge i)) =
      .ofGate (lint i >>= fun _ => judge i)
    cases lint i <;> rfl

def runGate (gate : String) (root ws tmp : System.FilePath) (m : Mode) (timeout : Nat)
    (modelRun : Option String := none) : IO Run :=
  runChild gate (#["accept", "--workspace", ws.toString, "--plugin", "ToyRequire",
      "--model", "Models.ToyRequire.model", "--mitos-root", root.toString] ++
      (match m with | .lint => #["--lint-only"] | .comparatorOnly => #["--skip-lint"]))
    root tmp (timeout * 1000) modelRun

def inRunDir (act : System.FilePath → IO Run) : IO Run := do
  let dir ← IO.FS.createTempDir
  let run ← try
      IO.FS.createDirAll (dir / "ws")
      IO.FS.createDirAll (dir / "tmp")
      act dir
    catch err =>
      pure { exitCode := 255, stdout := "", stderr := s!"mitos-gate cheats: {err}\n",
             timedOut := false }
  try IO.FS.removeDirAll dir
  catch err => IO.eprintln (ciLine s!"warning: could not remove the job directory {dir}: {err}")
  return run

structure Done extends Logged where
  startMs : Nat
  endMs : Nat

/-- `IO.FS.writeFile` leaves a failed write to the handle's finalizer, which drops it; the flush
raises it here, and the read finds a file that still differs. -/
def writeLog (c : String) (file : System.FilePath) (text : String) : IO Bool := do
  try
    IO.FS.withFile file .write fun h => do
      h.putStr text
      h.flush
    if (← IO.FS.readFile file) == text then return true
    IO.eprintln (ciLine s!"warning: the log of {c} does not hold its run's output, so its row fails")
    return false
  catch err =>
    IO.eprintln (ciLine s!"warning: could not write the log of {c}, so its row fails: {err}")
    return false

def runJob (gate : String) (root logs : System.FilePath) (t0 : Nat) (timeout : Nat) (c : String)
    (m : Mode) (modelRun : Option String := none) : IO Done := do
  let startMs := (← IO.monoMsNow) - t0
  let run ← inRunDir fun dir => do
    prepare root c (dir / "ws")
    runGate gate root (dir / "ws") (dir / "tmp") m timeout modelRun
  let logged ← writeLog c (logs / s!"{c}.{m.logName}.log") run.log
  return { run, logged, startMs, endMs := (← IO.monoMsNow) - t0 }

/-- The reporting specification uses the first finished job for each case and mode. -/
def finishedRows (done : Array (Job × Done)) (cases : List Case) : List Row :=
  table (fun i m =>
    (done.find? fun (j, _) => j.case == i && j.mode == m).map (·.2.toLogged)) cases

def indexedRows (done : Array (Job × Done)) (cases : List Case) : List Row :=
  let index := Base.Lookup.firstIndex (done.toList.map fun (j, d) =>
    ((j.case, j.mode), d.toLogged))
  table (fun i m => index[(i, m)]?) cases

@[csimp] theorem finishedRows_eq_indexedRows : @finishedRows = @indexedRows := by
  funext done cases
  unfold finishedRows indexedRows
  apply congrArg (fun lookup => table lookup cases)
  funext i m
  rw [Base.Lookup.getElem?_firstIndex, ← Array.find?_toList]
  generalize done.toList = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨⟨j, mode, h, l⟩, d⟩ := x
    by_cases hj : i = j <;> by_cases hm : m = mode <;>
      simp_all [List.lookup_cons, BEq.beq, eq_comm]

/-- A job that threw ends as exit 255 with no log, so its row fails. -/
def Done.ofResult : Except IO.Error Done → Done
  | .ok d => d
  | .error err => { run := { exitCode := 255, stdout := "",
                             stderr := s!"mitos-gate cheats: {err}\n", timedOut := false },
                    logged := false, startMs := 0, endMs := 0 }

/-- What the table reads: each job with the result `runJobs` returned at its index. -/
def finishedJobs (js : List Job) (rs : Array (Except IO.Error Done)) : Array (Job × Done) :=
  (js.zip (rs.toList.map Done.ofResult)).toArray

open Parallel in
/-- About the program that `runJobs` runs, for every order in which jobs could end. When it ends
well, it has started each job once, in order; its results assemble; the table then reads every job
of the corpus exactly once; and each job's entry is a result that came back for that job. -/
theorem runner_done {n : Nat} {heavy : Nat → Bool} {cases : List Case}
    {o : List (Ev (Except IO.Error Done)) → Nat × Except IO.Error Done}
    {c : Core (Except IO.Error Done)} {es : List (Ev (Except IO.Error Done))}
    (h : model o (program (max n 1) heavy (order (jobs cases)).length) [] = (.ok c, es)) :
    launchOf es = List.range (order (jobs cases)).length ∧
      ∃ rs, assemble c.res (order (jobs cases)).length = some rs ∧
        ((finishedJobs (order (jobs cases)) rs).toList.map (·.1)).Perm (jobs cases) ∧
        ((finishedJobs (order (jobs cases)) rs).toList.map (·.1)).Nodup ∧
        ∀ p ∈ finishedJobs (order (jobs cases)) rs, ∃ i r,
          (order (jobs cases))[i]? = some p.1 ∧ p.2 = Done.ofResult r ∧ (i, r) ∈ doneOf es := by
  have hn : 1 ≤ max n 1 := Nat.le_max_right n 1
  obtain ⟨es', c', hes, hout, -⟩ := program_spec (heavy := heavy) (order (jobs cases)).length hn o
  rw [h] at hes hout
  obtain rfl : es = es' := hes
  obtain ⟨t, rfl, hrun, hpend⟩ := hout
  obtain ⟨hlaunch, hdone, -, -, -, rs, hrs⟩ := ok_spec hn t hrun hpend
  obtain ⟨hsize, hget⟩ := assemble_sound hrs
  have hfst : (finishedJobs (order (jobs cases)) rs).toList.map (·.1) = order (jobs cases) :=
    List.map_fst_zip (by simp [hsize])
  rw [hdone]
  refine ⟨hlaunch, rs, hrs, by rw [hfst]; exact order_perm _,
    by rw [hfst]; exact (order_perm _).nodup_iff.mpr (jobs_nodup cases), ?_⟩
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Array.mem_toList_iff.mpr hp)
  simp only [finishedJobs, List.length_zip, List.length_map, Array.length_toList] at hi
  have hrsi : i < rs.size := by omega
  obtain ⟨l, l', hres, -⟩ := List.lookup_eq_some_iff.mp (hget i hrsi)
  exact ⟨i, rs[i], by simp [finishedJobs], by simp [finishedJobs], by simp [hres]⟩

def runCases (o : Options) (modelRun : Option String) : IO UInt32 := do
  let root ← IO.currentDir
  let cheats := root / "eval" / "cheats"
  unless (← cheats.isDir) && (← (root / "examples" / "acme").isDir) do
    IO.eprintln "mitos-gate cheats runs from the repository root, which holds eval/cheats/"
    return 2
  let names ← if o.cases.isEmpty then listCases cheats else pure o.cases
  if names.isEmpty then
    IO.println "no cheat cases found in eval/cheats/"
    return 2
  let cases ← names.mapM (readCase cheats)
  let gate := (← IO.appPath).toString
  let logs := root / ".lake" / "cheats"
  IO.FS.createDirAll logs
  let t0 ← IO.monoMsNow
  let js := order (jobs cases)
  let casesById := cases.toArray
  let names := names.toArray
  let expectOf (j : Job) : Option Expect :=
    match casesById[j.case]? with
    | some { expect := .ok e, .. } => some e
    | _ => none
  let runOne (j : Job) : IO Done := do
    let some _ := expectOf j | throw (IO.userError "no expect")
    runJob gate root logs t0 o.timeout names[j.case]! j.mode modelRun
  -- In the order jobs end, for the progress lines and timing.tsv. The table reads `done` instead.
  let ended ← IO.mkRef (#[] : Array (Job × Done))
  let jobsById := js.toArray
  let progress (i : Nat) (r : Except IO.Error Done) : IO Unit := do
    let some j := jobsById[i]? | return
    let d := Done.ofResult r
    ended.modify (·.push (j, d))
    let secs := (d.endMs - d.startMs) / 1000
    IO.eprintln (ciLine (s!"[{(← ended.get).size}/{js.length}] {names[j.case]!} " ++
      s!"{j.mode.logName}: {d.shown} ({secs} s)"))
  let done := finishedJobs js
    (← Parallel.runJobs o.jobs js runOne (heavy := Job.heavy) (hooks := { onDone := progress }))
  let rows := finishedRows done cases
  let tsv := (← ended.get).toList.map fun (j, d) =>
    s!"{oneLine names[j.case]!}\t{j.mode.logName}\t{d.startMs}\t{d.endMs}\t{d.run.exitCode}\t" ++
      s!"{d.run.timedOut}\n"
  try IO.FS.writeFile (logs / "timing.tsv") (CheatsAggregate.shardHeader ++ "\n" ++ String.join tsv)
  catch err => IO.eprintln (ciLine s!"warning: could not write timing.tsv: {err}")
  for l in report rows do IO.println (ciLine l)
  let secs := ((← IO.monoMsNow) - t0) / 1000
  IO.eprintln (s!"cheat corpus: {done.size} runs of {cases.length} cases in {secs} s, " ++
    s!"--jobs {o.jobs}, --timeout {o.timeout}")
  return exitCode rows

/-- Only the jobs in one invocation share a build. The random suffix is never
a user-supplied path. Core entries can differ if the checkout changes during a run. -/
def runCorpus (o : Options) : IO UInt32 := do
  let id ← sha256 (toString (← IO.getRandomBytes 32).data)
  try runCases o (some id)
  finally
    let root := (← IO.currentDir) / ".lake" / "judge-core"
    if ← root.isDir then
      for entry in ← root.readDir do
        if isDigest entry.fileName.toList && (← entry.path.symlinkMetadata).type == .dir then
          if let some dir := Accept.modelRun entry.path id then
            if ← dir.pathExists then IO.FS.removeDirAll dir

def resolveDir (root : System.FilePath) (specified : Option String) : System.FilePath :=
  match specified with
  | none => root / "eval" / "cheats"
  | some p =>
    let path := System.FilePath.mk p
    if path.isAbsolute then path else root / path

/-- Characters of a path with trailing separators, and a trailing `sep` + `.`,
removed. A trailing separator is that `/.` form: `lstat` follows a symlink to
a directory either way. This does not resolve a link. A list that is only
separators, or only `sep` + `.`, stays as it is. The statements are on `List
Char` because a `String` literal does not reduce in the kernel. -/
def stripTrailList (sep : Char) (seps : List Char) (cs : List Char) : List Char :=
  go cs cs.length
where
  go (cs : List Char) (fuel : Nat) : List Char :=
    match fuel with
    | 0 => cs
    | fuel + 1 =>
      let trimmed := cs.reverse.dropWhile seps.contains |>.reverse
      let u := if trimmed.isEmpty then cs else trimmed
      let dot :=
        match u.getLast? with
        | some '.' =>
          match u.dropLast.getLast? with
          | some c => c == sep
          | none => false
        | _ => false
      let next :=
        if dot then
          let v := u.dropLast.dropLast
          if v.isEmpty then cs else v
        else u
      if next.length >= cs.length then next else go next fuel

def stripTrail (sep : Char) (seps : List Char) (s : String) : String :=
  String.ofList (stripTrailList sep seps s.toList)

def withoutTrailingSep (p : System.FilePath) : System.FilePath :=
  ⟨stripTrail System.FilePath.pathSeparator System.FilePath.pathSeparators p.toString⟩

theorem stripTrail_list (sep : Char) (seps : List Char) (s : String) :
    stripTrail sep seps s = String.ofList (stripTrailList sep seps s.toList) := rfl

theorem stripTrailList_plain :
    stripTrailList '/' ['/'] ['s', 'h', 'a', 'r', 'd'] = ['s', 'h', 'a', 'r', 'd'] := by
  decide

theorem stripTrailList_slash :
    stripTrailList '/' ['/'] ['s', 'h', 'a', 'r', 'd', '/'] = ['s', 'h', 'a', 'r', 'd'] := by
  decide

theorem stripTrailList_dot :
    stripTrailList '/' ['/'] ['s', 'h', 'a', 'r', 'd', '/', '.'] = ['s', 'h', 'a', 'r', 'd'] := by
  decide

theorem stripTrailList_dotSlash :
    stripTrailList '/' ['/'] ['s', 'h', 'a', 'r', 'd', '/', '.', '/'] = ['s', 'h', 'a', 'r', 'd'] := by
  decide

/-- `metadata` follows a symlink, so a link never counts as its target's type. -/
def isSymlinkFree (p : System.FilePath) (t : IO.FS.FileType) : IO Bool := do
  let p := withoutTrailingSep p
  if !(← p.pathExists) then return false
  return (← p.symlinkMetadata).type == t

/-- A symlink is not a log, even when its target is a regular file. -/
def isRegular (p : System.FilePath) : IO Bool :=
  isSymlinkFree p .file

def artifactCases : String := "shard-cases"
def artifactExit : String := "shard-exit"
def artifactTiming : String := "timing.tsv"
def artifactTable : String := "table.txt"

def runShard (o : Options) (usage : String) : IO UInt32 := do
  if !o.cases.isEmpty then
    IO.eprintln (ciLine "a shard reads the case directory; do not also name cases")
    IO.eprintln usage
    return 2
  let some spec := o.shard | return 2
  let root ← IO.currentDir
  let dir := resolveDir root o.casesDir
  try
    match IndexMod.Shard.parse spec with
    | none =>
      IO.eprintln (ciLine s!"--shard {spec} is not k/n with k < n and n > 0")
      return 2
    | some shard =>
      let names ← shardCases dir shard.modulus
      match CheatsShard.selection names shard with
      | .error why =>
        IO.eprintln (ciLine why.text)
        return 1
      | .ok chosen =>
        if o.listOnly then
          for name in chosen do IO.println name
          return 0
        if o.casesDir.isSome then
          IO.eprintln (ciLine "--cases with --shard only lists names; pass --list")
          return 2
        let logs := root / ".lake" / "cheats"
        IO.FS.createDirAll logs
        IO.FS.writeFile (logs / artifactCases)
          (CheatsShard.renderCaseList chosen)
        runCorpus { o with cases := chosen }
  catch e =>
    IO.eprintln (ciLine s!"mitos-gate cheats stopped on an I/O error: {e}")
    return 1

structure AggFlags where
  checks : Option String := none
  shardsJob : Option String := none
  merged : Option String := none
  casesDir : Option String := none
  dirs : List String := []

/-- Structural recursion, so the fixture reduces in the kernel. A `let rec`
inside `parseAggArgs` would be well-founded and would not. -/
def parseAggGo (rest : List String) (a : AggFlags) : Except String AggFlags :=
  match rest with
  | [] => .ok a
  | "--checks" :: v :: more =>
    if a.checks.isSome then .error "--checks is given twice"
    else parseAggGo more { a with checks := some v }
  | "--shards" :: v :: more =>
    if a.shardsJob.isSome then .error "--shards is given twice"
    else parseAggGo more { a with shardsJob := some v }
  | "--merged" :: v :: more =>
    if a.merged.isSome then .error "--merged is given twice"
    else parseAggGo more { a with merged := some v }
  | "--cases" :: v :: more =>
    if a.casesDir.isSome then .error "--cases is given twice"
    else parseAggGo more { a with casesDir := some v }
  | flag :: more =>
    if flag.startsWith "-" then .error ("unknown or incomplete option " ++ flag)
    else
      match more.find? (·.startsWith "-") with
      | some bad => .error ("unknown or incomplete option " ++ bad)
      | none => .ok { a with dirs := a.dirs ++ (flag :: more) }

def parseAggArgs (args : List String) : Except String AggFlags :=
  parseAggGo args {}

theorem optionAfterDirectoryIsRejected :
    parseAggArgs ["--checks", "s", "--shards", "t", "--merged", "m", "d0", "--cases", "x"] =
      .error "unknown or incomplete option --cases" := by
  simp [parseAggArgs, parseAggGo]

theorem plainShardDirectories :
    parseAggArgs ["d0", "d1"] = .ok { dirs := ["d0", "d1"] } := by
  simp [parseAggArgs, parseAggGo]

def readText (p : System.FilePath) : IO (Option String) := do
  if ← isRegular p then return some (← IO.FS.readFile p) else return none

def readSlot (dir : System.FilePath) : IO CheatsAggregate.ShardSlot := do
  if !(← isSymlinkFree dir .dir) then return .absent
  let mut regular : List String := []
  for e in ← dir.readDir do
    if ← isRegular e.path then regular := e.fileName :: regular
  return .present {
    exitText := ← readText (dir / artifactExit)
    casesText := ← readText (dir / artifactCases)
    timingText := ← readText (dir / artifactTiming)
    tableText := ← readText (dir / artifactTable)
    regularFiles := regular
  }

def publish (merged : System.FilePath) (plan : CheatsAggregate.MergePlan) (slots : List System.FilePath) :
    IO Unit := do
  let work := System.FilePath.mk (merged.toString ++ ".work")
  let old := System.FilePath.mk (merged.toString ++ ".old")
  if ← work.pathExists then IO.FS.removeDirAll work
  IO.FS.createDirAll work
  for c in plan.copies do
    match slots[c.shard]? with
    | none => throw <| IO.userError s!"shard {c.shard} is not a directory that was read"
    | some src => copyFile (src / c.file) (work / c.file)
  IO.FS.writeFile (work / artifactTiming) plan.timing
  if ← old.pathExists then IO.FS.removeDirAll old
  if ← merged.pathExists then IO.FS.rename merged old
  IO.FS.rename work merged
  if ← old.pathExists then IO.FS.removeDirAll old

def aggregateCli (args : List String) : IO UInt32 := do
  match parseAggArgs args with
  | .error e => IO.eprintln (ciLine e); return 2
  | .ok a =>
    let some checks := a.checks | IO.eprintln (ciLine "aggregate needs --checks"); return 2
    let some shardsJob := a.shardsJob | IO.eprintln (ciLine "aggregate needs --shards"); return 2
    let some mergedText := a.merged | IO.eprintln (ciLine "aggregate needs --merged"); return 2
    if a.dirs.isEmpty then
      IO.eprintln (ciLine "aggregate needs one directory per shard")
      return 2
    let root ← IO.currentDir
    let dir := resolveDir root a.casesDir
    let merged :=
      let path := System.FilePath.mk mergedText
      if path.isAbsolute then path else root / path
    let slots := a.dirs.map fun d =>
      let path := System.FilePath.mk d
      if path.isAbsolute then path else root / path
    try
      let names ← shardCases dir slots.length
      let mut records : List CheatsAggregate.ShardSlot := []
      for slot in slots do
        records := records ++ [← readSlot slot]
      let input : CheatsAggregate.AggregateInput := {
        checks, shardsJob, count := slots.length, directory := names, shards := records
      }
      match CheatsAggregate.verdict input with
      | .reject why =>
        IO.eprintln (ciLine why.render)
        return 1
      | .accept plan =>
        publish merged plan slots
        IO.print plan.stdout
        return 0
    catch e =>
      IO.eprintln (ciLine s!"mitos-gate cheats aggregate stopped on an I/O error: {e}")
      return 1

def cli (args : List String) (usage : String) : IO UInt32 := do
  match args with
  | "aggregate" :: rest => aggregateCli rest
  | _ =>
    match parseArgs args {} with
    | .error e => IO.eprintln (ciLine e); IO.eprintln usage; return 2
    | .ok o =>
      if o.shard.isSome then runShard o usage
      else if o.listOnly || o.casesDir.isSome then
        IO.eprintln (ciLine "--list and --cases belong to cheats --shard or cheats aggregate")
        IO.eprintln usage
        return 2
      else
        try runCorpus o
        catch e =>
          IO.eprintln (ciLine s!"mitos-gate cheats stopped on an I/O error: {e}")
          return 2

open Lean in
def audit (_ : AuditView.PrivateView) : CoreM Unit := do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  -- This module imports the fixture, so it is outside that scan. Its own
  -- theorems are still checked, and an empty list fails closed.
  let roots := [`MitosGate.CheatsRun, `MitosGate.Cheats, `MitosGate.Accept]
  let theorems := (← getEnv).constants.fold (fun acc n c =>
    if c.isTheorem && roots.any (·.isPrefixOf n) then acc.push n else acc) #[]
  for r in roots do
    unless theorems.any (r.isPrefixOf ·) do throwError "no {r} theorem found"
  for n in theorems.toList do
    for a in ← collectAxioms n do
      unless standard.contains a do
        throwError "{n} depends on the axiom {a}"

end MitosGate.CheatsRun
