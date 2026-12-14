module

public import MitosRun.Providers
public import MitosRun.Git
public import Std.Data.HashSet
public import Std.Data.HashMap

@[expose] public section

/-!
`mitos-run graph`'s arguments and its run, phase by phase. Every phase that can fail before the
graph is built aborts (exit 2, nothing written); a file the workers end badly, or marks refused, or
a reading `admit` refuses, or a pinned file that differs, or pinned pairs that differ from
`--expect`, finish the run with exit 1. `graphPhases` is `gather` (IO) and then `assemble` (pure,
`MitosRun.Graph`), and keeps no decision of its own.
-/

namespace MitosRun

open Mitos

/-! ## Arguments -/

structure Args where
  repos : System.FilePath
  out : System.FilePath
  workspace : System.FilePath := "examples/acme"
  mitosRoot : System.FilePath := "."
  gate : Option System.FilePath := none
  clones : Option System.FilePath := none
  pinned : Option System.FilePath := none
  expect : Option System.FilePath := none
  workerCache : Option System.FilePath := none

def flagNames : List String :=
  ["--repos", "--out", "--workspace", "--mitos-root", "--gate", "--clones", "--pinned", "--expect",
    "--worker-cache"]

/-- `--flag value` pairs: each flag one of `flagNames`, each at most once, each with a value that
is not empty and does not start with `--`. -/
def parseFlags : List String → List (String × String) → Except String (List (String × String))
  | [], acc => .ok acc.reverse
  | [f], _ => .error s!"{f} needs a value"
  | f :: v :: rest, acc =>
    if !flagNames.contains f then .error s!"unknown argument {f}"
    else if acc.any (·.1 == f) then .error s!"{f} is given twice"
    else if v.isEmpty || v.startsWith "--" then .error s!"{f} needs a value"
    else parseFlags rest ((f, v) :: acc)

def usage : String :=
  "usage: mitos-run graph --repos <tsv> --out <dir> [--workspace <dir>] [--mitos-root <dir>] \
    [--gate <exe>] [--clones <dir>] [--pinned <corpus> [--expect <tsv>]] [--worker-cache <dir>] \
    | mitos-run providers <graph.json>"

def parseArgs : List String → Except String Args
  | "graph" :: rest => do
    let kv ← parseFlags rest []
    let get (f : String) : Option System.FilePath := (kv.lookup f).map System.FilePath.mk
    let some repos := get "--repos" | throw "--repos is required"
    let some out := get "--out" | throw "--out is required"
    if (get "--expect").isSome && (get "--pinned").isNone then throw "--expect needs --pinned"
    return { repos, out, workspace := (get "--workspace").getD "examples/acme",
             mitosRoot := (get "--mitos-root").getD ".", gate := get "--gate",
             clones := get "--clones", pinned := get "--pinned", expect := get "--expect",
             workerCache := get "--worker-cache" }
  | _ => .error usage

/-! ## The run -/

abbrev RunM := ExceptT String IO

def orAbort {α : Type} (ctx : String) : Except String α → RunM α
  | .ok a => pure a
  | .error e => throw s!"{ctx}: {e}"

/-- An IO step that can fail: its failure aborts the run, with `ctx` in front. -/
def step {α : Type} (ctx : String) (x : IO (Except String α)) : RunM α := do
  orAbort ctx (← (ExceptT.lift x : RunM (Except String α)))

/-- The phase's name and its time, on standard error. -/
def timed {α : Type} (name : String) (x : RunM α) : RunM α := do
  let t0 ← IO.monoMsNow
  let r ← x
  let t1 ← IO.monoMsNow
  IO.eprintln s!"mitos-run: phase {name}: {t1 - t0} ms"
  return r

/-! ### Chosen paths -/

/-- The paths to ask `extract select` about: each askable path once, in byte order. -/
def askPaths (xs : List String) : List String :=
  (Std.HashSet.ofList (xs.filter askable)).toList.mergeSort fun a b => decide (a ≤ b)

theorem askPaths_nodup (xs : List String) : (askPaths xs).Nodup := by
  unfold askPaths
  rw [(List.mergeSort_perm _ _).nodup_iff]
  have := Std.HashSet.distinct_toList (m := Std.HashSet.ofList (xs.filter askable))
  refine List.Pairwise.imp ?_ this
  intro a b h hab
  subst hab
  simp at h

theorem askPaths_mem_iff {xs : List String} {p : String} :
    p ∈ askPaths xs ↔ p ∈ xs ∧ askable p = true := by
  unfold askPaths
  rw [List.mem_mergeSort, Std.HashSet.mem_toList, Std.HashSet.mem_ofList]
  simp

/-! ### What one worker line becomes -/

/-- How the runner takes one file's line of `extract run`: the file's row and, when the worker
ended ok and its marks pass `marksProblem`, the file with its marks. -/
def judgeOne (plugin : String) (src : Source) (r : Ran) : FileRow × Option (Source × List Run.Mark) :=
  let row (e : FileEnd) : FileRow := { plugin, repo := src.repo.name, path := src.path, ends := e }
  if r.status != "ok" then (row (.ended r.status), none)
  else match marksProblem r.marks with
    | some p => (row (.refused p), none)
    | none => (row (.read r.marks.length), some (src, r.marks))

theorem judgeOne_fst_ends (plugin : String) (src : Source) (r : Ran) :
    (judgeOne plugin src r).1.ends =
      (if r.status ≠ "ok" then .ended r.status
       else match marksProblem r.marks with
         | some p => .refused p
         | none => .read r.marks.length) := by
  unfold judgeOne
  by_cases hs : r.status = "ok"
  · simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
    split <;> rfl
  · simp [hs]

theorem judgeOne_fst_file (plugin : String) (src : Source) (r : Ran) :
    ((judgeOne plugin src r).1.repo, (judgeOne plugin src r).1.path) = (src.repo.name, src.path) := by
  unfold judgeOne
  split <;> try split
  all_goals rfl

theorem judgeOne_snd_eq_some_iff {plugin : String} {src src' : Source} {r : Ran}
    {ms : List Run.Mark} :
    (judgeOne plugin src r).2 = some (src', ms) ↔
      src' = src ∧ ms = r.marks ∧ r.status = "ok" ∧ marksProblem r.marks = none := by
  unfold judgeOne
  by_cases hs : r.status = "ok"
  · simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
    split
    · rename_i hp; simp [hp]
    · rename_i hp; simp only [Option.some.injEq, Prod.mk.injEq, hp, and_true]
      exact ⟨fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩⟩
  · simp [hs]

theorem mapError_eq_ok_iff {ε ε' α : Type} {x : Except ε α} {f : ε → ε'} {a : α} :
    x.mapError f = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

/-- The paths `extract select` named, out of a worker's answer: a refusal or an unexpected exit
aborts, and the plugin is in the message. -/
def selectStep (plugin : String) (asked : List String) (c : Called) : Except String (List String) :=
  match c with
  | .refused why => .error s!"plugin {plugin}: extract select: {why}"
  | .unexpected code => .error s!"plugin {plugin}: extract select: exited {code}"
  | .ok out _ => (parseSelect plugin asked out).mapError (s!"plugin {plugin}: extract select: " ++ ·)

theorem selectStep_eq_ok_iff {plugin : String} {asked sel : List String} {c : Called} :
    selectStep plugin asked c = .ok sel ↔
      ∃ out code, c = .ok out code ∧ parseSelect plugin asked out = .ok sel := by
  cases c with
  | refused why => simp [selectStep]
  | unexpected code => simp [selectStep]
  | ok out code =>
    show (parseSelect plugin asked out).mapError _ = .ok sel ↔ _
    rw [mapError_eq_ok_iff]
    constructor
    · intro h; exact ⟨out, code, rfl, h⟩
    · rintro ⟨o, c', h1, h2⟩
      cases h1
      exact h2

theorem selectStep_refused (plugin : String) (asked : List String) (why : String) :
    selectStep plugin asked (.refused why) = .error s!"plugin {plugin}: extract select: {why}" := rfl

theorem selectStep_unexpected (plugin : String) (asked : List String) (code : UInt32) :
    selectStep plugin asked (.unexpected code) =
      .error s!"plugin {plugin}: extract select: exited {code}" := rfl

/-- The pure step after a call of `extract run`: one row per file given, in order, from the lines
the worker printed. A refusal, an unexpected exit code, lines that do not name the files given, or
an exit code that disagrees with the lines (0 with a line not `ok`, 1 with every line `ok`) abort,
and the plugin is in the message. -/
def settle (plugin : String) (srcs : List Source) (c : Called) :
    Except String (List (FileRow × Option (Source × List Run.Mark))) :=
  match c with
  | .refused why => .error s!"plugin {plugin}: extract run: {why}"
  | .unexpected code => .error s!"plugin {plugin}: extract run: exited {code}"
  | .ok out code =>
    match (parseRun (srcs.map (·.work)) out).mapError (s!"plugin {plugin}: extract run: " ++ ·) with
    | .error e => .error e
    | .ok rans =>
      if exitConsistent code rans then .ok (List.zipWith (judgeOne plugin) srcs rans)
      else .error s!"plugin {plugin}: extract run: the exit code {code} disagrees with the lines"

theorem settle_eq_ok_iff {plugin : String} {srcs : List Source} {c : Called}
    {rows : List (FileRow × Option (Source × List Run.Mark))} :
    settle plugin srcs c = .ok rows ↔ ∃ out code rans, c = .ok out code ∧
      parseRun (srcs.map (·.work)) out = .ok rans ∧ exitConsistent code rans = true ∧
      rows = List.zipWith (judgeOne plugin) srcs rans := by
  cases c with
  | refused why => simp [settle]
  | unexpected code => simp [settle]
  | ok out code =>
    cases hp : parseRun (srcs.map (·.work)) out with
    | error e =>
      simp only [settle, hp, Except.mapError, reduceCtorEq, false_iff]
      rintro ⟨o, c', rans, h1, h2, -⟩
      cases h1
      rw [hp] at h2
      cases h2
    | ok rans =>
      by_cases hc : exitConsistent code rans = true
      · simp only [settle, hp, Except.mapError, hc, ↓reduceIte, Except.ok.injEq]
        constructor
        · rintro rfl; exact ⟨out, code, rans, rfl, hp, hc, rfl⟩
        · rintro ⟨o, c', rans', h1, h2, -, h4⟩
          cases h1
          rw [hp] at h2
          cases h2
          exact h4.symm
      · simp only [settle, hp, Except.mapError, hc, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
          false_iff]
        rintro ⟨o, c', rans', h1, h2, h3, -⟩
        cases h1
        rw [hp] at h2
        cases h2
        exact hc h3

theorem settle_refused (plugin : String) (srcs : List Source) (why : String) :
    settle plugin srcs (.refused why) = .error s!"plugin {plugin}: extract run: {why}" := rfl

theorem settle_unexpected (plugin : String) (srcs : List Source) (code : UInt32) :
    settle plugin srcs (.unexpected code) = .error s!"plugin {plugin}: extract run: exited {code}" :=
  rfl

theorem zipWith_judgeOne_files (plugin : String) :
    ∀ (srcs : List Source) (rans : List Ran), srcs.length = rans.length →
      (List.zipWith (judgeOne plugin) srcs rans).map (fun r => (r.1.repo, r.1.path)) =
        srcs.map (fun s => (s.repo.name, s.path))
  | [], [], _ => rfl
  | s :: ss, r :: rs, h => by
    simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq]
    exact ⟨judgeOne_fst_file plugin s r, zipWith_judgeOne_files plugin ss rs (by simpa using h)⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem settle_files {plugin : String} {srcs : List Source} {c : Called}
    {rows : List (FileRow × Option (Source × List Run.Mark))}
    (h : settle plugin srcs c = .ok rows) :
    rows.map (fun r => (r.1.repo, r.1.path)) = srcs.map (fun s => (s.repo.name, s.path)) := by
  obtain ⟨out, code, rans, -, hp, -, rfl⟩ := settle_eq_ok_iff.1 h
  have hf := parseRun_files hp
  have hlen : srcs.length = rans.length := by
    have := congrArg List.length hf
    simpa using this.symm
  exact zipWith_judgeOne_files plugin srcs rans hlen

/-! ### The IO phases -/

/-- Where the run calls the gate and reads the workspace. -/
structure Setting where
  gate : String
  ws : System.FilePath
  root : System.FilePath
  work : System.FilePath
  /-- `extract`'s `--cache`: each plugin's worker is built once for `select` and `run`, and not at
  all when a cache that outlives the run already holds it. -/
  cache : System.FilePath

/-- One repository, fetched and listed. -/
structure Tree where
  repo : Repo
  dir : System.FilePath
  listing : Listing

def fetchAll (clones : System.FilePath) (repos : List Repo) : RunM (List Tree) :=
  repos.mapM fun r => do
    let dir ← step r.name (fetch clones r)
    let listing ← step r.name (listTree dir r)
    return { repo := r, dir, listing }

/-- The paths of `paths` that `plugin`'s model reads, by `extract select` over chunks of at most
`listBudget` bytes of paths, each given in a list file. A refused call aborts the run and names the
plugin. -/
def selectAll (s : Setting) (plugin : String) (paths : List String) : RunM (List String) := do
  let mut sel : Array String := #[]
  for c in chunks listBudget listCost paths do
    let called ← select s.gate s.ws s.root s.cache plugin (s.work / s!"{plugin}.select") c
    sel := sel ++ (← orAbort "" (selectStep plugin c called)).toArray
  return sel.toList

/-- Whether git lists `e` as a regular file, whose blob the runner reads. -/
def isRegular (e : TreeEntry) : Bool := e.mode = .file || e.mode = .exec

/-- The entries of a tree whose blobs the runner reads: the regular files that some plugin
selects, in the tree's order. -/
def wanted (sels : List (Std.HashSet String)) (es : List TreeEntry) : List TreeEntry :=
  es.filter fun e => isRegular e && sels.any (·.contains e.path)

theorem mem_wanted {sels : List (Std.HashSet String)} {es : List TreeEntry} {e : TreeEntry} :
    e ∈ wanted sels es ↔ e ∈ es ∧ isRegular e ∧ ∃ sel ∈ sels, e.path ∈ sel := by
  simp [wanted, List.any_eq_true]

/-- Each plugin's files: each selected regular blob of each tree, its bytes written under
`s.work` for the worker, and the links, submodules and blobs that are over `maxBlobBytes` or not
UTF-8, which the model reads, as skips. The blobs of a tree that any plugin selects are read once,
by one `git cat-file --batch` (`readBlobs`); a missing object aborts the run and names the
repository. `read` is `readBlobs`; a test passes one that counts its calls. -/
def gatherAll (s : Setting) (sels : List (String × Std.HashSet String)) (ts : List Tree)
    (read : System.FilePath → List String → IO (Except String (List ByteArray)) := readBlobs) :
    RunM (List (List Source × List SkipRow)) := do
  let mut acc : Array (Array Source × Array SkipRow) := sels.toArray.map fun _ => (#[], #[])
  for (plugin, _) in sels do IO.FS.createDirAll (s.work / plugin)
  for t in ts do
    let want := wanted (sels.map (·.2)) t.listing.entries
    let blobs ← step t.repo.name (read t.dir (want.map (·.oid)))
    let bytesOf : Std.HashMap String ByteArray := .ofList (want.map (·.path) |>.zip blobs)
    for h : k in [0:sels.length] do
      let (plugin, sel) := sels[k]
      let (srcs, skips) := acc[k]!
      let mut srcs := srcs
      let mut skips := skips
      for e in t.listing.entries do
        if !sel.contains e.path then continue
        let skip (why : Skip) : SkipRow :=
          { plugin := some plugin, repo := t.repo.name, path := e.path, why }
        match e.mode with
        | .link => skips := skips.push (skip .link)
        | .submodule => skips := skips.push (skip .submodule)
        | .file | .exec =>
          let some bytes := bytesOf[e.path]? | throw s!"{t.repo.name}: {e.path} was not read"
          if maxBlobBytes < bytes.size then
            skips := skips.push (skip .tooLarge)
          else
            match String.fromUTF8? bytes with
            | none => skips := skips.push (skip .notUtf8)
            | some text =>
              let file := (s.work / plugin / toString srcs.size).toString
              IO.FS.writeBinFile file bytes
              srcs := srcs.push { repo := t.repo, path := e.path, text, work := file }
      acc := acc.set! k (srcs, skips)
  return acc.toList.map fun (srcs, skips) => (srcs.toList, skips.toList)

/-- `extract run` over one plugin's files, in chunks of at most `listBudget` bytes of paths, each
given in a list file; each answer goes through `settle`. -/
def runAll (s : Setting) (plugin : String) (srcs : List Source) :
    RunM (List (FileRow × Option (Source × List Run.Mark))) := do
  let mut out : Array (FileRow × Option (Source × List Run.Mark)) := #[]
  for c in chunks listBudget (fun (x : Source) => listCost x.work) srcs do
    let called ← extractRun s.gate s.ws s.root s.cache plugin (s.work / s!"{plugin}.run")
      (c.map (·.work))
    out := out ++ (← orAbort "" (settle plugin c called)).toArray
  return out.toList

/-- Each pinned file: whether the blob at its path, at its repository's commit, is byte for byte
the corpus's `cases/<case>`. -/
def checkPins (corpus : System.FilePath) (ts : List Tree) (pins : List Pinned) : RunM (List PinRow) :=
  pins.mapM fun q => do
    let some t := ts.find? (·.repo.name == q.repo.name) | throw s!"case {q.case}: no tree"
    let case ← IO.FS.readBinFile (corpus / "cases" / q.case)
    let same := (← readAt t.dir q.repo.commit q.path).any (·.data == case.data)
    return { case := q.case, repo := q.repo.name, path := q.path, same }

def readText (p : System.FilePath) : RunM String := do
  try IO.FS.readFile p catch e => throw s!"{p}: {e}"

/-- The SHA-256 of a plugin's record, in lowercase hex. -/
def recordDigest (ws : System.FilePath) (plugin : String) : RunM String := do
  let file := (ws / "accepted" / (plugin ++ ".json")).toString
  let (code, out, err) ← callProcess "sha256sum" #["--", file]
  let hex := String.ofList (out.toList.take 64)
  if code != 0 || !validOid (String.ofList (hex.toList.take 40)) || hex.length != 64 then
    throw s!"sha256sum of the record of {plugin}: {err}"
  return hex

/-- The IO phases of the run, up to what `assemble` takes; a thrown string aborts the run. -/
def gather (a : Args) : RunM Gathered := do
  let repos ← orAbort a.repos.toString (readRepos (← readText a.repos))
  let pinned ← match a.pinned with
    | none => pure []
    | some c => do
      let ps ← orAbort s!"{c}/pins.tsv" (readPins (← readText (c / "pins.tsv")))
      orAbort s!"{c}/pins.tsv" (pinJoin repos ps)
  let expected ← a.expect.mapM fun e => do orAbort e.toString (readPairs (← readText e))
  if ← a.out.pathExists then throw s!"{a.out} exists; --out takes a new directory"
  IO.FS.createDirAll a.out
  let s : Setting :=
    { gate := (a.gate.getD (a.mitosRoot / ".lake" / "build" / "bin" / "mitos-gate")).toString,
      ws := a.workspace, root := a.mitosRoot, work := a.out / "work",
      cache := a.workerCache.getD (a.out / "work" / "worker-cache") }
  let names ← step "accepted/" (acceptedPlugins a.workspace)
  let plugins ← names.mapM fun p => do return (p, ← recordDigest a.workspace p)
  let ts ← timed "fetch" (fetchAll (a.clones.getD (a.out / "clones")) repos)
  let all := ts.flatMap fun t => t.listing.entries.map fun e => (t.repo.name, e.path)
  let paths := askPaths (all.map (·.2))
  let unaskable : List SkipRow := (all.filter fun x => !askable x.2).map fun (repo, path) =>
    { plugin := none, repo, path, why := .unaskable }
  let mut judged : Array (FileRow × Option (Source × List Run.Mark)) := #[]
  let mut skipped : Array SkipRow := unaskable.toArray
  let sels ← plugins.mapM fun (plugin, _) => do
    return (plugin, Std.HashSet.ofList (← timed s!"select {plugin}" (selectAll s plugin paths)))
  let files ← timed "read blobs" (gatherAll s sels ts)
  for ((plugin, _), (srcs, skips)) in sels.zip files do
    let rows ← timed s!"run {plugin}" (runAll s plugin srcs)
    judged := judged ++ rows.toArray
    skipped := skipped ++ skips.toArray
  let pins ← match a.pinned with
    | none => pure []
    | some c => checkPins c ts pinned
  if ← s.work.pathExists then IO.FS.removeDirAll s.work
  return { repos, plugins, judged := judged.toList, skipped := skipped.toList,
           notUtf8Paths := (ts.map (·.listing.notUtf8)).sum, pins, expected, pinned }

/-- The phases of the run, up to the report. -/
def graphPhases (a : Args) : RunM Report := do
  let g ← gather a
  timed "assemble" (pure (assemble g))

/-- The text of a message with every character outside printable ASCII replaced by `?`, so that no
text a repository, a worker or git holds can steer the terminal. -/
def printable (s : String) : String :=
  s.map fun c => if 0x20 ≤ c.toNat && c.toNat ≤ 0x7e then c else '?'

theorem printable_length (s : String) : (printable s).length = s.length := by
  simp [printable, String.length_map]

/-- Write `graph.md`, then `graph.json` through a temporary file and a rename, so a partial
`graph.json` never stays. -/
def writeOutputs (out : System.FilePath) (rep : Report) : IO Unit := do
  IO.FS.writeFile (out / "graph.md") (renderMd rep)
  let tmp := out / "graph.json.tmp"
  IO.FS.writeFile tmp ((Lean.toJson (GraphJson.ofReport rep)).compress ++ "\n")
  IO.FS.rename tmp (out / "graph.json")

/-- The whole run: `.aborted` when any phase before the graph, or a write after it, fails, an IO
error included; then no `graph.json` and no `graph.md` stay. -/
def graphRun (a : Args) : IO Outcome := do
  let r ← try ExceptT.run (graphPhases a) catch e => pure (.error s!"{e}")
  match r with
  | .error why => return .aborted why
  | .ok rep =>
    try
      timed' "write" (writeOutputs a.out rep)
      return .finished rep
    catch e =>
      for f in ["graph.md", "graph.json", "graph.json.tmp"] do
        try IO.FS.removeFile (a.out / f) catch _ => pure ()
      return .aborted s!"{e}"
where
  timed' (name : String) (x : IO Unit) : IO Unit := do
    let t0 ← IO.monoMsNow
    x
    IO.eprintln s!"mitos-run: phase {name}: {(← IO.monoMsNow) - t0} ms"

/-- `mitos-run graph`: the exit code is `Outcome.exitCode`; graph.json and graph.md are written
only when the run finished. -/
def graphMain (args : List String) : IO UInt32 := do
  if let ["providers", file] := args then
    match (← (readText file).run) >>= readProviders with
    | .error why => IO.eprintln (printable why); return 2
    | .ok lines =>
      for line in lines do IO.println (printable line)
      return 0
  match parseArgs args with
  | .error e => IO.eprintln (printable e); return 2
  | .ok a =>
    let o ← graphRun a
    match o with
    | .aborted why => IO.eprintln s!"mitos-run: {printable why}"
    | .finished rep => IO.println (printable s!"mitos-run: {rep.graph.facts.length} facts, {rep.graph.evidence.length} edges, exit {o.exitCode}")
    return o.exitCode

end MitosRun
