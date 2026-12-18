module

public import MitosRun.ResultCache
public import MitosRun.Git
public import Std.Data.HashSet
public import Std.Data.HashMap

@[expose] public section

/-!
Graph construction from pinned repositories. Gather all accepted plugins' inputs, run them,
check the pins, then assemble the graph with the pure definitions in MitosRun.Graph.
-/

namespace MitosRun

open Mitos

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
  resultCache : Option System.FilePath := none
  jobs : Nat := 4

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
by one batch call of git (`readBlobs`); a missing object aborts the run and names the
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
  let reuse ← a.resultCache.mapM fun dir => do
    let gate ← ResultCache.digest s.gate
    let runner ← ResultCache.digest (← IO.appPath)
    return (dir / "mitos-results-v1", gate ++ " " ++ runner)
  for ((plugin, record), (srcs, skips)) in plugins.zip files do
    let extract := fun inputs => runAll s plugin inputs a.jobs
    let rows ← timed s!"run {plugin}" <| match reuse with
      | none => extract srcs
      | some (dir, binaries) => ResultCache.run dir s.work plugin record binaries srcs extract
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

end MitosRun
