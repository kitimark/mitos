module

public import MitosRun.ResultCache
public import MitosRun.Git
public import Std.Data.HashSet
public import Std.Data.HashMap

@[expose] public section

/-!
Graph construction from pinned repositories. Gather all plugins' inputs, run them,
check the pins, then assemble the graph with the pure definitions in MitosRun.Graph.
-/

namespace MitosRun

open Mitos
open MitosProtocol (PathClass)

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

/-- The paths of `paths` that `plugin`'s model names, with their classes, by `extract select` over chunks of at most
`listBudget` bytes of paths, each given in a list file. A refused call aborts the run and names the
plugin. -/
def selectAll (s : Setting) (plugin digest : String) (paths : List String) : RunM (List Pick) := do
  let mut sel : Array Pick := #[]
  for c in chunks listBudget listCost paths do
    let called ← select s.gate s.ws s.root s.cache plugin digest (s.work / s!"{plugin}.select") c
    sel := sel ++ (← orAbort "" (selectStep plugin c called)).toArray
  return sel.toList

/-- The emissions the model of `plugin` declares, by one call of `extract emits`. -/
def declared (s : Setting) (plugin digest : String) : RunM (List Emission) := do
  orAbort "" (emitsStep plugin
    (← extractEmits s.gate s.ws s.root s.cache plugin digest (s.work / s!"{plugin}.emits")))

/-- Whether git lists `e` as a regular file, whose blob the runner reads. -/
def isRegular (e : TreeEntry) : Bool := e.mode = .file || e.mode = .exec

/-- What one plugin's model says of the paths it names. -/
abbrev Selection := Std.HashMap String PathClass

/-- The entries of a tree whose blobs the runner reads: the regular files that some plugin's policy
reads, in the tree's order. -/
def wanted (sels : List Selection) (es : List TreeEntry) : List TreeEntry :=
  es.filter fun e => isRegular e && sels.any fun sel => sel[e.path]?.any (·.isRead)

theorem mem_wanted {sels : List Selection} {es : List TreeEntry} {e : TreeEntry} :
    e ∈ wanted sels es ↔ e ∈ es ∧ isRegular e ∧
      ∃ sel ∈ sels, ∃ c, sel[e.path]? = some c ∧ c.isRead = true := by
  simp [wanted, List.any_eq_true, Option.any_eq_true]

/-- Whether a tree entry goes to a plugin's worker, and in which role. -/
inductive Ask where
  | read (role : Role)
  | leave (why : Exclusion)
  | no
  deriving DecidableEq, Repr

def askOf (sel : Selection) (path : String) : Ask :=
  match sel[path]?.map fileClass with
  | some (.read role) => .read role
  | some (.excluded why) => .leave why
  | some .other | none => .no

/-- A path the policy excludes is accounted for and never read, and a path is read only in the role
its class gives. -/
theorem askOf_eq_iff {sel : Selection} {path : String} :
    (∀ role, askOf sel path = .read role ↔ sel[path]?.map fileClass = some (.read role)) ∧
    ∀ why, askOf sel path = .leave why ↔ sel[path]?.map fileClass = some (.excluded why) := by
  unfold askOf
  generalize sel[path]?.map fileClass = o
  rcases o with _ | (_ | _ | _) <;> simp

/-- Decode the selected bytes once even when several plugins need this path. -/
def decodeBlob (bytes : ByteArray) : Except Skip String :=
  if maxBlobBytes < bytes.size then .error .tooLarge
  else match String.fromUTF8? bytes with
    | none => .error .notUtf8
    | some text => .ok text

theorem decodeBlob_ok {bytes : ByteArray} {text : String} :
    decodeBlob bytes = .ok text ↔ bytes.size ≤ maxBlobBytes ∧ String.fromUTF8? bytes = some text := by
  unfold decodeBlob
  split
  · simp [show ¬ bytes.size ≤ maxBlobBytes by omega]
  · cases String.fromUTF8? bytes <;> simp [show bytes.size ≤ maxBlobBytes by omega]

/-- Staging the decoded source preserves the exact bytes returned by Git. -/
theorem decodeBlob_bytes (b : ByteArray) (t : String) (h : decodeBlob b = .ok t) :
    t.toUTF8 = b := by
  have he := (decodeBlob_ok.mp h).2
  unfold String.fromUTF8? at he
  split at he
  · cases he
    rfl
  · contradiction

/-- What one plugin's selection gave: the files for its worker, the gaps and the exclusions. -/
structure Files where
  sources : Array Source := #[]
  skipped : Array SkipRow := #[]
  excluded : Array ExcludedRow := #[]

/-- One numbered path per selected regular input, shared by all plugins. The graph
driver delays writes until a worker needs the bytes. Direct callers can request the
materialized inputs as before. A missing Git object still aborts before extraction. -/
def gatherAll (s : Setting) (sels : List (String × Selection)) (ts : List Tree)
    (read : System.FilePath → List String → IO (Except String (List ByteArray)) := readBlobs)
    (stage : Bool := true) : RunM (List Files) := do
  let mut acc : Array Files := sels.toArray.map fun _ => {}
  let dir := s.work / "blobs"
  IO.FS.createDirAll dir
  let mut next := 0
  for t in ts do
    let want := wanted (sels.map (·.2)) t.listing.entries
    let blobs ← step t.repo.name (read t.dir (want.map (·.oid)))
    unless want.length == blobs.length do throw s!"{t.repo.name}: wrong number of Git blobs"
    let mut byPath : Std.HashMap String (Except Skip (String × String)) := {}
    for e in want, bytes in blobs do
      match decodeBlob bytes with
      | .error why => byPath := byPath.insert e.path (.error why)
      | .ok text =>
        let file := dir / toString next
        next := next + 1
        if stage then IO.FS.writeBinFile file bytes
        byPath := byPath.insert e.path (.ok (text, file.toString))
    for h : k in [0:sels.length] do
      let (plugin, sel) := sels[k]
      let mut got := acc[k]?.getD {}
      for e in t.listing.entries do
        let role ← match askOf sel e.path with
          | .read role => pure role
          | .leave why => do
            got := { got with
              excluded := got.excluded.push { plugin, repo := t.repo.name, path := e.path, why } }
            continue
          | .no => continue
        let row ← match e.mode with
          | .link => pure (.error Skip.link)
          | .submodule => pure (.error Skip.submodule)
          | .file | .exec => do
            let some row := byPath[e.path]? | throw s!"{t.repo.name}: {e.path} was not read"
            pure row
        match row with
        | .ok (text, work) =>
          let src : Source := { repo := t.repo, path := e.path, text, work, role }
          got := { got with sources := got.sources.push src }
        | .error why =>
          got := { got with skipped :=
            got.skipped.push { plugin := some plugin, repo := t.repo.name, path := e.path, why } }
      acc := acc.set! k got
  return acc.toList

/-- A work name belongs to one numbered blob. Plugin execution is sequential, so
the next plugin can use the same immutable file. The gate runs only after staging. -/
def stageOnce (written : IO.Ref (Std.HashSet String)) (sources : List Source) : IO Unit := do
  let mut seen ← written.get
  for src in sources do
    unless seen.contains src.work do
      IO.FS.writeBinFile src.work src.text.toUTF8
      seen := seen.insert src.work
  written.set seen

/-- Hash each selected input once before deciding which ones need files. -/
def contentKeys (written : IO.Ref (Std.HashSet String)) (inputs : List Source)
    (stream : List Source → IO (List String) := ResultCache.streamHashes) :
    IO (Std.HashMap String String) := do
  let srcs := firstBy (·.work) inputs
  let ds ← try stream srcs catch _ =>
    IO.eprintln "mitos-run: streaming SHA-256 unavailable, hashing staged files"
    stageOnce written srcs
    ResultCache.hashes (srcs.map (·.work))
  return .ofList ((srcs.map (·.work)).zip ds)

/-- Only successful marks from the same bytes may be shared. Reattach them to
the current source. Keep a failed first row and send its duplicates to the gate. -/
def duplicateSlot (plugin : Plugin) (src : Source) (rep : Source) (row : ResultCache.Row) :
    Option ResultCache.Row := do
  guard (src.text == rep.text)
  if src.work == rep.work then return row
  let some (_, ms) := row.2 | none
  guard (ResultCache.reusable plugin.emits src ms)
  return judgeOne plugin src ⟨src.work, "ok", ms⟩

theorem duplicateSlot_same_bytes {plugin : Plugin} {src rep : Source} {row got : ResultCache.Row}
    (h : duplicateSlot plugin src rep row = some got) : src.text = rep.text := by
  by_contra ne
  simp [duplicateSlot, ne] at h

/-- A different path receives only reusable marks, judged against its own source. -/
theorem duplicateSlot_copy {plugin : Plugin} {src rep : Source} {row got : ResultCache.Row}
    (ne : src.work ≠ rep.work) (h : duplicateSlot plugin src rep row = some got) :
    ∃ original ms, row.2 = some (original, ms) ∧ ResultCache.reusable plugin.emits src ms ∧
      got = judgeOne plugin src ⟨src.work, "ok", ms⟩ := by
  have eq := duplicateSlot_same_bytes h
  cases hx : row.2 with
  | none => simp [duplicateSlot, eq, ne, hx] at h
  | some x =>
    obtain ⟨orig, ms⟩ := x
    by_cases ok : ResultCache.reusable plugin.emits src ms
    · simp [duplicateSlot, eq, ne, hx, ok] at h
      exact ⟨orig, ms, rfl, ok, h.symm⟩
    · simp [duplicateSlot, eq, ne, hx, ok] at h

/-- Marks shared between two paths keep each path's own source, so its repository, path and role. -/
theorem duplicateSlot_own_source {plugin : Plugin} {src rep s : Source} {row got : ResultCache.Row}
    {ms : List Run.Mark} (ne : src.work ≠ rep.work)
    (h : duplicateSlot plugin src rep row = some got) (hs : got.2 = some (s, ms)) : s = src := by
  obtain ⟨_, _, _, _, rfl⟩ := duplicateSlot_copy ne h
  exact (judgeOne_snd_eq_some_iff.1 hs).1

/-- One worker per distinct text within this plugin. Restore all file occurrences,
including a fresh response for every duplicate whose representative failed. -/
def runDistinct (plugin : Plugin) (inputs : List Source)
    (extract : List Source → RunM (List ResultCache.Row)) : RunM (List ResultCache.Row) := do
  let reps := firstBy (·.text) inputs
  let rows ← extract reps
  unless rows.length == reps.length do throw s!"{plugin.name}: inconsistent worker count"
  if reps.length == inputs.length then return rows
  let index : Std.HashMap String (Source × ResultCache.Row) :=
    .ofList ((reps.zip rows).map fun p => (p.1.text, p))
  let slots := inputs.map fun src => do
    let (rep, row) ← index[src.text]?
    duplicateSlot plugin src rep row
  let retry := (inputs.zip slots).filterMap fun (src, slot) =>
    if slot.isNone then some src else none
  let extra ← if retry.isEmpty then pure [] else extract retry
  let some all := ResultCache.fill slots extra | throw s!"{plugin.name}: inconsistent retry count"
  IO.eprintln s!"mitos-run: {plugin.name}: {inputs.length - reps.length - retry.length} duplicate inputs shared"
  return all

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

/-- The trusted inputs shared by scan and verification. Only the workspace's plugins
select paths and only pinned Git trees supply bytes. -/
structure Prepared where
  setting : Setting
  trees : List Tree
  files : List Files
  base : Gathered

def prepare (a : Args) : RunM Prepared := do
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
  let digests ← timed "digest" (step "Plugins/" (pluginDigests s.gate s.ws s.root))
  let ts ← timed "fetch" (fetchAll (a.clones.getD (a.out / "clones")) repos)
  let all := ts.flatMap fun t => t.listing.entries.map fun e => (t.repo.name, e.path)
  let paths := askPaths (all.map (·.2))
  let unaskable : List SkipRow := (all.filter fun x => !askable x.2).map fun (repo, path) =>
    { plugin := none, repo, path, why := .unaskable }
  -- The first `select` or `emits` call for a plugin checks its inputs and builds its worker, so both
  -- calls belong to its one `select` phase.
  let asked ← digests.mapM fun (name, digest) => timed s!"select {name}" do
    let sel ← selectAll s name digest paths
    return (({ name, digest, emits := ← declared s name digest } : Plugin), Std.HashMap.ofList sel)
  let plugins := asked.map (·.1)
  let sels := asked.map fun (p, sel) => (p.name, sel)
  let files ← timed "read blobs" (gatherAll s sels ts (stage := false))
  let base : Gathered :=
    { repos, plugins, judged := [], skipped := unaskable ++ files.flatMap (·.skipped.toList),
      excluded := files.flatMap (·.excluded.toList),
      notUtf8Paths := (ts.map (·.listing.notUtf8)).sum, pins := [], expected, pinned }
  return ⟨s, ts, files, base⟩

def Prepared.finish (p : Prepared) (a : Args) (judged : List ResultCache.Row) : RunM Gathered := do
  let pins ← match a.pinned with
    | none => pure []
    | some c => checkPins c p.trees p.base.pinned
  if ← p.setting.work.pathExists then IO.FS.removeDirAll p.setting.work
  return { p.base with judged, pins }

/-- The IO phases of the run, up to what `assemble` takes. A thrown string aborts the run. -/
def gather (a : Args) : RunM Gathered := do
  let p ← prepare a
  let s := p.setting
  let files := p.files
  let mut judged : Array ResultCache.Row := #[]
  let written ← IO.mkRef ({} : Std.HashSet String)
  let reuse ← a.resultCache.mapM fun dir => do
    let gate ← ResultCache.digest s.gate
    let runner ← ResultCache.digest (← IO.appPath)
    let keys ← timed "hash blobs" (contentKeys written (files.flatMap (·.sources.toList)))
    return (dir / "mitos-results-v1", gate ++ " " ++ runner, keys)
  for (plugin, f) in p.base.plugins.zip files do
    let srcs := f.sources.toList
    let fresh := fun (inputs : List Source) => do
      if !inputs.isEmpty then
        timed s!"stage {plugin.name}" (stageOnce written inputs)
      runAll s plugin inputs a.jobs
    let extract := fun inputs =>
      if a.gate.isSome then fresh inputs else runDistinct plugin inputs fresh
    let rows ← timed s!"run {plugin.name}" <| match reuse with
      | none => extract srcs
      | some (dir, binaries, keys) =>
        ResultCache.run dir s.work plugin binaries srcs extract fun xs =>
          xs.mapM fun src => do
            let some key := keys[src.work]? | throw (IO.userError "missing input digest")
            return key
    judged := judged ++ rows.toArray
  IO.eprintln s!"mitos-run: staged {(← written.get).size} blobs"
  p.finish a judged.toList

/-- The phases of the run, up to the report. -/
def graphPhases (a : Args) : RunM Report := do
  let g ← gather a
  timed "assemble" (pure (assemble g))

end MitosRun
