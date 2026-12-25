module

public import MitosRun.ResultCache
public import MitosRun.Git
public import MitosRun.Builds
public import MitosRun.TestFiles
public import MitosRun.Releases
public import Std.Data.HashSet
public import Std.Data.HashMap

@[expose] public section

/-!
The snapshot of pinned repositories. Gather all plugins' inputs and run them. The pure definitions in
MitosRun.Gathered make the snapshot of what they gave.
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
  IO.eprintln s!"mitos: phase {name}: {t1 - t0} ms"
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

/-- The types the model of `plugin` declares, by one call of `extract types`. -/
def declared (s : Setting) (plugin digest : String) : RunM (List ObsType) := do
  orAbort "" (typesStep plugin
    (← extractTypes s.gate s.ws s.root s.cache plugin digest (s.work / s!"{plugin}.types")))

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

/-- The answer for a file that a person read as test code: a worker still gets it, as a test. -/
def Ask.marked : Ask → Ask
  | .read _ => .read .test
  | a => a

/-- What becomes of a tree entry, after the reviewed list of test files (`TestFile`). -/
def askListed (rows : List TestFile) (url : String) (sel : Selection) (e : TreeEntry) : Ask :=
  if TestFile.listed rows url e then (askOf sel e.path).marked else askOf sel e.path

theorem askListed_of_unlisted {rows : List TestFile} {url : String} {sel : Selection} {e : TreeEntry}
    (h : TestFile.listed rows url e = false) : askListed rows url sel e = askOf sel e.path := by
  simp [askListed, h]

/-- **The list only turns files into test code.** Whatever it holds, an entry has the answer of its
path, or its plugin reads it all the same and its role is `test`. -/
theorem askListed_cases (rows : List TestFile) (url : String) (sel : Selection) (e : TreeEntry) :
    askListed rows url sel e = askOf sel e.path ∨
      (∃ role, askOf sel e.path = .read role) ∧ askListed rows url sel e = .read .test := by
  unfold askListed
  split
  · cases askOf sel e.path <;> simp [Ask.marked]
  · exact .inl rfl

/-- A listed file is read in no role but `test`, so none of its registrations is a server's
(`Run.registration_reading`). -/
theorem askListed_of_listed {rows : List TestFile} {url : String} {sel : Selection} {e : TreeEntry}
    (h : TestFile.listed rows url e = true) {role : Role} (hr : askListed rows url sel e = .read role) :
    role = .test := by
  simp only [askListed, h, ↓reduceIte] at hr
  cases ha : askOf sel e.path <;> simp_all [Ask.marked]

/-- The most bytes of a blob the runner reads. -/
def maxBlobBytes : Nat := 1024 * 1024

/-- Decode the selected bytes once even when several plugins need this path. -/
def decodeBlob (bytes : ByteArray) : Except Snapshot.Skip String :=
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

/-- A path that one plugin's selection gave: a file for its worker, or the record of a gap or of an
exclusion. -/
inductive Selected where
  | ask (src : Source)
  | left (file : Snapshot.File)

/-- The files for the worker, in order. -/
def asked (xs : List Selected) : List Source :=
  xs.filterMap fun | .ask src => some src | .left _ => none

/-- Put the worker's rows back between the paths that it was not given. Reject too few or too many. -/
def weave (xs : List Selected) (rows : List Row) : Option (List Item) :=
  ResultCache.fill (xs.map fun | .ask _ => none | .left f => some (.left f)) (rows.map .ran)

/-- One row for each file asked about, in order, gives each path its own item in the selection's order. -/
theorem weave_exact (f : Source → Row) (xs : List Selected) :
    weave xs ((asked xs).map f) =
      some (xs.map fun | .ask src => .ran (f src) | .left file => .left file) := by
  have key : ∀ (xs : List Selected) (acc : List Item),
      ResultCache.fill (xs.map fun | .ask _ => none | .left f => some (.left f))
        (((asked xs).map f).map .ran) acc =
          some (acc.reverse ++ xs.map fun | .ask src => .ran (f src) | .left file => .left file) := by
    intro xs
    induction xs with
    | nil => intro acc; simp [asked, ResultCache.fill]
    | cons x xs ih => intro acc; cases x <;> simp_all [asked, ResultCache.fill]
  simpa [weave] using key xs []

/-- One numbered path per selected regular input, shared by all plugins. `stageOnce`
writes the files. A missing Git object aborts before extraction. `tests` lists the reviewed test files. -/
def gatherAll (s : Setting) (tests : List TestFile) (sels : List (Plugin × Selection)) (ts : List Tree)
    (read : System.FilePath → List String → IO (Except String (List ByteArray)) := readBlobs) :
    RunM (List (List Selected)) := do
  let mut acc : Array (Array Selected) := sels.toArray.map fun _ => #[]
  let dir := s.work / "blobs"
  IO.FS.createDirAll dir
  let mut next := 0
  for t in ts do
    let want := wanted (sels.map (·.2)) t.listing.entries
    let blobs ← step t.repo.name (read t.dir (want.map (·.oid)))
    unless want.length == blobs.length do throw s!"{t.repo.name}: wrong number of Git blobs"
    let mut byPath : Std.HashMap String (Except Snapshot.Skip (String × String)) := {}
    for e in want, bytes in blobs do
      match decodeBlob bytes with
      | .error why => byPath := byPath.insert e.path (.error why)
      | .ok text =>
        let file := dir / toString next
        next := next + 1
        byPath := byPath.insert e.path (.ok (text, file.toString))
    for h : k in [0:sels.length] do
      let (plugin, sel) := sels[k]
      let mut got := acc[k]?.getD #[]
      for e in t.listing.entries do
        let left (outcome : Snapshot.Outcome) : Selected :=
          .left { extractor := some plugin.name, repo := t.repo.name, path := e.path, outcome }
        match askListed tests t.repo.url sel e with
        | .no => continue
        | .leave why => got := got.push (left (.excluded why))
        | .read role =>
          let row ← match e.mode with
            | .link => pure (.error Snapshot.Skip.link)
            | .submodule => pure (.error Snapshot.Skip.submodule)
            | .file | .exec => do
              let some row := byPath[e.path]? | throw s!"{t.repo.name}: {e.path} was not read"
              pure row
          got := got.push <| match row with
            | .ok (text, work) =>
              .ask { repo := t.repo, path := e.path, text, work, role, blob := e.oid }
            | .error why => left (.skipped why role)
      acc := acc.set! k got
  return acc.toList.map (·.toList)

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
    IO.eprintln "mitos: streaming SHA-256 unavailable, hashing staged files"
    stageOnce written srcs
    ResultCache.hashes (srcs.map (·.work))
  return .ofList ((srcs.map (·.work)).zip ds)

/-- Only successful marks from the same bytes may be shared. Reattach them to
the current source. Keep a failed first row and send its duplicates to the gate. -/
def duplicateSlot (plugin : Plugin) (src : Source) (rep : Source) (row : Row) :
    Option Row := do
  guard (src.text == rep.text)
  if src.work == rep.work then return row
  let .read ms := row.ends | none
  guard (ResultCache.reusable plugin.types src ms)
  return judgeOne plugin src ⟨src.work, "ok", ms⟩

theorem duplicateSlot_same_bytes {plugin : Plugin} {src rep : Source} {row got : Row}
    (h : duplicateSlot plugin src rep row = some got) : src.text = rep.text := by
  by_contra ne
  simp [duplicateSlot, ne] at h

/-- A different path receives only reusable marks, judged against its own source. -/
theorem duplicateSlot_copy {plugin : Plugin} {src rep : Source} {row got : Row}
    (ne : src.work ≠ rep.work) (h : duplicateSlot plugin src rep row = some got) :
    ∃ ms, row.ends = .read ms ∧ ResultCache.reusable plugin.types src ms ∧
      got = judgeOne plugin src ⟨src.work, "ok", ms⟩ := by
  have eq := duplicateSlot_same_bytes h
  cases hx : row.ends with
  | failed | refused => simp [duplicateSlot, eq, ne, hx] at h
  | read ms =>
    by_cases ok : ResultCache.reusable plugin.types src ms
    · simp [duplicateSlot, eq, ne, hx, ok] at h
      exact ⟨ms, rfl, ok, h.symm⟩
    · simp [duplicateSlot, eq, ne, hx, ok] at h

/-- Marks shared between two paths keep each path's own source, so its repository, path and role. -/
theorem duplicateSlot_own_source {plugin : Plugin} {src rep : Source} {row got : Row}
    (ne : src.work ≠ rep.work) (h : duplicateSlot plugin src rep row = some got) : got.src = src := by
  obtain ⟨_, _, _, rfl⟩ := duplicateSlot_copy ne h
  rfl

/-- One worker per distinct text within this plugin. Restore all file occurrences,
including a fresh response for every duplicate whose representative failed. -/
def runDistinct (plugin : Plugin) (inputs : List Source)
    (extract : List Source → RunM (List Row)) : RunM (List Row) := do
  let reps := firstBy (·.text) inputs
  let rows ← extract reps
  unless rows.length == reps.length do throw s!"{plugin.name}: inconsistent worker count"
  if reps.length == inputs.length then return rows
  let index : Std.HashMap String (Source × Row) :=
    .ofList ((reps.zip rows).map fun p => (p.1.text, p))
  let slots := inputs.map fun src => do
    let (rep, row) ← index[src.text]?
    duplicateSlot plugin src rep row
  let retry := (inputs.zip slots).filterMap fun (src, slot) =>
    if slot.isNone then some src else none
  let extra ← if retry.isEmpty then pure [] else extract retry
  let some all := ResultCache.fill slots extra | throw s!"{plugin.name}: inconsistent retry count"
  IO.eprintln s!"mitos: {plugin.name}: {inputs.length - reps.length - retry.length} duplicate inputs shared"
  return all

def readText (p : System.FilePath) : RunM String := do
  try IO.FS.readFile p catch e => throw s!"{p}: {e}"

/-- The trusted inputs shared by scan and verification. Only the workspace's plugins
select paths and only pinned Git trees supply bytes. `unasked` records the paths that nobody could be
asked about, and `selected` holds what each plugin's model named. -/
structure Prepared where
  setting : Setting
  repos : List Snapshot.Repo
  plugins : List Plugin
  unasked : List Snapshot.File
  selected : List (List Selected)
  builds : List Snapshot.Build

/-- The run before any worker's answer. -/
def Prepared.base (p : Prepared) : Gathered := ⟨p.repos, p.plugins, p.unasked.map .left, p.builds⟩

/-- Compare the reviewed test files with a fetched tree. A row that is wrong about its own commit aborts
the run. A file that changed since somebody read it is named on standard error. -/
def checkTests (tests : List TestFile) (t : Tree) : RunM Unit := do
  if let some r := TestFile.unfit tests t.repo t.listing.entries then
    throw s!"{TestFile.file}: {r.path} is not the blob {r.blob} at the commit {r.commit}"
  for e in TestFile.stale tests t.repo.url t.listing.entries do
    IO.eprintln s!"mitos: {t.repo.name}: {e.path} is not the file that {TestFile.file} lists, \
      so it keeps the role of its path"

/-- Compare the reviewed releases with a fetched tree, in the same way. -/
def checkReleases (rows : List ModRow) (t : Tree) : RunM Unit := do
  if let some r := ModRow.unfit rows t.repo t.listing.entries then
    throw s!"{ModRow.file}: {t.repo.url} has no {r.path} at the commit {r.commit}"
  if ModRow.moved rows t.repo then
    IO.eprintln s!"mitos: {t.repo.name}: {ModRow.file} has no row for this commit, \
      so its release is not known"

/-- The Lean build contexts of the fetched trees. `rows` are the reviewed Lake files. -/
def buildsOf (rows : List LeanPilot.Reviewed) (ts : List Tree) : RunM (List Snapshot.Build) := do
  let trees : List Builds.Tree := ts.map fun t =>
    { name := t.repo.name, url := t.repo.url, commit := t.repo.commit, dir := t.dir,
      entries := t.listing.entries, complete := t.listing.notUtf8 == 0 }
  let blob (dir : System.FilePath) (oid : String) : IO (Except String ByteArray) := do
    return (← readBlobs dir [oid]).bind fun
      | [b] => .ok b
      | _ => .error s!"git gave no single blob for {oid}"
  step "Lake contexts" (Builds.derive rows trees blob)

def prepare (a : Args) : RunM Prepared := do
  let repos ← orAbort a.repos.toString (readRepos (← readText a.repos))
  if repos.isEmpty then throw s!"{a.repos}: no repository to scan"
  let reviewed := a.mitosRoot / LeanPilot.Reviewed.file
  let reviewed ← orAbort reviewed.toString (LeanPilot.Reviewed.read (← readText reviewed))
  let tests := a.mitosRoot / TestFile.file
  let tests ← orAbort tests.toString (TestFile.read (← readText tests))
  let mods := a.mitosRoot / ModRow.file
  let mods ← orAbort mods.toString (ModRow.read (← readText mods))
  if ← a.out.pathExists then throw s!"{a.out} exists; --out takes a new directory"
  IO.FS.createDirAll a.out
  let s : Setting :=
    { gate := (a.gate.getD (a.mitosRoot / ".lake" / "build" / "bin" / "mitos-gate")).toString,
      ws := a.workspace, root := a.mitosRoot, work := a.out / "work",
      cache := a.workerCache.getD (a.out / "work" / "worker-cache") }
  let digests ← timed "digest" (step "Plugins/" (pluginDigests s.gate s.ws s.root))
  if digests.isEmpty then throw s!"{a.workspace}: no plugin to scan with"
  let ts ← timed "fetch" (fetchAll (a.clones.getD (a.out / "clones")) repos)
  ts.forM (checkTests tests)
  ts.forM (checkReleases mods)
  let all := ts.flatMap fun t => t.listing.entries.map fun e => (t.repo.name, e.path)
  let paths := askPaths (all.map (·.2))
  let unaskable := (all.filter fun x => !askable x.2).map fun (repo, path) =>
    { extractor := none, repo, path, outcome := .skipped .unaskable none }
  -- The first `select` or `types` call for a plugin checks its inputs and builds its worker, so both
  -- calls belong to its one `select` phase.
  let asked ← digests.mapM fun (name, digest) => timed s!"select {name}" do
    let sel ← selectAll s name digest paths
    return (({ name, digest, types := ← declared s name digest } : Plugin), Std.HashMap.ofList sel)
  let selected ← timed "read blobs" (gatherAll s tests asked ts)
  let builds ← timed "lake contexts" (buildsOf reviewed ts)
  let repos := ts.map fun t =>
    { name := t.repo.name, url := t.repo.url, commit := t.repo.commit, licence := t.repo.licence,
      unnamed := t.listing.notUtf8, releases := ModRow.releases mods t.repo
      outside := ModRow.outside mods repos t.repo }
  return ⟨s, repos, asked.map (·.1), unaskable, selected, builds⟩

/-- The run of `p`, whose plugins gave `rows`, each one list in the order of what it was asked. -/
def Prepared.finish (p : Prepared) (rows : List (List Row)) : RunM Gathered := do
  let mut items := p.base.items.toArray
  for xs in p.selected, rs in rows do
    let some is := weave xs rs | throw "inconsistent row count"
    items := items ++ is.toArray
  if ← p.setting.work.pathExists then IO.FS.removeDirAll p.setting.work
  return { p.base with items := items.toList }

/-- The IO phases of the run, up to what its snapshot takes. A thrown string aborts the run. -/
def gather (a : Args) : RunM Gathered := do
  let p ← prepare a
  let s := p.setting
  let mut judged : Array (List Row) := #[]
  let written ← IO.mkRef ({} : Std.HashSet String)
  let reuse ← a.resultCache.mapM fun dir => do
    let gate ← ResultCache.digest s.gate
    let runner ← ResultCache.digest (← IO.appPath)
    let keys ← timed "hash blobs" (contentKeys written (p.selected.flatMap asked))
    return (dir / "mitos-results-v2", gate ++ " " ++ runner, keys)
  for (plugin, xs) in p.base.plugins.zip p.selected do
    let srcs := asked xs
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
    judged := judged.push rows
  IO.eprintln s!"mitos: staged {(← written.get).size} blobs"
  p.finish judged.toList

/-- The phases of the run, up to its snapshot. -/
def snapshotPhases (a : Args) : RunM Snapshot := do
  let g ← gather a
  timed "assemble" do
    let some s := g.saved | throw "a row does not hold what the runner checked of it"
    return s

/-! ## The file -/

/-- The bytes that a scan writes. A snapshot that its own reader would refuse gives none. -/
def encode (s : Snapshot) : Option ByteArray :=
  if Impl.Snapshot.ok s then Impl.Snapshot.write s else none

/-- **The reader gives back exactly what a scan wrote.** -/
theorem encode_read {s : Snapshot} {b : ByteArray} (h : encode s = some b) :
    Impl.Snapshot.read b = .ok s := by
  unfold encode at h
  split at h
  · rename_i ho
    obtain ⟨hf, rfl⟩ := (Proofs.Snapshot.write_exact s b).1 h
    exact (Proofs.Snapshot.read_exact _ s).2 ⟨(Proofs.Snapshot.ok_iff s).1 ho, hf, rfl⟩
  · cases h

/-- What a checked run gives is refused only for a number that is too large to write. -/
theorem encode_run {g : Gathered} (h : g.Checked) (hf : g.snapshot.Fits) :
    encode g.snapshot = some g.snapshot.encoding := by
  rw [encode, ite_eq_left ((Proofs.Snapshot.ok_iff _).2 (run_ok h))]
  exact (Proofs.Snapshot.write_exact _ _).2 ⟨hf, rfl⟩

end MitosRun
