module

public import Lake.Toml
public import Lean.Data.Json

public section

/-!
Plan the two steps of `bump-lean.sh` on the **original** toolchain. This gate module
can run before a Lake build. Only the IO adapter reads the checkout or invokes
Git or Lake. The ignored plan belongs to one disposable checkout. It records
the actual bytes to expect after setup, and the commits behind the requested
tags, so a partial update or a moved tag cannot become the new baseline.
-/

namespace MitosGate.Upgrade

open Lean Lake.Toml
open System (FilePath)

def workspaces := ["core", ".", "examples/acme", "eval/score", "eval/mutants", "eval/diff", "run"]

def file (ws name : String) := if ws == "." then name else ws ++ "/" ++ name

def validVersion (v : String) : Bool :=
  let digits := fun (s : String) => !s.isEmpty && s.all Char.isDigit
  let base := fun (s : String) => match s.splitOn "." with
    | [x, y, z] => digits x && digits y && digits z
    | _ => false
  v.startsWith "v" && match (v.drop 1).copy.splitOn "-rc" with
    | [s] => base s
    | [s, rc] => base s && digits rc
    | _ => false

structure Dependency where
  name : String
  url : String
  rev : String
  start : Nat
  stop : Nat
  deriving ToJson, FromJson, DecidableEq

structure Workspace where
  dir : String
  source : String
  deps : List Dependency
  deriving ToJson, FromJson

structure Pin where
  name : String
  url : String
  inputRev : String
  rev : String
  deriving ToJson, FromJson, DecidableEq

def follows (old : String) (d : Dependency) : Bool :=
  d.name == "mathlib" || d.name == "cslib" || d.rev == old

def target (old candidate : String) (d : Dependency) : Dependency :=
  if follows old d then { d with rev := candidate } else d

/-- Replacements are only the parser's string literal spans. Preserve comments,
whitespace, other declarations and trailing newlines byte for byte. -/
def render (source old candidate : String) (deps : List Dependency) : String := Id.run do
  if !(deps.any (follows old)) then return source
  let mut out := ""
  let mut pos := 0
  for d in deps do
    if follows old d then
      out := out ++ String.Pos.Raw.extract source ⟨pos⟩ ⟨d.start⟩ ++ ppString candidate
      pos := d.stop
  return out ++ String.Pos.Raw.extract source ⟨pos⟩ ⟨source.utf8ByteSize⟩

theorem no_edits (source old candidate : String) (deps : List Dependency)
    (h : ∀ d ∈ deps, ¬ follows old d) : render source old candidate deps = source := by
  have eq : deps.any (follows old) = false := by simpa using h
  simp [render, eq]

def upgrade (old candidate : String) (w : Workspace) : Workspace :=
  { w with source := render w.source old candidate w.deps, deps := w.deps.map (target old candidate) }

def plan (old candidate : String) (ws : List Workspace) := ws.map (upgrade old candidate)

/-- The adapter requires exactly the enumerated workspaces and rejects repeated
dependency names while parsing. Map preserves both inventories and uniqueness. -/
theorem plan_once (old candidate : String) (ws : List Workspace)
    (h : ws.map Workspace.dir = workspaces) :
    (plan old candidate ws).map Workspace.dir = workspaces ∧
    ((plan old candidate ws).map Workspace.dir).Nodup := by
  have eq : (plan old candidate ws).map Workspace.dir = workspaces := by
    simpa [plan, List.map_map, Function.comp_def, upgrade] using h
  exact ⟨eq, eq.symm ▸ (by decide : workspaces.Nodup)⟩

theorem deps_once (old candidate : String) (w : Workspace)
    (h : (w.deps.map Dependency.name).Nodup) :
    let names := (upgrade old candidate w).deps.map Dependency.name
    names = w.deps.map Dependency.name ∧ names.Nodup := by
  have eq : ∀ d, (target old candidate d).name = d.name := by
    intro d; unfold target; split <;> rfl
  simp [upgrade, List.map_map, Function.comp_def, eq, h]

theorem only_rev (old candidate : String) (d : Dependency) :
    (follows old d → target old candidate d = { d with rev := candidate }) ∧
    (¬ follows old d → target old candidate d = d) := by
  unfold target; split <;> simp_all

def toolchains (candidate : String) (files : List String) :=
  files.map fun path => (path, "leanprover/lean4:" ++ candidate ++ "\n")

theorem toolchains_once (v : String) (paths : List String) (h : paths.Nodup) :
    (toolchains v paths).map Prod.fst = paths ∧ ((toolchains v paths).map Prod.fst).Nodup := by
  simp [toolchains, List.map_map, Function.comp_def, h]

def edits (v : String) (paths : List String) (ws : List Workspace) :=
  toolchains v paths ++ ws.map fun w => (file w.dir "lakefile.toml", w.source)

theorem unrelated (v path : String) (paths : List String) (ws : List Workspace)
    (hp : path ∉ paths) (hw : ∀ w ∈ ws, path ≠ file w.dir "lakefile.toml") :
    (edits v paths ws).lookup path = none := by
  apply List.lookup_eq_none_iff.mpr
  simp [edits, toolchains]
  grind

/-- Stronger than the root/core lock check. The canary additionally compares
inputRev and every other Git field except the workspace-specific inherited bit.
Extra transitive dependencies are allowed, but must agree across workspaces. -/
def pinsOK (requested actual : List Pin) : Bool :=
  decide ((actual.map Pin.name).Nodup ∧ ∀ p ∈ requested, p ∈ actual)

theorem pinsOK_iff (requested actual : List Pin) :
    pinsOK requested actual ↔
    (actual.map Pin.name).Nodup ∧ ∀ p ∈ requested, p ∈ actual := by simp [pinsOK]

theorem rejects_inconsistent (requested actual : List Pin) (p q : Pin)
    (hp : p ∈ requested) (hq : q ∈ actual) (hn : p.name = q.name) (bad : p ≠ q) :
    pinsOK requested actual = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨nd, all⟩ := (pinsOK_iff ..).mp h
  have mem := all p hp
  clear all h
  induction actual with
  | nil => simp at mem
  | cons a rest ih =>
    simp [List.mem_map] at nd mem hq
    grind

private def stringField (t : Table) (key : Name) : Except String String := do
  let some (.string _ s) := t.find? key | throw s!"missing or invalid {key}"
  if s.isEmpty || s.toList.any Char.isWhitespace then throw s!"invalid {key}"
  return s

/-- Only direct Git dependencies need package checks or target edits. Path
dependencies stay untouched. Do not silently interpret unsupported Git syntax
as a path dependency. -/
def parseDeps (t : Table) : Except String (List Dependency) := do
  let _ ← stringField t `name
  let some req := t.find? `require | return []
  let .array _ items := req | throw "require must be an array"
  let mut seen := []
  let mut deps := []
  for item in items do
    let .table _ fields := item | throw "invalid require"
    let name ← stringField fields `name
    if seen.contains name || ["..", "."].contains name ||
        !name.all (fun c => c.isAlphanum || "._-".toList.contains c) then
      throw s!"duplicate or invalid package {name}"
    seen := name :: seen
    if fields.contains `path then
      if fields.contains `git || fields.contains `scope || ["mathlib", "cslib"].contains name then
        throw s!"ambiguous path requirement {name}"
      let _ ← stringField fields `path
      continue
    if fields.contains `git && fields.contains `scope then throw s!"ambiguous git requirement {name}"
    unless fields.items.all (fun (k, _) => [`name, `git, `scope, `rev].contains k) do
      throw s!"unsupported git requirement {name}"
    let url ← match fields.find? `git with
      | some (.table _ g) =>
        unless g.items.size == 1 do throw s!"unsupported git fields for {name}"
        stringField g `url
      | none =>
        if name == "mathlib" && (← stringField fields `scope) == "leanprover-community" then
          pure "https://github.com/leanprover-community/mathlib4"
        else throw s!"unsupported registry dependency {name}"
      | _ => stringField fields `git
    unless url.startsWith "https://" && !url.contains '@' do throw s!"invalid git URL for {name}"
    let rev ← stringField fields `rev
    let some ref := fields.find? `rev | throw "missing rev"
    let (some start, some stop) := (ref.ref.getPos?, ref.ref.getTailPos?)
      | throw "missing rev source span"
    if start.byteIdx ≥ stop.byteIdx then throw "empty rev span"
    deps := { name, url, rev, start := start.byteIdx, stop := stop.byteIdx } :: deps
  return deps.reverse

def validHash (s : String) := s.length == 40 && s.all fun c =>
  c.isDigit || "abcdefABCDEF".toList.contains c

/-- Ask for both forms of an annotated tag and prefer the peeled commit. -/
def resolve (v listing : String) : Except String (Option String) := do
  if listing.isEmpty then return none
  let ref := "refs/tags/" ++ v
  let mut tag := none
  let mut peeled := none
  for line in (listing.dropSuffix "\n").copy.splitOn "\n" do
    let [sha, key] := line.splitOn "\t" | throw "bad tag response"
    unless validHash sha do throw "bad tag revision"
    if key == ref && tag.isNone then tag := some sha
    else if key == ref ++ "^{}" && peeled.isNone then peeled := some sha
    else throw "unexpected or duplicate tag response"
  if tag.isNone then throw "missing tag object"
  return peeled <|> tag

structure Manifest where
  pins : List Pin
  entries : List String
  direct : List Pin

def parseManifest (standalone : Bool) (text : String) : Except String Manifest := do
  let j ← Json.parse text
  let packages ← (← j.getObjVal? "packages").getArr?
  if standalone then
    unless packages.isEmpty && (← j.getObjValAs? String "packagesDir") == ".lake/packages" do
      throw "unexpected dependency or packagesDir"
  let mut pins := []
  let mut entries := []
  let mut direct := []
  let mut names := []
  for pkg in packages do
    let name ← pkg.getObjValAs? String "name"
    if names.contains name then throw s!"duplicate package {name}"
    names := name :: names
    match ← pkg.getObjValAs? String "type" with
    | "path" => continue
    | "git" =>
      let url ← pkg.getObjValAs? String "url"
      let rev ← pkg.getObjValAs? String "rev"
      let inputRev ← pkg.getObjValAs? String "inputRev"
      unless validHash rev do throw s!"invalid revision for {name}"
      let pin : Pin := ⟨name, url, inputRev, rev⟩
      pins := pin :: pins
      unless ← pkg.getObjValAs? Bool "inherited" do direct := pin :: direct
      entries := (Json.obj ((← pkg.getObj?).erase "inherited")).compress :: entries
    | _ => throw "unsupported package type"
  return ⟨pins, entries.mergeSort, direct⟩

/-- Before looking up any tag, account for every direct Git pin of the
checked-in core manifest. Inherited packages are resolved by Lake. -/
def declared (pins : List Pin) (deps : List Dependency) : Bool :=
  pins.all fun p => deps.any fun d => p.name == d.name && p.url == d.url && p.inputRev == d.rev

theorem declared_iff (pins : List Pin) (deps : List Dependency) :
    declared pins deps ↔ ∀ p ∈ pins, ∃ d ∈ deps,
      (p.name = d.name ∧ p.url = d.url) ∧ p.inputRev = d.rev := by
  simp [declared]

structure Request where
  candidate : String
  paths : List String
  old : String
  inputs : List Workspace
  resolved : List Pin
  deriving ToJson, FromJson

def Request.targets (r : Request) := plan r.old r.candidate r.inputs

def configPaths (name : String) := workspaces.map (file · name)

def knownFiles (paths : List String) :=
  paths ++ configPaths "lakefile.toml" ++ configPaths "lake-manifest.json"

def needed (old : String) (ws : List Workspace) : List Dependency :=
  (ws.flatMap Workspace.deps).filter (follows old)

theorem needed_iff (old : String) (ws : List Workspace) (d : Dependency) :
    d ∈ needed old ws ↔ (∃ w ∈ ws, d ∈ w.deps) ∧ follows old d := by simp [needed]

theorem needed_once (old : String) (ws : List Workspace)
    (h : ((ws.flatMap Workspace.deps).map Dependency.name).Nodup) :
    ((needed old ws).map Dependency.name).Nodup :=
  h.sublist ((List.filter_sublist ..).map _)

/-- Lake also prints "- Module.Name" for failed builds. Only the gate's
out-of-date diagnostic identifies a statement difference. -/
def lockDifference (stdout : String) : Option Nat :=
  let lines := stdout.splitOn "\n"
  if lines.any (·.startsWith "statements.lock is out of date:") then
    some (lines.countP (fun l => l.startsWith "+ " || l.startsWith "- "))
  else none

/- IO glue. Read the actual files, use Lake's parser and its UTF-8 positions,
resolve the exact refs, execute the plan, and propagate any failed process. -/

private def requireOK {α} (result : Except String α) : IO α :=
  match result with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

private def read (path : String) : IO String := do
  let p : FilePath := path
  let m ← p.symlinkMetadata
  unless m.type == .file && m.numLinks == 1 && (← IO.FS.realPath p) == (← IO.currentDir) / p do
    throw (IO.userError s!"refusing ambiguous path {path}")
  IO.FS.readFile path

private def parse (path text : String) : IO (List Dependency) := do
  -- TOML already recognizes CRLF. Keep offsets in the original UTF-8 bytes.
  let input := Parser.mkInputContext text path (normalizeLineEndings := false)
  match ← (Lake.Toml.loadToml input).toBaseIO with
  | .error _ => throw (IO.userError s!"{path}: malformed TOML")
  | .ok table =>
    let deps ← requireOK (parseDeps table)
    if path == "eval/diff/lakefile.toml" && table.contains `require then
      throw (IO.userError s!"{path} must be standalone")
    return deps

private def process (args : IO.Process.SpawnArgs) : IO String := do
  let out ← IO.Process.output args
  if !out.stderr.isEmpty then IO.eprint out.stderr
  unless out.exitCode == 0 do
    IO.print out.stdout
    throw (IO.userError s!"{args.cmd} {String.intercalate " " args.args.toList} failed ({out.exitCode})")
  return out.stdout

private def changes (allowed : List String) : IO Unit := do
  if ← (".git" : FilePath).pathExists then
    let diff ← process { cmd := "git", args := #["diff", "--no-renames", "--name-only", "-z", "HEAD", "--"] }
    let other ← process { cmd := "git", args := #["ls-files", "--others", "--exclude-standard", "-z"] }
    unless other.isEmpty do throw (IO.userError "unexpected untracked files in upgrade checkout")
    for path in diff.splitOn "\x00" do
      unless path.isEmpty || allowed.contains path do
        throw (IO.userError s!"unexpected change to {path}")

private def verify (req : Request) (afterUpdate : Bool) : IO Unit := do
  let expected := edits req.candidate req.paths req.targets
  for (path, contents) in expected do
    unless (← read path) == contents do throw (IO.userError s!"{path} differs from upgrade plan")
  changes (expected.map Prod.fst ++ if afterUpdate then configPaths "lake-manifest.json" else [])

private def checkRequest (r : Request) : IO Unit := do
  let wanted := needed r.old r.inputs
  unless validVersion r.old && validVersion r.candidate &&
      r.inputs.map Workspace.dir == workspaces &&
      r.resolved.map (fun p => (p.name, p.url)) == wanted.map (fun d => (d.name, d.url)) &&
      r.resolved.all (fun p => p.inputRev == r.candidate && validHash p.rev) &&
      decide (((r.inputs.flatMap Workspace.deps).map Dependency.name).Nodup) do
    throw (IO.userError "incomplete or ambiguous upgrade plan")
  for w in r.inputs do
    let deps ← parse (file w.dir "lakefile.toml") w.source
    unless deps == w.deps do throw (IO.userError s!"invalid dependency plan in {w.dir}")

private def recordPath := ".lake/mitos-upgrade.json"

private def prepare (candidate : String) (paths : List String) (tracked : Bool) : IO UInt32 := do
  unless validVersion candidate do throw (IO.userError "bad version")
  let pin := ((← read "lean-toolchain").trimAscii.dropPrefix "leanprover/lean4:").copy
  unless validVersion pin do throw (IO.userError "bad pinned version")
  for path in paths do
    let _ ← read path
  let ws ← workspaces.mapM fun dir => do
    let path := file dir "lakefile.toml"
    let source ← read path
    return { dir, source, deps := ← parse path source : Workspace }
  unless decide (((ws.flatMap Workspace.deps).map Dependency.name).Nodup) do
    throw (IO.userError "ambiguous git dependencies")
  if tracked then
    let baseline ← requireOK (parseManifest false (← read "core/lake-manifest.json"))
    let some core := ws.find? (·.dir == "core") | throw (IO.userError "missing core")
    unless declared baseline.direct core.deps do
      throw (IO.userError "core declarations omit or disagree with direct manifest pins")
  let targets := plan pin candidate ws
  for w in targets do
    let deps ← parse (file w.dir "lakefile.toml") w.source
    let fields := fun (d : Dependency) => (d.name, d.url, d.rev)
    unless deps.map fields == w.deps.map fields do throw (IO.userError s!"invalid edit in {w.dir}")
  let mut resolved := []
  let ref := "refs/tags/" ++ candidate
  for d in needed pin ws do
    IO.println s!"{d.name} tag check: {d.url} {ref}"
    let listing ← process {
      cmd := "git", args := #["ls-remote", "--tags", d.url, ref, ref ++ "^{}"],
      env := #[("GIT_TERMINAL_PROMPT", some "0")] }
    let some sha ← requireOK (resolve candidate listing) | do
      IO.println s!"{d.name} has no tag {candidate} yet"
      return 3
    IO.println s!"{d.name} {ref} resolves to {sha}"
    resolved := ⟨d.name, d.url, candidate, sha⟩ :: resolved
  let req : Request := ⟨candidate, paths, pin, ws, resolved.reverse⟩
  checkRequest req
  IO.FS.createDirAll ".lake"
  let record ← IO.FS.Handle.mk recordPath .writeNew
  record.putStr (toJson req).compress
  record.flush
  for (path, contents) in edits candidate paths targets do
    if (← read path) != contents then IO.FS.writeFile path contents
  verify req false
  return 0

private def manifest (dir : String) : IO Manifest := do
  let path := file dir "lake-manifest.json"
  let input ← read path
  match parseManifest (dir == "eval/diff") input with
  | .ok parsed => return parsed
  | .error err =>
    if dir == "eval/diff" then
      throw (IO.userError s!"{path} must list no packages and use .lake/packages")
    throw (IO.userError s!"{path}: {err}")

private def checkUpdated (req : Request) : IO Unit := do
  verify req true
  let core ← manifest "core"
  for w in req.targets do
    let m ← manifest w.dir
    unless w.dir == "eval/diff" || m.entries == core.entries do
      throw (IO.userError s!"{w.dir}/lake-manifest.json git entries differ from core/lake-manifest.json")
  for w in req.targets do
    for d in w.deps do
      let path := file w.dir s!".lake/packages/{d.name}/lean-toolchain"
      let got := (((← read path).dropSuffix "\n").dropSuffix "\r").copy
      let want := "leanprover/lean4:" ++ req.candidate
      unless got == want do throw (IO.userError s!"{d.name}: lean-toolchain is {got}, candidate is {want}")
      unless core.pins.any (fun p => p.name == d.name && p.url == d.url && p.inputRev == d.rev) do
        throw (IO.userError s!"{d.name}: manifest differs from declaration")
  unless pinsOK req.resolved core.pins do throw (IO.userError "manifest differs from resolved tags")

private def lake (v dir : String) (args : List String) : IO IO.Process.Output := do
  IO.Process.output {
    cmd := "lake", args := args.toArray, cwd := some dir,
    env := #[("ELAN_TOOLCHAIN", some ("leanprover/lean4:" ++ v)), ("MATHLIB_NO_CACHE_ON_UPDATE", some "1")] }

private def lock (paths : List String) : IO Unit := do
  let req : Request ← requireOK (Json.parse (← read recordPath) >>= fromJson?)
  checkRequest req
  let v := req.candidate
  unless (← IO.getEnv "VERSION").getD v == v && paths == req.paths do
    throw (IO.userError "candidate or workspace inventory differs from upgrade plan")
  verify req false
  if (req.inputs.flatMap Workspace.deps).isEmpty then return
  let _ ← manifest "eval/diff"
  for w in req.targets do
    let args := "update" :: (w.deps.filter (fun d => req.resolved.any (·.name == d.name))).map Dependency.name
    IO.println s!"update {w.dir}: lake {String.intercalate " " args}"
    let out ← lake v w.dir args
    IO.print out.stdout
    IO.eprint out.stderr
    unless out.exitCode == 0 do throw (IO.userError s!"lake update failed in {w.dir}")
  let generated := "core/lean-toolchain"
  if !req.paths.contains generated && (← (FilePath.mk generated).pathExists) then
    unless (← read generated).trimAscii == ("leanprover/lean4:" ++ v).toSlice do
      throw (IO.userError "Lake wrote a different core toolchain")
    IO.FS.removeFile generated
  checkUpdated req
  let out ← lake v "." ["exe", "mitos-gate", "lock", "--check"]
  IO.print out.stdout
  IO.eprint out.stderr
  unless out.exitCode == 0 do
    match lockDifference out.stdout with
    | none => IO.println "lock: build or verification failed"
    | some n => IO.println s!"lock: {n} lines change (review the lock diff)"
    throw (IO.userError "lock check failed")
  checkUpdated req
  IO.println "lock: unchanged"

def cli (args : List String) : IO UInt32 := do
  try
    let cmd :: tracked :: files := args | throw (IO.userError "missing upgrade inputs")
    unless (← IO.getEnv "ELAN_TOOLCHAIN") == some ("leanprover/lean4:v" ++ Lean.versionString) do
      throw (IO.userError "upgrade planner is not running on the trusted toolchain")
    let paths := files.mergeSort
    unless decide paths.Nodup && workspaces.all (fun dir =>
        dir == "core" || paths.contains (file dir "lean-toolchain")) do
      throw (IO.userError "missing or duplicate workspace toolchain")
    let checkout ← (FilePath.mk tracked).pathExists
    if checkout then
      let names := ((← IO.FS.readFile tracked).splitOn "\x00").filter (!·.isEmpty)
      unless names.mergeSort == (knownFiles paths).mergeSort do
        throw (IO.userError "tracked workspace inventory differs from upgrade plan")
    if cmd == "--lock" then
      lock paths
      return 0
    prepare cmd paths checkout
  catch err =>
    IO.eprintln err.toString
    return 1

end MitosGate.Upgrade
