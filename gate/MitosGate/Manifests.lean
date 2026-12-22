module

public import Lean
public import MitosGate.Upgrade
public import MitosGate.Util

public section

/-!
`mitos-gate manifests`, run from the repository root: every workspace's Lake manifest holds core's
Git pins and this checkout's folders, `LEAN_PATH` leads into no package but its own folder, and
`Mitos.Core.Spec` imports every module of the trusted core, each from this checkout's own core
build, and loads no module but those, the toolchain's and the root manifest's packages'.
-/

open Lean

namespace MitosGate.Manifests

structure ImportedRoot where
  private mk ::
  root : Name
  env : Environment

def importRoot (root : Name) : IO ImportedRoot := do
  initSearchPath (← findSysroot)
  return ⟨root, ← importModules #[{ module := root }] {} (trustLevel := 0) (level := .private)⟩

inductive Origin where
  | spec
  | toolchain
  | package (name : String)
  deriving Repr, BEq

def coreBuildSuffix : List String := ["core", ".lake", "build", "lib", "lean"]

example :
    coreBuildSuffix.isSuffixOf ["", "repo", "core", ".lake", "build", "lib", "lean"] = true := by
  decide

example : coreBuildSuffix.isSuffixOf ["", "repo", ".lake", "packages", "toy", ".lake", "build", "lib", "lean"] = false := by
  decide

structure GitPin where
  name : String
  url : String
  rev : String
  /-- Lake builds the package from this folder of its checkout, or from the root for `none`. -/
  subDir : Option String
  deriving DecidableEq, Repr

def duplicatePins (which : String) : List GitPin → List String → List String
  | [], _ => []
  | p :: ps, seen =>
    let here :=
      if seen.contains p.name then
        [s!"package {p.name} is duplicated in the {which} lake-manifest.json"]
      else
        []
    here ++ duplicatePins which ps (p.name :: seen)

def missingPins (from_ to_ : String) (have_ lack : List GitPin) : List String :=
  have_.filterMap fun p =>
    if lack.any (·.name == p.name) then none
    else some s!"package {p.name} is in the {from_} lake-manifest.json and missing from the {to_} lake-manifest.json"

/-- The fields, `name` aside, in which two pins differ. -/
def changedFields (p q : GitPin) : List String :=
  (if p.url = q.url then [] else ["url"]) ++ (if p.rev = q.rev then [] else ["rev"]) ++
    if p.subDir = q.subDir then [] else ["subDir"]

theorem changedFields_eq_nil_iff {p q : GitPin} (h : p.name = q.name) :
    changedFields p q = [] ↔ p = q := by
  cases p
  cases q
  simp only at h
  simp [changedFields, h]

def changedPins (a b : String) (xs ys : List GitPin) : List String :=
  xs.filterMap fun p =>
    match ys.find? (·.name == p.name) with
    | none => none
    | some q =>
      match changedFields p q with
      | [] => none
      | fs => some s!"package {p.name} differs between the {a} and {b} lake-manifest.json: {", ".intercalate fs}"

/-- How the Git pins `xs` of the manifest called `a` differ from the pins `ys` of the one called `b`. -/
def gitPinDisagreements (a b : String) (xs ys : List GitPin) : List String :=
  duplicatePins a xs [] ++ duplicatePins b ys [] ++
    missingPins a b xs ys ++ missingPins b a ys xs ++ changedPins a b xs ys

private theorem duplicatePins_eq_nil_iff (tag : String) (pins : List GitPin) (seen : List String) :
    duplicatePins tag pins seen = [] ↔
    (pins.map GitPin.name).Nodup ∧ ∀ p ∈ pins, p.name ∉ seen := by
  induction pins generalizing seen with
  | nil => simp [duplicatePins]
  | cons p ps ih =>
    simp [duplicatePins, ih, List.mem_map]
    grind

private theorem missingPins_eq_nil_iff (a b : String) (xs ys : List GitPin) :
    missingPins a b xs ys = [] ↔ ∀ x ∈ xs, ∃ y ∈ ys, y.name = x.name := by
  simp [missingPins, List.filterMap_eq_nil_iff]

private theorem changedPins_eq_nil_iff (a b : String) (xs ys : List GitPin) :
    changedPins a b xs ys = [] ↔
    ∀ x ∈ xs, ∀ y, ys.find? (·.name == x.name) = some y → y = x := by
  simp only [changedPins, List.filterMap_eq_nil_iff]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  cases h : ys.find? (·.name == x.name) with
  | none => simp
  | some y =>
    have hn : y.name = x.name := by simpa using List.find?_some h
    have hc : changedFields x y = [] ↔ y = x := (changedFields_eq_nil_iff hn.symm).trans eq_comm
    simp only [Option.some.injEq, forall_eq', ← hc]
    split <;> simp_all

/-- Two parsed manifests agree exactly when package names are unique in each,
both list the same names, and each matching entry has the same URL, revision and `subDir`. -/
theorem gitPinDisagreements_eq_nil_iff (a b : String) (xs ys : List GitPin) :
    gitPinDisagreements a b xs ys = [] ↔
    (xs.map GitPin.name).Nodup ∧ (ys.map GitPin.name).Nodup ∧
    (∀ x ∈ xs, ∃ y ∈ ys, y.name = x.name) ∧
    (∀ y ∈ ys, ∃ x ∈ xs, x.name = y.name) ∧
    (∀ x ∈ xs, ∀ y, ys.find? (·.name == x.name) = some y → y = x) := by
  simp [gitPinDisagreements, duplicatePins_eq_nil_iff,
    missingPins_eq_nil_iff, changedPins_eq_nil_iff]

/-- The same agreement as sets: names are unique in each manifest, and a pin (name, URL,
revision and `subDir`) is in one exactly when it is in the other. -/
theorem gitPinDisagreements_eq_nil_iff_mem (a b : String) (xs ys : List GitPin) :
    gitPinDisagreements a b xs ys = [] ↔
    (xs.map GitPin.name).Nodup ∧ (ys.map GitPin.name).Nodup ∧ ∀ p, p ∈ xs ↔ p ∈ ys := by
  have uniq : ∀ {zs : List GitPin}, (zs.map GitPin.name).Nodup →
      ∀ p ∈ zs, ∀ q ∈ zs, p.name = q.name → p = q := by
    intro zs h
    induction zs with
    | nil => simp
    | cons z zs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
      grind
  rw [gitPinDisagreements_eq_nil_iff]
  constructor
  · rintro ⟨hx, hy, hxy, hyx, hsame⟩
    have sub : ∀ p ∈ xs, p ∈ ys := fun p hp => by
      cases hf : ys.find? (·.name == p.name) with
      | none =>
        obtain ⟨y, hy, hn⟩ := hxy p hp
        simpa [hn] using List.find?_eq_none.1 hf y hy
      | some q => exact hsame p hp q hf ▸ List.mem_of_find?_eq_some hf
    refine ⟨hx, hy, fun p => ⟨sub p, fun hp => ?_⟩⟩
    obtain ⟨x, hx', hn⟩ := hyx p hp
    exact uniq hy x (sub x hx') p hp hn ▸ hx'
  · rintro ⟨hx, hy, h⟩
    refine ⟨hx, hy, fun x hx' => ⟨x, (h x).1 hx', rfl⟩, fun y hy' => ⟨y, (h y).2 hy', rfl⟩, ?_⟩
    intro x hx' y hf
    exact uniq hy y (List.mem_of_find?_eq_some hf) x ((h x).1 hx') (by simpa using List.find?_some hf)

/-- The packages of the workspaces that are folders of this checkout, each with its folder. Lake
builds the folder that the manifest names, and gives no warning when the lakefile names another.
`mitos-core` is the spec, `mitos` the gate that `eval/mutants` runs, and `acme` the plugins that
`eval/score` scores. -/
def checkoutPackages : List (Name × String) :=
  [(.mkSimple "mitos-core", "core"), (.mkSimple "mitos", "."), (.mkSimple "acme", "examples/acme")]

/-- A manifest's path entry for one of `checkoutPackages`. -/
structure PathEntry where
  name : Name
  /-- The folder of this checkout that the package must be. -/
  folder : String
  /-- The folder that the manifest names, relative to the manifest's workspace. -/
  dir : String
  /-- Whether Lake builds a copy of `dir` that it keeps under `packagesDir`. -/
  copy : Bool

/-- A path entry with the real paths of `dir` and of `folder`. -/
structure PathPin extends PathEntry where
  found : Except String String
  want : Except String String

def PathPin.problem (which : String) (p : PathPin) : Option String :=
  let start := s!"path package {p.name.toString (escape := false)} in the {which} lake-manifest.json"
  if p.copy then some s!"{start} is a copy, not this checkout's {p.folder}"
  else match p.found, p.want with
    | .error e, _ => some s!"{start} is at {p.dir}, which cannot be resolved: {e}"
    | _, .error e => some s!"{start} must be this checkout's {p.folder}, which cannot be resolved: {e}"
    | .ok f, .ok w => if f = w then none else some s!"{start} is at {p.dir}, not this checkout's {p.folder}"

/-- Lake builds the package from the checkout's own folder, not from a copy or another folder. -/
def PathPin.Ok (p : PathPin) : Prop :=
  p.copy = false ∧ ∃ real, p.found = .ok real ∧ p.want = .ok real

theorem PathPin.problem_eq_none_iff (which : String) (p : PathPin) :
    p.problem which = none ↔ p.Ok := by
  obtain ⟨⟨name, folder, dir, copy⟩, found, want⟩ := p
  cases copy <;> cases found <;> cases want <;> simp [PathPin.problem, PathPin.Ok, eq_comm]

/-- What `manifests` compares of one manifest. -/
structure Pins where
  git : List GitPin
  paths : List PathPin

/-- `eval/diff`, the workspace that requires no package. -/
def standalone : String := "eval/diff"

/-- The workspaces whose manifests `manifests` compares with core's. They come from the upgrade
planner's list, which `bump-lean.sh` holds to the tracked manifests, so a workspace added there is
compared here too. `manifestStatus` compares the root, and `mitos-gate run-boundary` compares `run`,
with every other field of its entries. -/
def dependents : List String :=
  Upgrade.workspaces.filter (!["core", ".", "run", standalone].contains ·)

/-- How the manifest called `which` differs from core's Git pins and from the checkout's folders. -/
def manifestProblems (which : String) (core : List GitPin) (pins : Pins) : List String :=
  (match gitPinDisagreements which "core" pins.git core with
    | [] => []
    | ds => [s!"{which} and core manifests disagree: {"; ".intercalate ds}"]) ++
  pins.paths.filterMap (·.problem which)

/-- No line means that the manifest holds exactly core's Git pins and that Lake builds each of its
`checkoutPackages` from the checkout's own folder. -/
theorem manifestProblems_eq_nil_iff (which : String) (core : List GitPin) (pins : Pins) :
    manifestProblems which core pins = [] ↔
    ((pins.git.map GitPin.name).Nodup ∧ (core.map GitPin.name).Nodup ∧
      ∀ p, p ∈ pins.git ↔ p ∈ core) ∧ ∀ p ∈ pins.paths, p.Ok := by
  simp only [manifestProblems, List.append_eq_nil_iff, List.filterMap_eq_nil_iff,
    PathPin.problem_eq_none_iff, ← gitPinDisagreements_eq_nil_iff_mem which "core"]
  refine and_congr_left fun _ => ?_
  split <;> simp_all

/-- The lines for the dependent manifests that cannot be read or have `manifestProblems`. -/
def dependentProblems (core : List GitPin) (deps : List (String × Except String Pins)) :
    List String :=
  deps.flatMap fun (ws, read) =>
    match read with
    | .error e => [e]
    | .ok pins => manifestProblems ws core pins

/-- No line means that every dependent manifest was read, holds exactly core's Git pins, and has
Lake build each of its `checkoutPackages` from the checkout's own folder. -/
theorem dependentProblems_eq_nil_iff (core : List GitPin)
    (deps : List (String × Except String Pins)) :
    dependentProblems core deps = [] ↔
    ∀ d ∈ deps, ∃ pins, d.2 = .ok pins ∧
      ((pins.git.map GitPin.name).Nodup ∧ (core.map GitPin.name).Nodup ∧
        ∀ p, p ∈ pins.git ↔ p ∈ core) ∧ ∀ p ∈ pins.paths, p.Ok := by
  simp only [dependentProblems, List.flatMap_eq_nil_iff]
  refine forall₂_congr fun d _ => ?_
  obtain ⟨ws, read⟩ := d
  cases read with
  | error e => simp
  | ok pins => simp [manifestProblems_eq_nil_iff]

example : gitPinDisagreements "root" "core" [] [] = [] := by decide

example : gitPinDisagreements "root" "core" [⟨"a", "u", "1", none⟩] [⟨"a", "u", "1", none⟩] = [] := by decide

#guard gitPinDisagreements "root" "core" [⟨"a", "u", "1", none⟩] [⟨"a", "u", "2", none⟩] ==
  ["package a differs between the root and core lake-manifest.json: rev"]

#guard gitPinDisagreements "root" "core" [⟨"a", "u", "1", none⟩] [⟨"a", "u", "1", some "d"⟩] ==
  ["package a differs between the root and core lake-manifest.json: subDir"]

example : gitPinDisagreements "root" "core" [⟨"a", "u", "1", none⟩] [] =
    ["package a is in the root lake-manifest.json and missing from the core lake-manifest.json"] := by
  decide

example : gitPinDisagreements "root" "core" [] [⟨"a", "u", "1", none⟩] =
    ["package a is in the core lake-manifest.json and missing from the root lake-manifest.json"] := by
  decide

example : gitPinDisagreements "root" "core" [⟨"a", "u", "1", none⟩, ⟨"a", "u", "1", none⟩] [⟨"a", "u", "1", none⟩] =
    ["package a is duplicated in the root lake-manifest.json"] := by decide

structure Roots where
  sysroot : System.FilePath
  /-- The real path of this checkout's core build, when it exists. -/
  core : Option System.FilePath
  packages : Array (String × System.FilePath)

private def jsonStr (j : Json) (k : String) : Except String String := do
  (← j.getObjVal? k).getStr?

private def badComponent (c : String) : Bool :=
  c.isEmpty || c == "." || c == ".."

def parsePackagesDir (j : Json) : Except String System.FilePath := do
  let s ← jsonStr j "packagesDir"
  let p : System.FilePath := s
  if s.isEmpty || p.isAbsolute || p.components.any badComponent then
    throw s!"root lake-manifest.json packagesDir {s} is not a relative path inside the workspace"
  return p

private def badPackageName (name : String) : Bool :=
  name.isEmpty || name == "." || name == ".." ||
    name.toList.any fun c => c == '/' || c == '\\' || c == '\n' || c == '\r'

def packageNames (which : String) (j : Json) : Except String (List String) := do
  let arr ← (← j.getObjVal? "packages").getArr?
  let mut names : List String := []
  let mut out : List String := []
  for entry in arr do
    let name ← jsonStr entry "name"
    if badPackageName name then
      throw s!"{which} lake-manifest.json package name {name} is not a single path component"
    if names.contains name then
      throw s!"{which} lake-manifest.json duplicates package {name}"
    names := name :: names
    out := out ++ [name]
  return out

def parseGitPins (which : String) (j : Json) : Except String (List GitPin) := do
  let arr ← (← j.getObjVal? "packages").getArr?
  let mut pins : List GitPin := []
  for entry in arr do
    let ty ← jsonStr entry "type"
    match ty with
    | "path" => pure ()
    | "git" =>
      let name ← jsonStr entry "name"
      let field (k : String) : Except String String := do
        match jsonStr entry k with
        | .ok s =>
          if s.isEmpty then
            throw s!"{which} lake-manifest.json git package {name} lacks a name, url, or rev"
          pure s
        | .error _ =>
          throw s!"{which} lake-manifest.json git package {name} lacks a name, url, or rev"
      let url ← field "url"
      let rev ← field "rev"
      if badPackageName name then
        throw s!"{which} lake-manifest.json git package {name} lacks a name, url, or rev"
      let subDir ← match entry.getObjVal? "subDir" with
        | .error _ | .ok .null => pure none
        | .ok (.str s) => pure (some s)
        | .ok _ => throw s!"{which} lake-manifest.json git package {name} has a subDir that is not a string"
      pins := pins ++ [⟨name, url, rev, subDir⟩]
    | other =>
      throw s!"{which} lake-manifest.json has unknown package type {other}"
  return pins

/-- The package name that Lake reads from a manifest: `«mitos-core»` is `mitos-core`. -/
def packageName (s : String) : Name :=
  match s.toName with
  | .anonymous => .mkSimple s
  | n => n

#guard packageName "«mitos-core»" == .mkSimple "mitos-core"
#guard packageName "mitos-core" == .mkSimple "mitos-core"
#guard packageName "acme" == .mkSimple "acme"

/-- The entries of `checkoutPackages` in a manifest. -/
def parsePathEntries (which : String) (j : Json) : Except String (List PathEntry) := do
  let arr ← (← j.getObjVal? "packages").getArr?
  arr.toList.filterMapM fun entry => do
    let name := packageName (← jsonStr entry "name")
    let some folder := checkoutPackages.lookup name | return none
    let start := s!"{which} lake-manifest.json package {name.toString (escape := false)}"
    unless (← jsonStr entry "type") == "path" do
      throw s!"{start} is not a path package"
    let .ok dir := jsonStr entry "dir" | throw s!"{start} lacks a dir"
    let copy ← match entry.getObjVal? "copy" with
      | .error _ | .ok .null => pure false
      | .ok (.bool b) => pure b
      | .ok _ => throw s!"{start} has a copy field that is not a boolean"
    return some { name, folder, dir, copy }

def readManifest (path : System.FilePath) (which : String) : IO Json := do
  let txt ← try
    IO.FS.readFile path
  catch e =>
    throw <| IO.userError s!"{which} manifest {path} cannot be read: {e}"
  match Json.parse txt with
  | .ok j => return j
  | .error e => throw <| IO.userError s!"{which} manifest {path} is not JSON: {e}"

private def liftExcept (r : Except String α) : IO α :=
  match r with
  | .ok a => pure a
  | .error e => throw <| IO.userError e

/-- The Git pins of a parsed manifest, once every package name in it is a unique path component. -/
def gitPinsOf (which : String) (j : Json) : Except String (List GitPin) := do
  discard <| packageNames which j
  parseGitPins which j

private def realPathOf (p : System.FilePath) : IO (Except String String) := do
  try return .ok (← realPathNormalized p).toString
  catch e => return .error s!"{e}"

/-- The pins of the parsed manifest of the workspace at `dir`, which its path entries start from. -/
private def pinsOf (which : String) (dir : System.FilePath) (j : Json) : IO (Except String Pins) := do
  match gitPinsOf which j, parsePathEntries which j with
  | .error e, _ | _, .error e => return .error e
  | .ok git, .ok entries =>
    let paths ← entries.mapM fun entry => return { entry with
      found := ← realPathOf (dir / entry.dir), want := ← realPathOf entry.folder }
    return .ok { git, paths }

/-- Compare the root manifest with core's and with this checkout's folders. -/
def manifestStatus : IO UInt32 := do
  try
    let root ← readManifest "lake-manifest.json" "root"
    let core ← readManifest "core/lake-manifest.json" "core"
    discard <| liftExcept (parsePackagesDir root)
    let rootPins ← liftExcept (← pinsOf "root" "." root)
    let corePins ← liftExcept (gitPinsOf "core" core)
    let problems := manifestProblems "root" corePins rootPins
    for p in problems do
      IO.println (ciLine p)
    return if problems.isEmpty then 0 else 1
  catch e =>
    IO.println (ciLine s!"{e}")
    return 1

private def readPins (dir : String) : IO (Except String Pins) := do
  try pinsOf dir dir (← readManifest (Upgrade.file dir "lake-manifest.json") dir)
  catch e => return .error s!"{e}"

private def standaloneProblem : IO (List String) := do
  let path := Upgrade.file standalone "lake-manifest.json"
  try
    match Upgrade.parseManifest true (← IO.FS.readFile path) with
    | .ok _ => return []
    | .error e => return [s!"{path} must list no packages and use .lake/packages: {e}"]
  catch e => return [s!"{path} cannot be read: {e}"]

/-- Compare the other workspaces' manifests with core's and with this checkout's folders. These
workspaces check their packages out into core's folder, so another pin there would move the packages
that the trusted build reads.
`manifestStatus` prints why core's own manifest cannot be read. -/
def dependentStatus : IO UInt32 := do
  let .ok core ← readPins "core" | return 1
  let read ← dependents.mapM fun ws => return (ws, ← readPins ws)
  let problems := dependentProblems core.git read ++ (← standaloneProblem)
  for p in problems do
    IO.println (ciLine p)
  return if problems.isEmpty then 0 else 1

def moduleOLeanSuffix (mod : Name) : Except String (List String) :=
  let rec go : Name → Except String (List String)
    | .anonymous => .ok []
    | .str p s => do
      if s.isEmpty then
        throw s!"module {mod} has an empty component"
      return (← go p) ++ [s]
    | .num _ _ => .error s!"module {mod} has a numeric component"
  do
    let cs ← go mod
    match cs.getLast? with
    | none => .error s!"module {mod} is anonymous"
    | some last => .ok (cs.dropLast ++ [last ++ ".olean"])

def oleanPlace (mod : Name) : IO (System.FilePath × System.FilePath) := do
  let file ← findOLean mod
  let real ← realPathNormalized file
  let suf ← liftExcept (moduleOLeanSuffix mod)
  match suf.isSuffixOf? real.components with
  | none =>
    throw <| IO.userError s!"olean path {real} does not end with the path of module {mod}"
  | some root =>
    return (file, ← realPathNormalized (System.mkFilePath root))

def oleanRoot (mod : Name) : IO System.FilePath := do
  let (_, root) ← oleanPlace mod
  return root

def lakeBeside (olean : System.FilePath) : IO Bool := do
  let marked (p : System.FilePath) : IO Bool := do
    let hash := System.FilePath.mk (p.toString ++ ".hash")
    let trace := p.withExtension "trace"
    return (← hash.pathExists) || (← trace.pathExists)
  if ← marked olean then return true
  marked (← realPathNormalized olean)

def specSource (oleanRoot : System.FilePath) (mod : Name) : Option System.FilePath :=
  match coreBuildSuffix.isSuffixOf? oleanRoot.components with
  | none => none
  | some repo => some (modToFilePath (System.mkFilePath repo / "core") mod "lean")

def loadRoots : IO Roots := do
  let sysroot ← realPathNormalized ((← findSysroot) / "lib" / "lean")
  let core ← try some <$> realPathNormalized (System.mkFilePath coreBuildSuffix) catch _ => pure none
  let loaded : Option (System.FilePath × List String) ← try
    let j ← readManifest "lake-manifest.json" "root"
    pure (some (← liftExcept (parsePackagesDir j), ← liftExcept (packageNames "root" j)))
  catch _ =>
    pure none
  let mut packages : Array (String × System.FilePath) := #[]
  if let some (dir, names) := loaded then
    for name in names do
      let pkgRoot := dir / name
      if ← pkgRoot.isDir then
        packages := packages.push (name, ← realPathNormalized pkgRoot)
  return { sysroot, core, packages }

def underComponents (dir root : List String) : Bool :=
  !dir.isEmpty && dir.isPrefixOf root

def packageAtComponents (packages : List (String × List String)) (root : List String) : Option String :=
  let best := packages.foldl (init := none) fun best (name, dir) =>
    if underComponents dir root then
      match best with
      | none => some (name, dir.length)
      | some (prev, k) => if dir.length > k then some (name, dir.length) else some (prev, k)
    else
      best
  best.map (·.1)

def originOfComponents (sysroot : List String) (core : Option (List String))
    (packages : List (String × List String)) (mod : Name) (root : List String) (shown : String) : Except String Origin :=
  match packageAtComponents packages root with
  | some name =>
    if (`Mitos.Core).isPrefixOf mod then
      .error s!"module {mod} is Mitos.Core.* but its .olean is in package {name}"
    else
      .ok (.package name)
  | none =>
    if root == sysroot then
      .ok .toolchain
    else if core == some root && (`Mitos.Core).isPrefixOf mod then
      .ok .spec
    else
      .error s!"module {mod} .olean at {shown} is not the toolchain, core's build, or a package in the root manifest"

/-- Only a `Mitos.Core` module that was compiled into this checkout's own core build is spec. -/
theorem originOfComponents_spec {sysroot root : List String} {core : Option (List String)}
    {packages : List (String × List String)} {mod : Name} {shown : String}
    (h : originOfComponents sysroot core packages mod root shown = .ok .spec) :
    core = some root ∧ (`Mitos.Core).isPrefixOf mod = true := by
  unfold originOfComponents at h
  split at h
  · split at h <;> simp at h
  · split at h
    · simp at h
    · split at h
      · simp_all
      · simp at h

def originOf (roots : Roots) (mod : Name) (root : System.FilePath) : Except String Origin :=
  originOfComponents roots.sysroot.components (roots.core.map (·.components))
    (roots.packages.toList.map fun (n, dir) => (n, dir.components)) mod root.components (toString root)

example : underComponents [".lake", "packages", "badname"]
    [".lake", "packages", "badname", "core", ".lake", "build", "lib", "lean"] = true := by
  decide

example : underComponents [".lake", "packages", "bad"]
    [".lake", "packages", "badname", "core", ".lake", "build", "lib", "lean"] = false := by
  decide

example : packageAtComponents [("badname", ["", "repo", ".lake", "packages", "badname"])]
    ["", "repo", ".lake", "packages", "badname", "core", ".lake", "build", "lib", "lean"] = some "badname" := by
  decide

example : packageAtComponents [] ["", "repo", "core", ".lake", "build", "lib", "lean"] = none := by
  decide

example : coreBuildSuffix.isSuffixOf ["", "repo", ".lake", "build", "lib", "lean"] = false := by
  decide

def cleanLexical : List String → List String
  | "" :: rest => "" :: rest.filter (fun c => !c.isEmpty && c != ".")
  | cs => cs.filter (fun c => !c.isEmpty && c != ".")

def lexicalComponents (p : System.FilePath) : List String :=
  cleanLexical p.components

def pathOfComponents : List String → System.FilePath
  | [""] => "/"
  | cs => System.mkFilePath cs

def popComponent : List String → List String
  | [] => []
  | [""] => [""]
  | cs => cs.dropLast

def nextEnteredPackage (pkgDirBase cur : List String) (entered : Option String) (c : String) :
    Option String :=
  if entered.isNone && cur == pkgDirBase then some c else entered

def trackLexicalPackage (pkgDirBase : List String) (parts : List String) :
    Option String × List String :=
  parts.foldl (init := (none, [""])) fun (entered, cur) c =>
    let entered' := nextEnteredPackage pkgDirBase cur entered c
    let cur' := if c == ".." then popComponent cur else cur ++ [c]
    (entered', cur')

example : cleanLexical ["", "a", "", "b", ".", "..", "c", ""] = ["", "a", "b", "..", "c"] := by
  decide

example : cleanLexical [".", ".lake", "packages", "evil", "..", "..", "..", "out"] =
    [".lake", "packages", "evil", "..", "..", "..", "out"] := by decide

example : trackLexicalPackage ["", "ws", ".lake", "packages"]
    ["ws", "core", "..", ".lake", "packages", "symroot", ".lake", "build", "lib", "lean"] =
    (some "symroot", ["", "ws", ".lake", "packages", "symroot", ".lake", "build", "lib", "lean"]) := by
  decide

example : trackLexicalPackage ["", "ws", ".lake", "packages"]
    ["ws", ".lake", "packages", "evil", "..", "..", "..", "core", ".lake", "build", "lib", "lean"] =
    (some "evil", ["", "ws", "core", ".lake", "build", "lib", "lean"]) := by
  decide

example : trackLexicalPackage ["", "ws", ".lake", "packages"]
    ["ws", ".lake", "packages", "..", "out"] = (some "..", ["", "ws", ".lake", "out"]) := by
  decide

example : trackLexicalPackage ["", "ws", ".lake", "packages"]
    ["ws", "core", ".lake", "build", "lib", "lean"] =
    (none, ["", "ws", "core", ".lake", "build", "lib", "lean"]) := by
  decide

example : popComponent ["", "ws", "a"] = ["", "ws"] ∧ popComponent [""] = [""] := by decide

def resolveTrackedEntry (cwd : System.FilePath) (pkgDirBase? : Option (List String))
    (entry : System.FilePath) : IO (Except (Option String × String) (Option String × List String)) := do
  let absEntry := if entry.isAbsolute then entry else cwd / entry
  let parts := match lexicalComponents absEntry with
    | "" :: rest => rest
    | cs => cs
  let mut cur : List String := [""]
  let mut entered : Option String := none
  for c in parts do
    if let some pkgDirBase := pkgDirBase? then
      entered := nextEnteredPackage pkgDirBase cur entered c
    if c == ".." then
      cur := popComponent cur
    else
      let next := pathOfComponents (cur ++ [c])
      let existsEntry ← try
        discard <| next.symlinkMetadata
        pure true
      catch _ =>
        pure false
      if existsEntry then
        try
          let real ← realPathNormalized next
          cur := lexicalComponents real
        catch e =>
          return .error (entered, s!"path component {next} cannot be resolved: {e}")
      else
        cur := cur ++ [c]
  return .ok (entered, cur)

def checkLeanPathEntries (cwd : System.FilePath) (pkgDir : System.FilePath)
    (entries : List System.FilePath) : IO (List String) := do
  let pkgDirBase ← match ← resolveTrackedEntry cwd none pkgDir with
    | .ok (_, cs) => pure cs
    | .error (_, e) => return [s!"packagesDir {pkgDir} cannot be resolved: {e}"]
  let mut errs : List String := []
  for entry in entries do
    match ← resolveTrackedEntry cwd (some pkgDirBase) entry with
    | .error (some name, e) =>
      errs := errs ++ [s!"LEAN_PATH entry {entry} for package {name}: {e}"]
    | .error (none, e) =>
      errs := errs ++ [s!"LEAN_PATH entry {entry}: {e}"]
    | .ok (none, _) => pure ()
    | .ok (some name, resolved) =>
      if name == ".." then
        errs := errs ++ [s!"LEAN_PATH entry {entry} escapes {pkgDir}"]
      else
        let pkgRoot := pkgDir / name
        match ← resolveTrackedEntry cwd none pkgRoot with
        | .error (_, e) =>
          errs := errs ++ [s!"LEAN_PATH entry {entry} for package {name}: {e}"]
        | .ok (_, realPkg) =>
          if realPkg != pkgDirBase ++ [name] then
            errs := errs ++ [s!"package {name} at {pkgRoot} resolves to {pathOfComponents realPkg}, outside {pathOfComponents (pkgDirBase ++ [name])}"]
          else unless underComponents realPkg resolved do
            errs := errs ++ [s!"LEAN_PATH entry {entry} for package {name} resolves to {pathOfComponents resolved}, outside {pathOfComponents realPkg}"]
  return errs

private inductive LeanPathStep where
  | clear
  | manifestRefused
  | blocked (msgs : List String)

private def leanPathStep : IO LeanPathStep := do
  let pkgDir ← try
    let root ← readManifest "lake-manifest.json" "root"
    liftExcept (parsePackagesDir root)
  catch _ =>
    return .manifestRefused
  let some raw ← IO.getEnv "LEAN_PATH" | return .clear
  let cwd ← IO.Process.getCurrentDir
  let errs ← checkLeanPathEntries cwd pkgDir (System.SearchPath.parse raw)
  if errs.isEmpty then
    return .clear
  return .blocked errs

def leanPathStatus : IO UInt32 := do
  match ← leanPathStep with
  | .clear | .manifestRefused => return 0
  | .blocked msgs =>
    for msg in msgs do
      IO.println (ciLine msg)
    return 1

def classify (roots : Roots) (mod : Name) : IO (Except String Origin) := do
  let placed ← try
    pure (← oleanPlace mod)
  catch e =>
    return .error s!"module {mod}: {e}"
  let (file, root) := placed
  match originOf roots mod root with
  | .error e => return .error e
  | .ok .toolchain =>
    if ← lakeBeside file then
      return .error s!"module {mod} .olean at {root} is the toolchain but a Lake .trace or .olean.hash sits beside it"
    return .ok .toolchain
  | .ok .spec =>
    match specSource root mod with
    | none =>
      return .error s!"module {mod} .olean at {root} is counted as spec but its build path has no core source root"
    | some src =>
      unless ← src.pathExists do
        return .error s!"module {mod} .olean at {root} is counted as spec but {src} does not exist"
      return .ok .spec
  | .ok o => return .ok o

/-- Raises with one line for each imported module that is not the toolchain's, a package's of the
root manifest or, for `Mitos.Core`, this checkout's own. -/
def refuseMisplaced (env : Environment) : IO Unit := do
  let roots ← loadRoots
  let mut msgs : Array String := #[]
  for mod in env.header.moduleNames do
    match ← classify roots mod with
    | .error e => msgs := msgs.push e
    | .ok .spec => pure ()
    | .ok .toolchain =>
      if (`Mitos.Core).isPrefixOf mod then
        msgs := msgs.push s!"module {mod} is Mitos.Core.* but its .olean is in the toolchain"
    | .ok (.package name) =>
      if (`Mitos.Core).isPrefixOf mod then
        msgs := msgs.push s!"module {mod} is Mitos.Core.* but its .olean is in package {name}"
  unless msgs.isEmpty do
    throw <| IO.userError ("\n".intercalate msgs.toList)

def unreached (sources : List Name) (reached : Name → Bool) : List Name :=
  sources.filter (!reached ·)

theorem mem_unreached {sources : List Name} {reached : Name → Bool} {m : Name} :
    m ∈ unreached sources reached ↔ m ∈ sources ∧ reached m = false := by
  simp [unreached]

theorem unreached_eq_nil_iff (sources : List Name) (reached : Name → Bool) :
    unreached sources reached = [] ↔ ∀ m ∈ sources, reached m = true := by
  simp [unreached, List.filter_eq_nil_iff]

def moduleDir (base : System.FilePath) (root : Name) : System.FilePath :=
  modToFilePath base root ""

def libraryModules (root : Name) (rootIsFile : Bool) (inFolder : List Name) : List Name :=
  if rootIsFile then root :: inFolder else inFolder

theorem unreached_libraryModules_eq_nil_iff (root : Name) (rootIsFile : Bool)
    (inFolder : List Name) (reached : Name → Bool) :
    unreached (libraryModules root rootIsFile inFolder) reached = [] ↔
      (rootIsFile = true → reached root = true) ∧ ∀ m ∈ inFolder, reached m = true := by
  cases rootIsFile <;> simp [unreached_eq_nil_iff, libraryModules]

/-- Lake's
`Glob.forEachModuleIn` walks the folder with this same `forEachModuleInDir`, so a file in the
folder is here exactly when the library's glob names it as a module. -/
def sourceModules (base : System.FilePath) (root : Name) : IO (Array Name) := do
  let out ← IO.mkRef #[]
  forEachModuleInDir (moduleDir base root) fun m => out.modify (·.push (root ++ m))
  let inFolder := (← out.get).qsort (·.toString < ·.toString)
  let rootIsFile ← (modToFilePath base root "lean").pathExists
  return (libraryModules root rootIsFile inFolder.toList).toArray

def coreSrcDir : System.FilePath := "core"

/-- Whether `core` imports every module of the trusted core, with a line for each that it does not. -/
def reachStatus (core : ImportedRoot) : IO UInt32 := do
  let root := core.root
  let scan : Name := `Mitos.Core
  let dir := moduleDir coreSrcDir scan
  unless ← dir.isDir do
    IO.println (ciLine s!"{dir} is not a folder here, so its modules cannot be checked: run manifests from the repository root")
    return 1
  let srcs ← sourceModules coreSrcDir scan
  let missed := unreached srcs.toList core.env.header.moduleNames.contains
  if missed.isEmpty then
    let places := if srcs.contains scan then s!"{modToFilePath coreSrcDir scan "lean"} and {dir}/" else s!"{dir}/"
    IO.println (ciLine s!"every spec module is reached from {root} ({srcs.size} modules in {places})")
    return 0
  for m in missed do
    IO.println (ciLine s!"{modToFilePath coreSrcDir m "lean"}: {root} does not import {m}, directly or transitively")
  let n := missed.length
  let (noun, verb, it) := if n == 1 then ("module", "is", "it") else ("modules", "are", "each")
  let (deletable, mustStay) := missed.partition (· != scan)
  let delete :=
    if mustStay.isEmpty then ", or delete it"
    else if deletable.isEmpty then ""
    else s!", or delete it if it is under {dir}/"
  IO.println (ciLine s!"{n} spec {noun} {verb} not reached from {root}: import {it} from {modToFilePath coreSrcDir root "lean"}, which is a spec change{delete}")
  return 1

/-- The command. Every check runs, so one failure does not hide another. -/
def cli : IO UInt32 := do
  let man ← manifestStatus
  let deps ← dependentStatus
  let lp ← leanPathStatus
  try
    let core ← importRoot `Mitos.Core.Spec
    refuseMisplaced core.env
    let reach ← reachStatus core
    if man != 0 || deps != 0 || lp != 0 || reach != 0 then return 1
    IO.println "every manifest holds core's pins"
    return 0
  catch e =>
    IO.println (ciLine s!"{e}")
    return 1

end MitosGate.Manifests
