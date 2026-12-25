module

public import Lake.Load.Manifest
public import Lake.Load.Toml
public import Lake.Toml.Load
public import Lean.Parser.Extension
public import Mitos.Core.Spec.LeanProvider
public import MitosTable

@[expose] public section

/-!
# The build context of a Lake folder (#1390)

`Inputs.context` builds the `Context` of `Mitos.Core.Spec.LeanProvider` from a folder's Lake file, its
manifest and the Lake files of the packages that the manifest lists. It reads them with the
decoders of the pinned toolchain's Lake, which only parse. A `lakefile.lean` is a program, so it is
never loaded: its package has the targets that a person read there (`Inputs.reviewed`), or none.

A `lakefile.toml` counts only when Lake's own `loadTomlConfig` accepts it, so a file that Lake
refuses, such as one that declares a target twice, gives no target. Lake replaces manifest entries
by those of `.lake/package-overrides.json`, which is not read: a context with that file has a
package that nothing is known about. Overrides given on the command line (`lake --packages`) stand in
no file, so the pilot does not see them.

The decoding is glue around Lake's functions. The decision about folders is `enter`.
-/

namespace MitosRun.LeanPilot

open Lean (Name)
open Mitos.LeanProvider

/-! ## Folders -/

/-- Where a walk along a relative path stands: in a repository, or in the folder that holds the
repositories that are checked out side by side. -/
inductive Cursor where
  | inside (repo : String) (path : List String)
  | between

/-- Whether one of the files lies under the folder. The files hold no link, so the folder is then a
real one. -/
def holds (files : List Loc) (repo : String) (path : List String) : Bool :=
  files.any fun f => f.repo == repo && path.isPrefixOf f.path && f.path != path

/-- One part of a path. Lake passes a path on as written, so `t/../u` needs the folder `t`, and leads
elsewhere when `t` is a link. A `..` is followed only out of a folder that holds a known file. -/
def step (files : List Loc) (siblings : List String) : Cursor → String → Option Cursor
  | c, "" => some c
  | c, "." => some c
  | .inside r p, ".." =>
    if !holds files r p then none
    else if p.isEmpty then if siblings.contains r then some .between else none
    else some (.inside r p.dropLast)
  | .between, ".." => none
  | .inside r p, d => some (.inside r (p ++ [d]))
  | .between, d => if siblings.contains d then some (.inside d []) else none

def Cursor.loc? : Cursor → Option Loc
  | .inside r p => some ⟨r, p⟩
  | .between => none

/-- The folder that `rel` names from `base`. A pinned repository has no known neighbour, so a path
that leaves it leads nowhere, unless it is one of the `siblings`. -/
def enter (files : List Loc) (siblings : List String) (base : Loc) (rel : String) : Option Loc :=
  if rel.toList.head? = some '/' then none
  else ((MitosTable.splitStr '/' rel).foldlM (step files siblings) (.inside base.repo base.path)).bind
    Cursor.loc?

/-- A path that starts in a repository without known neighbours stays in it. -/
theorem enter_repo {files : List Loc} {siblings : List String} {base l : Loc} {rel : String}
    (hb : base.repo ∉ siblings) (h : enter files siblings base rel = some l) : l.repo = base.repo := by
  unfold enter at h
  split at h
  · simp at h
  · obtain ⟨c, hc, hl⟩ := Option.bind_eq_some_iff.1 h
    have key : ∀ (ds : List String) (p : List String) (c : Cursor),
        ds.foldlM (step files siblings) (.inside base.repo p) = some c → ∃ q, c = .inside base.repo q := by
      intro ds
      induction ds with
      | nil => intro p c h; simp at h; exact ⟨p, h.symm⟩
      | cons d ds ih =>
        intro p c h
        simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨c1, h1, h2⟩ := h
        have : ∃ q, c1 = .inside base.repo q := by
          unfold step at h1
          split at h1
          case h_3 r p' =>
            split at h1
            · simp at h1
            · split at h1 <;> simp_all
              exact ⟨_, h1.symm⟩
          all_goals first
            | exact ⟨_, (Option.some.inj h1).symm⟩
            | (simp_all; done)
            | (simp_all; exact ⟨_, h1.symm⟩)
        obtain ⟨q, rfl⟩ := this
        exact ih _ _ h2
    obtain ⟨q, rfl⟩ := key _ _ _ hc
    simp only [Cursor.loc?, Option.some.injEq] at hl
    subst hl; rfl

/-! ## Lake files -/

/-- A piece of a Lake file, as written, with its first byte. -/
structure Written where
  start : Nat
  text : String
  deriving DecidableEq, Repr

/-- A target and the bytes that declare it. `root` holds the `roots` of a library and the `root` of
an executable. A key that the file leaves out has no bytes, and Lake's default holds. -/
structure Declared where
  target : Target
  name : Option Written
  srcDir : Option Written := none
  root : Option Written := none
  globs : Option Written := none
  deriving DecidableEq, Repr

/-- The parts of a name, or `none` for a numeric part, which no file has. -/
def modParts : Name → Option Module
  | .anonymous => some []
  | .str n s => (modParts n).map (· ++ [s])
  | .num .. => none

def globOf : Lake.Glob → Option Glob
  | .one n => (modParts n).map .one
  | .submodules n => (modParts n).map .submodules
  | .andSubmodules n => (modParts n).map .andSubmodules

/-- The bytes of a TOML value. A file with a carriage return gives none, because Lean's positions
count its CRLF as one byte. -/
def writtenAt (text : String) (v : Lake.Toml.Value) : Option Written := do
  if text.toList.contains '\r' then none
  let a ← v.ref.getPos?
  let b ← v.ref.getTailPos?
  return ⟨a.byteIdx, String.Pos.Raw.extract text a b⟩

/-- What a decoder of Lake's gives when it reports no error. -/
def decoded {α : Type} (what : String) (x : Lake.Toml.DecodeM α) : Except String α :=
  match x.run #[] with
  | .ok a errors => if errors.isEmpty then .ok a else .error s!"{what} does not decode"

/-- The folder of a target, from the `srcDir` of its package and its own. -/
def sourceDir (files : List Loc) (siblings : List String) (dir : Loc) (package target : System.FilePath) :
    Except String Loc :=
  match enter files siblings dir (package / target).toString with
  | some l => .ok l
  | none => .error s!"the source folder {package}/{target} is not a known folder"

def targetsOf (files : List Loc) (siblings : List String) (package : String) (dir : Loc) (text : String)
    (t : Lake.Toml.Table) : Except String (List Declared) := do
  let config : Lake.PackageConfig .anonymous .anonymous ←
    decoded "the package" (Lake.PackageConfig.decodeToml t)
  let tables (key : Name) : Except String (List (Name × Lake.Toml.Table)) :=
    match t.find? key with
    | none => .ok []
    | some v => decoded s!"{key}" do
      let vs ← Lake.Toml.tryDecode v.decodeValueArray
      vs.toList.mapM fun v => Lake.Toml.tryDecode do
        let t ← v.decodeTable
        return (Lake.stringToLegalOrSimpleName (← t.decode `name), t)
  let key (t : Lake.Toml.Table) (k : Name) := (t.find? k).bind (writtenAt text)
  let shown (n : Name) := n.toString (escape := false)
  let libs ← (← tables `lean_lib).mapM fun (n, t) => do
    let lib : Lake.LeanLibConfig n ← decoded s!"lean_lib {n}" (Lake.LeanLibConfig.decodeToml t)
    let some roots := lib.roots.toList.mapM modParts | throw s!"lean_lib {n} has a numeric root"
    let some globs := lib.globs.toList.mapM globOf | throw s!"lean_lib {n} has a numeric glob"
    let dir ← sourceDir files siblings dir config.srcDir lib.srcDir
    return { target := ⟨package, shown n, dir, .lib roots globs⟩, name := key t `name,
             srcDir := key t `srcDir, root := key t `roots, globs := key t `globs : Declared }
  let exes ← (← tables `lean_exe).mapM fun (n, t) => do
    let exe : Lake.LeanExeConfig n ← decoded s!"lean_exe {n}" (Lake.LeanExeConfig.decodeToml t)
    let some root := modParts exe.root | throw s!"lean_exe {n} has a numeric root"
    let dir ← sourceDir files siblings dir config.srcDir exe.srcDir
    return { target := ⟨package, shown n, dir, .exe root⟩, name := key t `name,
             srcDir := key t `srcDir, root := key t `root : Declared }
  return libs ++ exes

/-- A package name as text, when the text stands for that name alone. The names `x.y` and `«x.y»`
are two packages for Lake and one text here, so the second has none. -/
def packageName (n : Name) : Option String :=
  let shown := n.toString (escape := false)
  if Lake.stringToLegalOrSimpleName shown == n then some shown else none

theorem packageName_inj {a b : Name} {s : String} (ha : packageName a = some s)
    (hb : packageName b = some s) : a = b := by
  simp only [packageName, Option.ite_none_right_eq_some, beq_iff_eq, Option.some.injEq] at ha hb
  rw [← ha.1, ← hb.1, ha.2, hb.2]

/-- The names of the packages that a `lakefile.toml` requires, when Lake loads the file. Lake's
loader takes a path, so it gets a copy. -/
def lakeRequires (text : String) : IO (Except String (List String)) :=
  IO.FS.withTempDir fun tmp => do
    IO.FS.writeFile (tmp / "lakefile.toml") text
    let config : Lake.LoadConfig :=
      { lakeEnv := default, wsDir := tmp, relConfigFile := "lakefile.toml" }
    match ← (Lake.loadTomlConfig config).run? with
    | (some file, _) =>
      match file.depConfigs.toList.mapM (packageName ·.name) with
      | some names => return .ok names
      | none => return .error "it requires a package whose name holds an escaped dot"
    | (none, log) => return .error ("; ".intercalate (log.entries.toList.map (·.message)))

/-- The targets of a `lakefile.toml`, the package's name and the packages that it requires. -/
def readToml (files : List Loc) (siblings : List String) (package? : Option String) (dir : Loc) (text : String) :
    IO (Except String (String × List Declared × List String)) := do
  let requires ← lakeRequires text
  match ← (Lake.Toml.loadToml (Lean.Parser.mkInputContext text "lakefile.toml")).toBaseIO with
  | .error _ => return .error "it is not TOML"
  | .ok t => return do
    let name ← match package? with
      | some n => pure n
      | none =>
        let own ← decoded "the package's name" (Lake.Toml.tryDecode (t.decode `name))
        match packageName (Lake.stringToLegalOrSimpleName own) with
        | some n => pure n
        | none => throw "its name holds an escaped dot"
    return (name, ← targetsOf files siblings name dir text t, ← requires)

/-! ## Contexts -/

/-- A repository whose files are known. One without a URL is checked out beside the others. -/
structure Checkout where
  name : String
  url : Option String := none
  commit : Option String := none
  deriving DecidableEq, Repr

structure Inputs where
  checkouts : List Checkout
  /-- Files that are known. None is a link or lies behind one. -/
  files : List Loc
  /-- Whether `files` is every file of the checkouts. -/
  complete : Bool
  read : Loc → IO String
  /-- The targets that a person read in the `lakefile.lean` of a package in the folder `dir`. `file` is
  that file and `text` its content. -/
  reviewed : (package : String) → (dir file : Loc) → (text : String) → IO (List Declared)

def Inputs.siblings (i : Inputs) : List String :=
  (i.checkouts.filter (·.url.isNone)).map (·.name)

/-- A package of a context and where its evidence is. -/
structure Examined where
  package : Package
  dir : Option Loc
  config : String
  declared : List Declared
  /-- Why the package is not examined. -/
  problem : Option String := none

def dropSuffix (suffix s : String) : String :=
  if suffix.toList.isSuffixOf s.toList then String.ofList (s.toList.take (s.length - suffix.length))
  else s

/-- Two spellings of one Git URL. -/
def sameUrl (a b : String) : Bool := dropSuffix ".git" a == dropSuffix ".git" b

/-- Where the manifest puts a package, when that is a known checkout at the manifest's revision. Lake
builds a path package with `copy` from a folder under its packages directory, and keeps a copy that
is already there, so nothing is known about its files. -/
def Inputs.packageDir (i : Inputs) (base : Loc) : Lake.PackageEntrySrc → Option Loc
  | .path dir copy => if copy then none else enter i.files i.siblings base dir.toString
  | .git url rev _ subDir? => do
    let c ← i.checkouts.find? fun c => c.url.any (sameUrl url) && c.commit == some rev
    enter i.files i.siblings ⟨c.name, []⟩ ((subDir?.map (·.toString)).getD "")

def examine (i : Inputs) (package? : Option String) (dir : Option Loc) (config : String) :
    IO Examined := do
  let shown := package?.getD ""
  let unexamined (why : String) : Examined := ⟨⟨shown, .unexamined, [], []⟩, dir, config, [], some why⟩
  let some d := dir | return unexamined "no known checkout is the folder that Lake builds it from"
  let some file := enter i.files i.siblings d config | return unexamined "its Lake file is outside its checkout"
  unless i.files.contains file do return unexamined "its Lake file is not among the known files"
  let text ← i.read file
  if (System.FilePath.mk config).extension == some "toml" then
    match ← readToml i.files i.siblings package? d text with
    | .ok (name, ts, rs) => return ⟨⟨name, .toml, ts.map (·.target), rs⟩, dir, config, ts, none⟩
    | .error why => return unexamined s!"its Lake file is not read: {why}"
  else
    let ts ← i.reviewed shown d file text
    return ⟨⟨shown, .code, ts.map (·.target), []⟩, dir, config, ts, none⟩

/-- The context that `lake` has in the folder `dir`: its own package, then each package of its
manifest. A missing or unreadable manifest is a package that nothing is known about. -/
def Inputs.context (i : Inputs) (name : String) (dir : Loc) : IO (Context × List Examined) := do
  let at_ (f : String) : Loc := ⟨dir.repo, dir.path ++ [f]⟩
  let config := if i.files.contains (at_ "lakefile.lean") then "lakefile.lean" else "lakefile.toml"
  let own ← examine i none (some dir) config
  let unknown (why : String) (file := "lake-manifest.json") : Examined :=
    ⟨⟨file, .unexamined, [], []⟩, none, file, [], some why⟩
  let mut all := [own]
  if i.files.contains (at_ "lake-manifest.json") then
    match Lake.Manifest.parse (← i.read (at_ "lake-manifest.json")) with
    | .error _ => all := all ++ [unknown "the manifest does not parse"]
    | .ok m =>
      for e in m.packages do
        match packageName e.name with
        | some name =>
          all := all ++ [← examine i (some name) (i.packageDir dir e.src) e.configFile.toString]
        | none => all := all ++ [unknown s!"the package name {e.name} holds an escaped dot"]
  else all := all ++ [unknown "the manifest is not among the known files"]
  if i.files.contains ⟨dir.repo, dir.path ++ [".lake", "package-overrides.json"]⟩ then
    all := all ++ [unknown "it can replace any entry of the manifest" "package-overrides.json"]
  return (⟨name, all.map (·.package), i.complete, i.files⟩, all)

end MitosRun.LeanPilot
