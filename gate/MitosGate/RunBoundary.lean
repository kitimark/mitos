module

public import Lake.Toml
public import Lean.Data.Json
public import MitosGate.Base.Text
public import MitosGate.Util
import all Init.Data.List.SplitOn.Basic
import all Init.Data.ToString.Name
import all Lake.Toml.Data.Dict
import all Lean.Data.Name
import Init.Data.Ord.UInt
import Init.Data.Order.Lemmas
import Std.Data.TreeMap.Lemmas

@[expose] public section

/-!
`mitos-gate run-boundary [--built]`, run from the root of the tree it checks: the static checks of
the `run/` boundary, which `.github/scripts/run-boundary.sh` runs before it builds `run/` with
`examples/` moved aside, and the check of the build's executables, which it runs after the build.
The script keeps the glue: its lock, the leftover hold folder, the move, the build and the manifest
comparison. `Suite.RunBoundary` holds the cases.

Without `--built`, in this order, each check stopping the command at its first problem:

1. `layoutProblem`: `examples/` and `run/` are directories, not links; nothing is at
   `run/lakefile.lean`; `run/lakefile.toml`, `run/lake-manifest.json` and `core/lake-manifest.json`
   are regular files, not links (`layoutProblem_eq_none`).
2. `strayProblem`: every entry under `run/`, but `run/.lake` and what it holds, is a regular file or
   a directory (`strayProblem_eq_none`).
3. `trackedProblem`: inside a Git work tree, Git tracks no file under `run/.lake`.
4. `run/lean-toolchain` holds the bytes of the root `lean-toolchain`.
5. `schemaProblem`: `run/lakefile.toml`, read with `Lake.Toml.loadToml` as Lake reads it, fits the
   closed schema (`schemaProblem_eq_none`): the package `mitos-run`, `packagesDir`
   `../core/.lake/packages`, one requirement, `mitos-core` at `../core`, only the keys and values
   listed below, and every `lean_lib` and `lean_exe` named in `defaultTargets`.
6. `run/lake-manifest.json` and `core/lake-manifest.json` are each one JSON document, as Lake's
   reader (`Json.parse`) reads them, and `manifestProblem`: the run manifest's `packagesDir` is
   `../core/.lake/packages`, its one entry that is not a Git package is `mitosCore` field for
   field, and its Git packages are core's, `inherited` aside, as a multiset (`manifestProblem_eq_none`).

With `--built`: each `lean_exe` root `R` of `run/lakefile.toml` has a regular file
`run/.lake/build/ir/<R with . as />.c` with a line that starts `LEAN_EXPORT lean_object* _lean_main(`.

Each file is read with the reader Lake uses for it, so no file reads one way for the check and
another for Lake. A value in a message is printed as TOML (`Value.show`). `ofToml` and `tableOf`
turn the table Lake reads into the `Table` of step 5, and `lookup_tableOf` shows that the checks read
the entries Lake reads. Lake's TOML parser itself is trusted.
-/

namespace MitosGate.RunBoundary

open Lean (Json)
open Lake.Toml (RBDict)
open System (FilePath)

/-- A chain of checks with `<|>` passes when each check passes. -/
theorem or_eq_none {a b : Option String} : (a <|> b) = none ↔ a = none ∧ b = none := by
  cases a <;> simp [HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-! ## The tree -/

/-- What `lstat` finds at a path. -/
inductive Kind where
  /-- Nothing, or `lstat` failed. -/
  | none
  | file
  | dir
  | link
  /-- A pipe, a socket or a device. -/
  | other
  deriving DecidableEq, Repr

/-- What `lstat` finds at the paths of step 1. -/
structure Layout where
  examples : Kind
  run : Kind
  lakefileLean : Kind
  lakefileToml : Kind
  manifest : Kind
  coreManifest : Kind
  deriving DecidableEq, Repr

/-- The files that must be regular, in the order they are checked. -/
def Layout.files (l : Layout) : List (String × Kind) :=
  [("run/lakefile.toml", l.lakefileToml), ("run/lake-manifest.json", l.manifest),
    ("core/lake-manifest.json", l.coreManifest)]

def lakefileLeanMsg : String :=
  "run/lakefile.lean runs code when Lake loads it; run/ is configured by run/lakefile.toml only"

def layoutProblem (l : Layout) : Option String :=
  if l.examples ≠ .dir then some "examples/ is missing or is a symlink"
  else if l.run ≠ .dir then some "run/ is missing or is a symlink"
  else if l.lakefileLean ≠ .none then some lakefileLeanMsg
  else (l.files.find? (·.2 ≠ .file)).map fun f => s!"{f.1} is missing or is not a regular file"

theorem layoutProblem_eq_none {l : Layout} : layoutProblem l = none ↔
    l.examples = .dir ∧ l.run = .dir ∧ l.lakefileLean = .none ∧ l.lakefileToml = .file ∧
      l.manifest = .file ∧ l.coreManifest = .file := by
  unfold layoutProblem Layout.files
  by_cases h1 : l.examples = .dir <;> by_cases h2 : l.run = .dir <;>
    by_cases h3 : l.lakefileLean = .none <;> simp [h1, h2, h3, List.find?_eq_none]

/-- One entry under `run/`: its path as `find run` prints it, and its kind. -/
structure Entry where
  path : String
  kind : Kind
  deriving DecidableEq, Repr

def linkMsg (path : String) : String :=
  s!"{path} is a symbolic link; run/ holds no symbolic link, because Lake follows a link out of " ++
    "run/ and skips a directory link that dangles once examples/ is moved aside"

def otherMsg (path : String) : String :=
  s!"{path} is not a regular file or a directory; run/ holds only regular files and directories"

/-- A regular file or a directory. -/
def plain (k : Kind) : Bool := k == .file || k == .dir

/-- The first entry that is neither a regular file nor a directory, as `find ... -print -quit`
names it. -/
def strayProblem (es : List Entry) : Option String :=
  (es.find? (!plain ·.kind)).map fun e => if e.kind = .link then linkMsg e.path else otherMsg e.path

theorem strayProblem_eq_none {es : List Entry} :
    strayProblem es = none ↔ ∀ e ∈ es, e.kind = .file ∨ e.kind = .dir := by
  simp [strayProblem, plain, Classical.or_iff_not_imp_left]

/-- What Git says about `run/.lake`. -/
inductive GitView where
  /-- Not inside a work tree, or no Git: the check is skipped. -/
  | outside
  /-- `git ls-files` failed. -/
  | failed
  /-- What `git ls-files -- run/.lake` printed. -/
  | listed (out : String)
  deriving DecidableEq, Repr

def trackedMsg (first : String) : String :=
  s!"git tracks {first} under run/.lake; run/.lake holds no tracked file, because every build of " ++
    "run/ reads it"

/-- Output of newlines alone lists no file; otherwise the message names the first line. -/
def trackedProblem : GitView → Option String
  | .outside => none
  | .failed => some "git could not list the tracked files under run/.lake"
  | .listed out =>
    if out.toList.all (· == '\n') then none
    else some (trackedMsg ((Base.Text.linesOf out).headD ""))

theorem trackedProblem_eq_none {g : GitView} :
    trackedProblem g = none ↔ g = .outside ∨
      ∃ out, g = .listed out ∧ ∀ c ∈ out.toList, c = '\n' := by
  cases g with
  | outside => simp [trackedProblem]
  | failed => simp [trackedProblem]
  | listed out =>
    simp only [trackedProblem, reduceCtorEq, GitView.listed.injEq, exists_eq_left', false_or]
    split
    · rename_i h
      simpa using h
    · rename_i h
      simpa using h

/-! ## The lakefile -/

/-- A TOML value as `Lake.Toml` reads it, without its source positions. A key is the one name
component `Lake.Toml` gives it. -/
inductive Value where
  | str (s : String)
  | int (n : Int)
  /-- A float, as `Lake.Toml` prints it. -/
  | float (shown : String)
  | bool (b : Bool)
  /-- A date or a time, as `Lake.Toml` prints it. -/
  | time (shown : String)
  | arr (xs : List Value)
  | table (kvs : List (String × Value))
  deriving Repr, Inhabited

abbrev Table := List (String × Value)

/-- A TOML string, quoted and escaped as `Lake.Toml` prints one. -/
def quoted (s : String) : String := Lake.Toml.ppString s

mutual
/-- The value as TOML, inline. -/
def Value.show : Value → String
  | .str s => quoted s
  | .int n => toString n
  | .float s => s
  | .bool b => toString b
  | .time s => s
  | .arr xs => "[" ++ showList xs ++ "]"
  | .table kvs => "{" ++ showPairs kvs ++ "}"
def showList : List Value → String
  | [] => ""
  | [x] => x.show
  | x :: xs => x.show ++ ", " ++ showList xs
def showPairs : List (String × Value) → String
  | [] => ""
  | [(k, v)] => Lake.Toml.ppSimpleKey k ++ " = " ++ v.show
  | (k, v) :: kvs => Lake.Toml.ppSimpleKey k ++ " = " ++ v.show ++ ", " ++ showPairs kvs
end

/-- The value of key `k`. -/
def lookup (k : String) (t : Table) : Option Value := (t.find? (·.1 == k)).map (·.2)

/-- The top-level keys the schema allows. -/
def topKeys : List String :=
  ["name", "defaultTargets", "testDriver", "packagesDir", "requiresModuleSystem", "leanOptions",
    "require", "lean_lib", "lean_exe"]

/-- The Lean options the schema allows, each with a boolean value. -/
def optionKeys : List String := ["warningAsError", "autoImplicit", "relaxedAutoImplicit"]

def outside (what : String) : String :=
  s!"run/lakefile.toml has {what}, outside the schema that mitos-gate run-boundary allows; a key " ++
    "or value outside it is a gate/ change"

/-- `[A-Za-z_][A-Za-z0-9_]*`. `Char.isAlpha` and `Char.isAlphanum` hold only for ASCII letters and
digits. -/
def isComponent : List Char → Bool
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun c => c.isAlphanum || c == '_'

/-- `[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*`, a module name. -/
def isModule (s : String) : Bool := (s.toList.splitOn '.').all isComponent

/-- `[A-Za-z][A-Za-z0-9_-]*`, the name of a `lean_exe`. -/
def isExeName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => c.isAlpha && cs.all fun c => c.isAlphanum || c == '_' || c == '-'

example : isModule "Main" = true := by decide +kernel
example : isModule "Run_Test.A1.b" = true := by decide +kernel
example : isModule "_x" = true := by decide +kernel
example : isModule "invalid/root" = false := by decide +kernel
example : isModule "invalid root" = false := by decide +kernel
example : isModule "" = false := by decide +kernel
example : isModule "a..b" = false := by decide +kernel
example : isModule ".a" = false := by decide +kernel
example : isModule "a." = false := by decide +kernel
example : isModule "1a" = false := by decide +kernel
example : isModule "a.1" = false := by decide +kernel
example : isModule "«a»" = false := by decide +kernel
example : isModule "é" = false := by decide +kernel
example : isExeName "mitos-run" = true := by decide +kernel
example : isExeName "a_1-b" = true := by decide +kernel
example : isExeName "_a" = false := by decide +kernel
example : isExeName "-a" = false := by decide +kernel
example : isExeName "1a" = false := by decide +kernel
example : isExeName "" = false := by decide +kernel
example : isExeName "invalid name" = false := by decide +kernel
example : isExeName "a.b" = false := by decide +kernel

/-- The string at key `k`. -/
def strAt (k : String) (kvs : Table) : Option String :=
  match lookup k kvs with
  | some (.str s) => some s
  | _ => none

theorem strAt_eq_some {k s : String} {kvs : Table} :
    strAt k kvs = some s ↔ lookup k kvs = some (.str s) := by
  unfold strAt
  split
  · rename_i s' h
    simp [h]
  · rename_i h
    constructor
    · intro h'
      cases h'
    · intro h'
      exact absurd h' (h s)

/-- The string `want`. -/
def isStr (want : String) : Value → Bool
  | .str s => s == want
  | _ => false

/-- The one requirement the schema allows: `mitos-core` at `../core`, and no other key. -/
def coreRequire : Value → Bool
  | .arr [.table kvs] =>
    kvs.length == 2 && strAt "name" kvs == some "mitos-core" && strAt "path" kvs == some "../core"
  | _ => false

/-- What `coreRequire` takes: one table, `mitos-core` at `../core`, and no other key. -/
theorem coreRequire_eq_true {v : Value} (h : coreRequire v = true) :
    ∃ kvs, v = .arr [.table kvs] ∧ kvs.length = 2 ∧ lookup "name" kvs = some (.str "mitos-core") ∧
      lookup "path" kvs = some (.str "../core") := by
  unfold coreRequire at h
  split at h
  · rename_i kvs
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hl, hn⟩, hp⟩ := h
    exact ⟨kvs, rfl, hl, strAt_eq_some.mp hn, strAt_eq_some.mp hp⟩
  · cases h

/-- Key `k` is present and holds a value `ok` takes. -/
def fixedProblem (t : Table) (k : String) (ok : Value → Bool) : Option String :=
  match lookup k t with
  | none => some (outside s!"no {k}")
  | some v => if ok v then none else some (outside s!"{k} = {v.show}")

theorem fixedProblem_eq_none {t : Table} {k : String} {ok : Value → Bool} :
    fixedProblem t k ok = none ↔ ∃ v, lookup k t = some v ∧ ok v = true := by
  unfold fixedProblem
  split
  · rename_i h
    simp [h]
  · rename_i v h
    simp only [h, Option.some.injEq, exists_eq_left']
    split <;> simp_all

def moduleSystemProblem (t : Table) : Option String :=
  match lookup "requiresModuleSystem" t with
  | none | some (.bool true) => none
  | some v => some (outside s!"requiresModuleSystem = {v.show}, and only true is allowed")

def isBool : Value → Bool
  | .bool _ => true
  | _ => false

def optionsProblem (t : Table) : Option String :=
  match lookup "leanOptions" t with
  | none => none
  | some (.table kvs) =>
    (kvs.find? fun kv => !(optionKeys.contains kv.1 && isBool kv.2)).map fun kv =>
      outside s!"the Lean option {quoted kv.1} = {kv.2.show}"
  | some v => some (outside s!"leanOptions = {v.show}")

/-- The two kinds of target `run/` may declare. -/
inductive Target where
  | lib
  | exe
  deriving DecidableEq, Repr

def Target.key : Target → String
  | .lib => "lean_lib"
  | .exe => "lean_exe"

def Target.keys : Target → List String
  | .lib => ["name", "roots"]
  | .exe => ["name", "root", "supportInterpreter"]

def isModuleValue : Value → Bool
  | .str s => isModule s
  | _ => false

/-- The value an allowed key of a target table may hold. -/
def Target.valueOk : Target → String → Value → Bool
  | .lib, "name", v => isModuleValue v
  | .lib, "roots", .arr xs => !xs.isEmpty && xs.all isModuleValue
  | .exe, "name", .str s => isExeName s
  | .exe, "root", v => isModuleValue v
  | .exe, "supportInterpreter", v => isBool v
  | _, _, _ => false

/-- The name and the keys of a target table. -/
def named : Value → Option (String × Table)
  | .table kvs =>
    match lookup "name" kvs with
    | some (.str n) => some (n, kvs)
    | _ => none
  | _ => none

/-- The tables of one kind, each with its name, or `none` when the value is not a list of tables
that each hold a string `name`. -/
def tablesOf : Option Value → Option (List (String × Table))
  | none => some []
  | some (.arr xs) => xs.mapM named
  | some _ => none

def tableProblem (k : Target) (name : String) (kvs : Table) : Option String :=
  (kvs.findSome? fun kv =>
    if !k.keys.contains kv.1 then some (outside s!"the key {quoted kv.1} in the {k.key} {quoted name}")
    else if !k.valueOk kv.1 kv.2 then some (outside s!"{kv.1} = {kv.2.show} in the {k.key} {quoted name}")
    else none) <|>
  (if k = .exe && (lookup "root" kvs).isNone then
    some (outside s!"the lean_exe {quoted name} with no root") else none)

/-- The names of the targets of kind `k`, or the first problem with them. -/
def targets (t : Table) (k : Target) : Except String (List String) :=
  match tablesOf (lookup k.key t) with
  | none => .error s!"run/lakefile.toml has a {k.key} that is not a [[{k.key}]] table with a string name"
  | some ts =>
    match ts.findSome? fun nt => tableProblem k nt.1 nt.2 with
    | some e => .error e
    | none => .ok (ts.map (·.1))

/-- What `targets` takes: a list of tables of kind `k`, each with a string name, each key one of the
kind's keys with a value the kind allows, and a root in each `lean_exe`. -/
theorem targets_eq_ok {t : Table} {k : Target} {ns : List String} (h : targets t k = .ok ns) :
    ∃ ts, tablesOf (lookup k.key t) = some ts ∧ ns = ts.map (·.1) ∧
      ∀ nt ∈ ts, (∀ kv ∈ nt.2, kv.1 ∈ k.keys ∧ k.valueOk kv.1 kv.2 = true) ∧
        (k = .exe → (lookup "root" nt.2).isSome = true) := by
  unfold targets at h
  split at h
  · cases h
  · rename_i ts hts
    split at h
    · cases h
    · rename_i hn
      cases h
      refine ⟨ts, hts, rfl, fun nt hnt => ?_⟩
      have h1 := List.findSome?_eq_none_iff.mp hn nt hnt
      unfold tableProblem at h1
      obtain ⟨h2, h3⟩ := or_eq_none.mp h1
      refine ⟨fun kv hkv => ?_, fun hk => ?_⟩
      · have h4 := List.findSome?_eq_none_iff.mp h2 kv hkv
        split at h4
        · cases h4
        · split at h4
          · cases h4
          · rename_i ha hb
            exact ⟨by simpa using ha, by simpa using hb⟩
      · subst hk
        split at h3
        · cases h3
        · rename_i hr
          cases hs : (lookup "root" nt.2) with
          | none => simp [hs] at hr
          | some _ => rfl

def driverProblem (t : Table) (exes : List String) : Option String :=
  match lookup "testDriver" t with
  | none => none
  | some v =>
    let ok := match v with
      | .str s => exes.any fun n => s == "«" ++ n ++ "»"
      | _ => false
    if ok then none
    else some (outside s!"testDriver = {v.show}, which is not «name» of a lean_exe of run/")

def strOf : Value → Option String
  | .str s => some s
  | _ => none

/-- `defaultTargets`, when it is a list of strings that is not empty. -/
def defaultsOf : Option Value → Option (List String)
  | some (.arr xs) =>
    match xs.mapM strOf with
    | some ds@(_ :: _) => some ds
    | _ => none
  | _ => none

theorem defaultsOf_ne_nil {v : Option Value} {ds : List String} (h : defaultsOf v = some ds) :
    ds ≠ [] := by
  unfold defaultsOf at h
  split at h
  · split at h
    · cases h
      simp
    · cases h
  · cases h

def noDefaultsMsg : String :=
  "run/lakefile.toml has no defaultTargets, or an empty one, so lake --dir run build builds " ++
    "nothing; name every lean_lib and lean_exe of run/ in defaultTargets"

def leftOutMsg (missing : List String) : String :=
  s!"run/lakefile.toml leaves [{", ".intercalate (missing.map quoted)}] out of defaultTargets, so " ++
    "the build with examples/ moved aside does not reach them; name every lean_lib and lean_exe " ++
    "of run/ in defaultTargets"

/-- The names left out of `ds`, once each, in byte order. -/
def leftOut (names ds : List String) : List String :=
  ((names.filter fun n => !ds.contains n).eraseDups).mergeSort

def defaultsProblem (t : Table) (names : List String) : Option String :=
  match defaultsOf (lookup "defaultTargets" t) with
  | none => some noDefaultsMsg
  | some ds =>
    if leftOut names ds ≠ [] then some (leftOutMsg (leftOut names ds))
    else (ds.find? fun n => !names.contains n).map fun n =>
      outside s!"the defaultTargets entry {quoted n}, which names no lean_lib or lean_exe of run/"

theorem mem_leftOut {n : String} {names ds : List String} :
    n ∈ leftOut names ds ↔ n ∈ names ∧ n ∉ ds := by
  simp [leftOut, List.mem_mergeSort, List.mem_eraseDups]

/-- What `defaultsProblem` takes: `defaultTargets` is a list of strings that is not empty, and it
names exactly the targets. -/
theorem defaultsProblem_eq_none {t : Table} {names : List String}
    (h : defaultsProblem t names = none) :
    ∃ ds, defaultsOf (lookup "defaultTargets" t) = some ds ∧ ds ≠ [] ∧ (∀ n ∈ names, n ∈ ds) ∧
      ∀ d ∈ ds, d ∈ names := by
  unfold defaultsProblem at h
  split at h
  · cases h
  · rename_i ds hds
    split at h
    · cases h
    · rename_i hl
      refine ⟨ds, hds, defaultsOf_ne_nil hds, fun n hn => ?_, fun d hd => ?_⟩
      · by_cases hnd : n ∈ ds
        · exact hnd
        · exact absurd (List.ne_nil_of_mem (mem_leftOut.mpr ⟨hn, hnd⟩)) hl
      · simp only [Option.map_eq_none_iff, List.find?_eq_none] at h
        have := h d hd
        simpa using this

/-- The first problem of the lakefile, or none. -/
def schemaProblem (t : Table) : Option String :=
  (t.find? fun kv => !topKeys.contains kv.1).map (fun kv => outside s!"the key {quoted kv.1}") <|>
  fixedProblem t "name" (isStr "mitos-run") <|>
  fixedProblem t "packagesDir" (isStr "../core/.lake/packages") <|>
  fixedProblem t "require" coreRequire <|>
  moduleSystemProblem t <|> optionsProblem t <|>
  match targets t .lib with
  | .error e => some e
  | .ok libs =>
    match targets t .exe with
    | .error e => some e
    | .ok exes => driverProblem t exes <|> defaultsProblem t (libs ++ exes)

/-- What `schemaProblem` takes, the closed schema: only the allowed top-level keys; the
package `mitos-run` with `packagesDir` `../core/.lake/packages`; one requirement, `mitos-core` at
`../core`, with no other key; each `lean_lib` and `lean_exe` table holds only its kind's keys, with
values its kind allows (`targets_eq_ok`); and `defaultTargets` names every target and nothing else. -/
theorem schemaProblem_eq_none {t : Table} (h : schemaProblem t = none) :
    (∀ kv ∈ t, kv.1 ∈ topKeys) ∧
    (∃ v, lookup "name" t = some v ∧ isStr "mitos-run" v = true) ∧
    (∃ v, lookup "packagesDir" t = some v ∧ isStr "../core/.lake/packages" v = true) ∧
    (∃ kvs, lookup "require" t = some (.arr [.table kvs]) ∧ kvs.length = 2 ∧
      lookup "name" kvs = some (.str "mitos-core") ∧ lookup "path" kvs = some (.str "../core")) ∧
    ∃ libs exes, targets t .lib = .ok libs ∧ targets t .exe = .ok exes ∧
      ∃ ds, defaultsOf (lookup "defaultTargets" t) = some ds ∧ ds ≠ [] ∧
        (∀ n ∈ libs ++ exes, n ∈ ds) ∧ ∀ d ∈ ds, d ∈ libs ++ exes := by
  unfold schemaProblem at h
  simp only [or_eq_none] at h
  obtain ⟨h1, h2, h3, h4, -, -, h5⟩ := h
  refine ⟨?_, fixedProblem_eq_none.mp h2, fixedProblem_eq_none.mp h3, ?_, ?_⟩
  · intro kv hkv
    simp only [Option.map_eq_none_iff, List.find?_eq_none] at h1
    simpa using h1 kv hkv
  · obtain ⟨v, hv, hr⟩ := fixedProblem_eq_none.mp h4
    obtain ⟨kvs, rfl, hl, hn, hp⟩ := coreRequire_eq_true hr
    exact ⟨kvs, hv, hl, hn, hp⟩
  · split at h5
    · cases h5
    · rename_i libs hlibs
      split at h5
      · cases h5
      · rename_i exes hexes
        exact ⟨libs, exes, hlibs, hexes, defaultsProblem_eq_none (or_eq_none.mp h5).2⟩

/-! ## The manifests -/

/-- The entry Lake writes for `mitos-core` at `../core`, the one package of the run manifest that
is not a Git package. -/
def mitosCore : Json :=
  Json.mkObj [("type", "path"), ("scope", ""), ("name", "«mitos-core»"),
    ("manifestFile", "lake-manifest.json"), ("inherited", false), ("dir", "../core"),
    ("copy", false), ("configFile", "lakefile.toml")]

/-- The packages of a manifest, when it is an object whose `packages` is an array of objects. -/
def packagesOf (j : Json) : Option (List Json) :=
  match j.getObjVal? "packages" with
  | .ok (.arr ps) => if ps.all (· matches .obj _) then some ps.toList else none
  | _ => none

def isGit (p : Json) : Bool :=
  match p.getObjVal? "type" with
  | .ok (.str "git") => true
  | _ => false

/-- The Git packages, each without its `inherited` field. -/
def gits (ps : List Json) : List Json :=
  (ps.filter isGit).map fun
    | .obj kvs => .obj (kvs.erase "inherited")
    | p => p

/-- `a` and `b` hold the same packages, each as often, in any order. -/
def sameBag (a b : List Json) : Bool :=
  a.length == b.length && a.all fun x => a.count x == b.count x

def manifestMsg : String :=
  "run/lake-manifest.json may list only «mitos-core» at ../core, the git packages " ++
    "core/lake-manifest.json pins, and packagesDir ../core/.lake/packages, each entry field for " ++
    "field as Lake writes it"

/-- The run manifest's `packagesDir` is `../core/.lake/packages`. -/
def dirOk (run : Json) : Bool :=
  match run.getObjVal? "packagesDir" with
  | .ok (.str d) => d == "../core/.lake/packages"
  | _ => false

def manifestOk (run core : Json) : Bool :=
  match packagesOf run, packagesOf core with
  | some rs, some cs => dirOk run && rs.filter (!isGit ·) == [mitosCore] && sameBag (gits rs) (gits cs)
  | _, _ => false

def manifestProblem (run core : Json) : Option String :=
  if manifestOk run core then none else some manifestMsg

/-- What `manifestProblem` takes: both manifests list their packages as arrays of objects, the
run manifest's `packagesDir` is `../core/.lake/packages`, its one package that is not a Git package
is `mitosCore`, and its Git packages are core's, `inherited` aside, each as often. -/
theorem manifestProblem_eq_none {run core : Json} : manifestProblem run core = none ↔
    ∃ rs cs, packagesOf run = some rs ∧ packagesOf core = some cs ∧
      run.getObjVal? "packagesDir" = .ok (.str "../core/.lake/packages") ∧
      (rs.filter (!isGit ·) == [mitosCore]) = true ∧ sameBag (gits rs) (gits cs) = true := by
  have hd : dirOk run = true ↔ run.getObjVal? "packagesDir" = .ok (.str "../core/.lake/packages") := by
    unfold dirOk
    split
    · rename_i d h
      simp [h]
    · rename_i h
      simp only [Bool.false_eq_true, false_iff]
      intro h'
      exact h "../core/.lake/packages" h'
  unfold manifestProblem manifestOk
  split
  · rename_i rs cs hr hc
    simp only [hr, hc, Option.some.injEq, exists_and_left, exists_eq_left', ← hd]
    split <;> simp_all
  · rename_i hn
    simp only [Bool.false_eq_true, ite_false, reduceCtorEq, false_iff, not_exists, not_and]
    intro rs cs hr hc
    exact absurd hc (hn rs cs hr)

/-! ## After the build -/

/-- The root of each `lean_exe`, or `none` when one has no string root. -/
def exeRoots (t : Table) : Option (List String) :=
  match lookup "lean_exe" t with
  | none => some []
  | some (.arr xs) => xs.mapM fun
    | .table kvs =>
      match lookup "root" kvs with
      | some (.str r) => some r
      | _ => none
    | _ => none
  | some _ => none

/-- Where Lake writes the C code of module `root`: `run/.lake/build/ir/${r//.//}.c`. -/
def irPath (root : String) : String :=
  "run/.lake/build/ir/" ++ String.ofList (root.toList.map fun c => if c == '.' then '/' else c) ++
    ".c"

example : irPath "Main" = "run/.lake/build/ir/Main.c" := by decide +kernel
example : irPath "Run.Test.A" = "run/.lake/build/ir/Run/Test/A.c" := by decide +kernel

/-- The bytes of `LEAN_EXPORT lean_object* _lean_main(`. -/
def mainPrefix : List UInt8 := "LEAN_EXPORT lean_object* _lean_main(".toUTF8.toList

/-- Some line starts with `p`, as `grep -Eq '^<p>'` finds it. -/
def lineStarts (p : List UInt8) (bs : List UInt8) : Bool :=
  p.isPrefixOf bs || go bs
where
  go : List UInt8 → Bool
    | [] => false
    | b :: rest => (b == 10 && p.isPrefixOf rest) || go rest

example : lineStarts [1, 2] [0, 10, 1, 2, 3] = true := by decide
example : lineStarts [1, 2] [1, 2] = true := by decide
example : lineStarts [1, 2] [0, 1, 2] = false := by decide
example : lineStarts [1, 2] [0, 10, 1, 10, 2] = false := by decide

def noMainMsg (ir root : String) : String :=
  s!"{ir} defines no _lean_main: the root {root} of a lean_exe of run/ has no public main, because " ++
    "in a module a main without public is private, and the linker then takes another main from " ++
    "the toolchain's libraries, one that behaves as lean4export and exits 0"

/-! ## From Lake's table to the checks

The checks above read `tableOf t`, where `t` is the table Lake's reader gives. These theorems
connect the two for every `t`. Each value keeps its kind; strings, integers and booleans keep their
value, and arrays and tables keep every entry in order (`ofToml_eq_str` to `ofToml_eq_table`).
`lookup` reads the entry Lake reads (`lookup_tableOf`) for each key the checks name
(`checkedKeys_component`), when Lake's index of the table is right (`Indexed`), and the operations
Lake builds a table with keep it right. Floats, dates and times are kept only as Lake prints them.
-/

/-- The key `Lake.Toml` gives one name component. -/
def keyOf : Lean.Name → String
  | .str .anonymous s => s
  | k => k.toString

def ofToml : Lake.Toml.Value → Value
  | .string _ s => .str s
  | .integer _ n => .int n
  | .float _ n => .float (toString n)
  | .boolean _ b => .bool b
  | .dateTime _ dt => .time (toString dt)
  | .array _ xs => .arr (xs.toList.map ofToml)
  | .table' _ t => .table (t.items.toList.map fun kv => (keyOf kv.1, ofToml kv.2))
termination_by v => v
decreasing_by
  · rename_i h
    have := List.sizeOf_lt_of_mem h
    cases xs
    simp_all
    omega
  · rename_i h
    have := List.sizeOf_lt_of_mem h
    obtain ⟨⟨items⟩, indices⟩ := t
    obtain ⟨k, v⟩ := kv
    simp_all
    omega

/-- The entries of a table, in Lake's order. -/
def tableOf (t : Lake.Toml.Table) : Table := t.items.toList.map fun kv => (keyOf kv.1, ofToml kv.2)

theorem ofToml_eq_str {v : Lake.Toml.Value} {s : String} :
    ofToml v = .str s ↔ ∃ r, v = .string r s := by
  cases v <;> simp [ofToml]

theorem ofToml_eq_int {v : Lake.Toml.Value} {n : Int} :
    ofToml v = .int n ↔ ∃ r, v = .integer r n := by
  cases v <;> simp [ofToml]

theorem ofToml_eq_bool {v : Lake.Toml.Value} {b : Bool} :
    ofToml v = .bool b ↔ ∃ r, v = .boolean r b := by
  cases v <;> simp [ofToml]

theorem ofToml_eq_arr {v : Lake.Toml.Value} {ys : List Value} :
    ofToml v = .arr ys ↔ ∃ r xs, v = .array r xs ∧ xs.toList.map ofToml = ys := by
  cases v <;> simp [ofToml, and_assoc]

theorem ofToml_eq_table {v : Lake.Toml.Value} {kvs : Table} :
    ofToml v = .table kvs ↔ ∃ r t, v = .table' r t ∧ tableOf t = kvs := by
  cases v <;> simp [ofToml, tableOf, and_assoc]

/-- The keys the checks look up or allow. -/
def checkedKeys : List String :=
  topKeys ++ optionKeys ++ Target.lib.keys ++ Target.exe.keys ++ ["name", "path"]

theorem checkedKeys_component : ∀ s ∈ checkedKeys, isComponent s.toList = true := by
  decide +kernel

/-- `toString` gives any other name a dot, brackets or only digits, so no two names share a key
that the checks name. -/
theorem keyOf_eq {k : Lean.Name} {s : String} (hs : isComponent s.toList = true) :
    keyOf k = s ↔ k = .str .anonymous s := by
  have hdot : '.' ∉ s.toList := by
    intro h
    cases hl : s.toList with
    | nil => simp [hl] at h
    | cons c cs =>
      simp only [hl, isComponent, Bool.and_eq_true, List.all_eq_true] at hs h
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd hs.1 (by decide)
      · exact absurd (hs.2 _ h) (by decide)
  constructor
  · rintro rfl
    match k with
    | .str .anonymous s => rfl
    | .anonymous => exact absurd hs (by decide +kernel)
    | .num .anonymous n =>
      have hd : ∀ c ∈ (Nat.repr n).toList, c.isDigit = true := by
        intro c hc
        exact Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide)
          (by simpa using hc)
      have he : keyOf (.num .anonymous n) = Nat.repr n := by
        simp [keyOf, Lean.Name.toString, Lean.Name.toStringWithToken, Lean.Name.toStringWithSep]
      rw [he] at hs
      cases hl : (Nat.repr n).toList with
      | nil => simp [hl, isComponent] at hs
      | cons c cs =>
        have h1 := hd c (by simp [hl])
        simp only [hl, isComponent, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs
        rcases hs.1 with h2 | rfl
        · simp [Char.isDigit, Char.isAlpha, Char.isUpper, Char.isLower, UInt32.le_iff_toNat_le]
            at h1 h2
          omega
        · exact absurd h1 (by decide)
    | .str (.str ..) _ | .str (.num ..) _ | .num (.str ..) _ | .num (.num ..) _ =>
      exact absurd (by simp [keyOf, Lean.Name.toString, Lean.Name.toStringWithToken,
        Lean.Name.toStringWithSep]) hdot
  · rintro rfl
    rfl

/-! Lake orders its index by `Name.quickCmp`: a lawful order, the order of the hashes and then of the
parts, last part first. -/

/-- The parts of a name, last first, a number before a string. -/
def parts : Lean.Name → List (Option String × Nat)
  | .anonymous => []
  | .num p n => (none, n) :: parts p
  | .str p s => (some s, 0) :: parts p

theorem parts_inj : ∀ {a b : Lean.Name}, parts a = parts b → a = b := by
  intro a b h
  induction a generalizing b <;> cases b <;> simp_all [parts] <;> grind

section
attribute [local instance] lexOrd

theorem quickCmp_eq : Lean.Name.quickCmp = compareLex (compareOn (·.hash)) (compareOn parts) := by
  have hp (x y : Option String × Nat) :
      compare x y = (compare x.1 y.1).then (compare x.2 y.2) := rfl
  have h (a b : Lean.Name) : a.quickCmpAux b = compare (parts a) (parts b) := by
    have hs (x y : String) : compare (some x) (some y) = compare x y := rfl
    have hl (x : String) : compare none (some x) = .lt := rfl
    have hg (x : String) : compare (some x) none = .gt := rfl
    fun_induction Lean.Name.quickCmpAux a b
    case case2 b hb => cases b <;> simp_all [parts]
    case case3 a ha => cases a <;> simp_all [parts]
    case case5 i _ j hij => cases hc : compare i j <;> simp_all [parts, List.compare_eq_compareLex]
    case case9 i _ j hij => cases hc : compare i j <;> simp_all [parts, List.compare_eq_compareLex]
    all_goals simp_all [parts, List.compare_eq_compareLex]
  funext a b
  simp only [Lean.Name.quickCmp, compareLex, compareOn, h]
  cases compare a.hash b.hash <;> rfl

instance : Std.TransCmp Lean.Name.quickCmp := quickCmp_eq ▸ inferInstance

instance : Std.LawfulEqCmp Lean.Name.quickCmp where
  eq_of_compare {a b} h := by
    simp only [quickCmp_eq, compareLex, compareOn, Ordering.then_eq_eq] at h
    exact parts_inj (Std.LawfulEqOrd.eq_of_compare h.2)
end

/-- Lake's index of `t` finds each entry under its key, and nothing else. So `t` holds no key
twice. -/
def Indexed (t : RBDict α β cmp) : Prop :=
  ∀ (k : α) (i : Nat), t.indices[k]? = some i ↔ ∃ h : i < t.items.size, t.items[i].1 = k

section
variable {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] {t : RBDict α β cmp}

omit [Std.LawfulEqCmp cmp] in
theorem Indexed.empty : Indexed (RBDict.empty : RBDict α β cmp) := by
  simp [Indexed, RBDict.empty]

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem Indexed.findIdx? (h : Indexed t) {k : α} {j : Fin t.size} :
    t.findIdx? k = some j ↔ t.items[j].1 = k := by
  have := h k j
  simp only [RBDict.findIdx?, Std.TreeMap.get?_eq_getElem?, Option.bind_eq_bind,
    Option.bind_eq_some_iff]
  grind

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
/-- Lake's `find?` gives exactly the entries of the table. -/
theorem Indexed.find? (h : Indexed t) {k : α} {v : β} : t.find? k = some v ↔ (k, v) ∈ t.items := by
  simp only [RBDict.find?, RBDict.findEntry?, Option.bind_eq_bind, Option.bind_eq_some_iff,
    h.findIdx?, Array.mem_iff_getElem]
  constructor
  · rintro ⟨_, ⟨j, hj, h1⟩, h2⟩
    cases h1
    cases h2
    exact ⟨j, j.2, by rw [← hj]; rfl⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨(k, v), ⟨⟨i, hi⟩, by simp [he], by simp [he]⟩, rfl⟩

theorem Indexed.push (h : Indexed t) {k : α} (hk : t.findIdx? k = none) (v : β) :
    Indexed (t.push k v) := by
  have hn (i : Nat) (hi : i < t.items.size) : t.items[i].1 ≠ k := fun he => by
    simp [(h.findIdx? (j := ⟨i, hi⟩)).mpr he] at hk
  intro k' i
  have h1 := h k' i
  simp only [RBDict.push, Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq,
    Array.size_push, Array.getElem_push]
  grind

theorem Indexed.alter (h : Indexed t) (k : α) (f : Option β → β) : Indexed (t.alter k f) := by
  unfold RBDict.alter
  split
  · intro k' i
    simp only [h k' i, Array.size_modify, Array.getElem_modify]
    grind
  · rename_i hk
    exact h.push (Option.eq_none_iff_forall_ne_some.mpr hk) _

theorem Indexed.insert (h : Indexed t) (k : α) (v : β) : Indexed (t.insert k v) := by
  unfold RBDict.insert
  split
  · rename_i j hj
    have := h.findIdx?.mp hj
    intro k' i
    simp only [j.2, dite_true, h k' i, Array.size_set, Array.getElem_set]
    grind
  · rename_i hk
    exact h.push (Option.eq_none_iff_forall_ne_some.mpr hk) _

theorem Indexed.append (h : Indexed t) (u : RBDict α β cmp) : Indexed (t ++ u) := by
  change Indexed (u.items.foldl _ _)
  rw [← Array.foldl_toList]
  generalize u.items.toList = l
  induction l generalizing t with
  | nil => exact h
  | cons kv l ih => exact ih (h.insert kv.1 kv.2)
end

/-- The checks read, under each key they name, the entry Lake reads. -/
theorem lookup_tableOf {t : Lake.Toml.Table} (h : Indexed t) {s : String}
    (hs : isComponent s.toList = true) :
    lookup s (tableOf t) = (t.find? (.str .anonymous s)).map ofToml := by
  simp only [lookup, tableOf, List.find?_map, Option.map_map]
  cases hf : t.items.toList.find? ((fun kv => kv.1 == s) ∘ fun kv => (keyOf kv.1, ofToml kv.2)) with
  | some kv =>
    have hk := (keyOf_eq hs).mp (by simpa using List.find?_some hf)
    have hm : (Lean.Name.str .anonymous s, kv.2) ∈ t.items := by
      simpa [← hk] using List.mem_of_find?_eq_some hf
    simp [h.find?.mpr hm]
  | none =>
    cases hv : t.find? (.str .anonymous s) with
    | none => rfl
    | some v =>
      have := List.find?_eq_none.mp hf _ (Array.mem_toList_iff.mpr (h.find?.mp hv))
      simp [keyOf] at this

/-- What a lakefile with no schema problem holds where Lake reads it: only allowed top-level keys,
the shared `packagesDir`, and the one requirement. -/
theorem schemaProblem_tableOf {t : Lake.Toml.Table} (h : Indexed t)
    (hp : schemaProblem (tableOf t) = none) :
    (∀ kv ∈ t.items, ∃ s ∈ topKeys, kv.1 = .str .anonymous s) ∧
    (∃ r, t.find? `packagesDir = some (.string r "../core/.lake/packages")) ∧
    ∃ r r' u, t.find? `require = some (.array r #[.table' r' u]) ∧ u.items.size = 2 ∧
      (Indexed u → (∃ q, u.find? `name = some (.string q "mitos-core")) ∧
        ∃ q, u.find? `path = some (.string q "../core")) := by
  have str {t : Lake.Toml.Table} (h : Indexed t) {k v : String} (hk : isComponent k.toList = true)
      (hl : lookup k (tableOf t) = some (.str v)) :
      ∃ r, t.find? (.str .anonymous k) = some (.string r v) := by
    rw [lookup_tableOf h hk, Option.map_eq_some_iff] at hl
    obtain ⟨w, hw, he⟩ := hl
    obtain ⟨r, rfl⟩ := ofToml_eq_str.mp he
    exact ⟨r, hw⟩
  obtain ⟨hkeys, -, ⟨d, hd, hds⟩, ⟨kvs, hr, hlen, hn, hpath⟩, -⟩ := schemaProblem_eq_none hp
  refine ⟨fun kv hkv => ?_, ?_, ?_⟩
  · have hm := hkeys _ (List.mem_map_of_mem (Array.mem_toList_iff.mpr hkv))
    exact ⟨_, hm, (keyOf_eq (checkedKeys_component _ (by simp [checkedKeys, hm]))).mp rfl⟩
  · cases d <;> simp [isStr] at hds
    subst hds
    exact str h (by decide +kernel) hd
  · rw [lookup_tableOf h (by decide +kernel), Option.map_eq_some_iff] at hr
    obtain ⟨w, hw, he⟩ := hr
    obtain ⟨r, xs, rfl, hxs⟩ := ofToml_eq_arr.mp he
    obtain ⟨x, hx, hx'⟩ := List.map_eq_singleton_iff.mp hxs
    obtain ⟨r', u, rfl, rfl⟩ := ofToml_eq_table.mp hx'
    obtain rfl : xs = #[.table' r' u] := by simpa using congrArg List.toArray hx
    exact ⟨r, r', u, hw, by simpa [tableOf] using hlen, fun hu =>
      ⟨str hu (by decide +kernel) hn, str hu (by decide +kernel) hpath⟩⟩

/-! ## The command -/

def kindOf (p : FilePath) : IO Kind := do
  try
    return match (← p.symlinkMetadata).type with
      | .file => .file
      | .dir => .dir
      | .symlink => .link
      | .other => .other
  catch _ => return .none

/-- A regular file, through a link: `[ -f <p> ]`. -/
def isFile (p : FilePath) : IO Bool := do
  try return (← p.metadata).type == .file
  catch _ => return false

/-- Every entry under `dir`, which `find` prints as `shown`: each directory, not followed through a
link, before what it holds, the entries of one directory by name. `run/.lake` and what it holds are
left out, as `-path run/.lake -prune` leaves them out. -/
partial def walk (dir : FilePath) (shown : String) : IO (List Entry) := do
  let mut out : Array Entry := #[]
  for e in (← dir.readDir).qsort (·.fileName < ·.fileName) do
    let path := shown ++ "/" ++ e.fileName
    if path == "run/.lake" then continue
    let kind ← kindOf e.path
    out := out.push { path, kind }
    if kind == .dir then
      out := out ++ (← walk e.path path).toArray
  return out.toList

def gitView : IO GitView := do
  flushParentStdoutBeforeChild
  let inside ← try
      pure ((← IO.Process.output { cmd := "git", args := #["rev-parse", "--is-inside-work-tree"] }).exitCode == 0)
    catch _ => pure false
  if !inside then return .outside
  try
    let out ← IO.Process.output { cmd := "git", args := #["ls-files", "--", "run/.lake"] }
    return if out.exitCode == 0 then .listed out.stdout else .failed
  catch _ => return .failed

/-- `cmp -s run/lean-toolchain lean-toolchain`. The root file must be a regular file, so a named
pipe there is refused, not read, where `cmp` waited for a writer. The walk has already refused
anything under `run/` but regular files and directories, and a directory fails the read. -/
def sameToolchain : IO Bool := do
  if !(← isFile "lean-toolchain") then return false
  try return (← IO.FS.readBinFile "run/lean-toolchain").data == (← IO.FS.readBinFile "lean-toolchain").data
  catch _ => return false

/-- The file as Lake's `loadTomlConfig` reads it: `IO.FS.readFile`, then `Lake.Toml.loadToml`. -/
def loadTable (path : String) : ExceptT String IO Table := do
  let input ← match ← (IO.FS.readFile path).toBaseIO with
    | .error e => throw (toString e)
    | .ok input => pure input
  match ← (Lake.Toml.loadToml (Lean.Parser.mkInputContext input path)).toBaseIO with
  | .ok t => return tableOf t
  | .error log => throw ("; ".intercalate (← log.toList.mapM fun m => return trim (← m.toString)))

/-- The file as Lake's manifest reader reads it: `IO.FS.readFile`, then `Json.parse`. -/
def loadJson (path : String) : IO (Option Json) := do
  match ← (IO.FS.readFile path).toBaseIO with
  | .error _ => return none
  | .ok text => return (Json.parse text).toOption

def need (p : Option String) : ExceptT String IO Unit :=
  match p with
  | some e => throw e
  | none => pure ()

/-- The checks of steps 1 to 6, from the root of the tree. -/
def static : ExceptT String IO Unit := do
  need <| layoutProblem {
    examples := ← kindOf "examples", run := ← kindOf "run",
    lakefileLean := ← kindOf "run/lakefile.lean", lakefileToml := ← kindOf "run/lakefile.toml",
    manifest := ← kindOf "run/lake-manifest.json", coreManifest := ← kindOf "core/lake-manifest.json" }
  match ← (walk "run" "run").toBaseIO with
  | .error e => throw s!"could not read all of run/ ({e})"
  | .ok es => need (strayProblem es)
  need (trackedProblem (← gitView))
  unless ← sameToolchain do throw "run/lean-toolchain differs from the root lean-toolchain"
  let t ← (loadTable "run/lakefile.toml").adapt fun e =>
    s!"run/lakefile.toml is not TOML that Lake reads ({e})"
  need (schemaProblem t)
  let some run ← loadJson "run/lake-manifest.json" | throw "run/lake-manifest.json is not one JSON document"
  let some core ← loadJson "core/lake-manifest.json" | throw "core/lake-manifest.json is not one JSON document"
  need (manifestProblem run core)

/-- The check of `--built`, after `lake --dir run build`. -/
def built : ExceptT String IO Unit := do
  let rootsMsg := "could not read the executable roots of run/lakefile.toml"
  let t ← (loadTable "run/lakefile.toml").adapt fun _ => rootsMsg
  let some roots := exeRoots t | throw rootsMsg
  for r in roots do
    let ir := irPath r
    unless ← isFile ir do throw s!"the build left no {ir} for the root {r} of a lean_exe of run/"
    unless lineStarts mainPrefix (← IO.FS.readBinFile ir).toList do throw (noMainMsg ir r)

def okStatic : String :=
  "ok   run/ holds no link and no lakefile.lean, keeps the root toolchain, fits the lakefile " ++
    "schema, and its manifest lists only core"

def okBuilt : String := "ok   each executable root of run/ has a public main"

/-- Print `msg` as one `::error::` workflow command and give exit code 1. -/
def fail (msg : String) : IO UInt32 := do
  IO.eprintln s!"::error::{escapeData (oneLine s!"run-boundary: {msg}")}"
  return 1

def cli (args : List String) (usage : String) : IO UInt32 := do
  let (act, ok) ← match args with
    | [] => pure (static, okStatic)
    | ["--built"] => pure (built, okBuilt)
    | _ =>
      IO.eprintln usage
      return 2
  try
    match ← act.run with
    | .ok () =>
      IO.println ok
      return 0
    | .error e => fail e
  catch e => fail s!"stopped on an I/O error: {e}"

end MitosGate.RunBoundary
