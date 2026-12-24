module

public import MitosProtocol.Identifier
public import Lean.Data.Json
public import MitosGate.Base.Text
public import MitosGate.UnitView
public import MitosGate.Util

@[expose] public section

/-!
`mitos-gate accept --all <mode> [<plugin>]`, run from the repository root: which plugins of
`examples/acme` the gate judges, and the loop that judges them. A scan finds its plugins with the
same `discover` (`MitosGate.Worker`).

1. `discover`: `examples/acme/Plugins/` is a directory, not a link, that holds only plugins, regular
   files `<P>.lean` directly in it with `P` an identifier (`isIdent`), and at least one. The names
   come in byte order (`discover_eq_ok`, `names_sorted`).
2. `select`: the plugin named on the command line, or all, each with its model `Models.<P>.model`,
   the naming rule (`select_eq_ok`, `select_model`).
3. `run`: for each picked plugin in order, `lake exe mitos-gate accept --workspace examples/acme
   --plugin <P> --model Models.<P>.model --paranoid`, with `--lint-only` by the mode (`childArgs`),
   under `LC_ALL=C`; the first exit code that is not 0 is the result. After `mitos-gate units plan`,
   this binary judges in the plugin's view instead (`judgeChild`).

`--list` prints the picked plugins as one JSON array and runs nothing.
-/

namespace MitosGate.AcceptAll

open Lean (Json)

/-! ## The naming rule -/

/-- The same name check for plugin files as for command-line arguments. -/
abbrev isIdent := MitosProtocol.validIdent

/-- The `P` of a file named `<P><ext>`, when `P` is an identifier. -/
def stem (ext name : String) : Option String :=
  if ext.toList.isSuffixOf name.toList then
    let p := String.ofList (name.toList.take (name.toList.length - ext.toList.length))
    if isIdent p then some p else none
  else none

theorem stem_eq_some {ext name p : String} :
    stem ext name = some p ↔ name = p ++ ext ∧ isIdent p = true := by
  unfold stem
  constructor
  · intro h
    split at h
    · rename_i hs
      obtain ⟨t, ht⟩ := List.isSuffixOf_iff_suffix.mp hs
      simp only [← ht, List.length_append, Nat.add_sub_cancel, List.take_left'] at h
      split at h
      · rename_i hi
        cases h
        refine ⟨String.toList_injective ?_, hi⟩
        simp [← ht]
      · cases h
    · cases h
  · rintro ⟨rfl, hi⟩
    simp [hi]

/-- The model that plugin `p` is judged against, and that its scans read. -/
def modelOf (p : String) : String := "Models." ++ p ++ ".model"

example : stem ".lean" "Docs.lean" = some "Docs" := by decide +kernel
example : stem ".lean" "Docs_2.lean" = some "Docs_2" := by decide +kernel
example : stem ".lean" "2Docs.lean" = none := by decide +kernel
example : stem ".lean" "_Docs.lean" = none := by decide +kernel
example : stem ".lean" "Docs-2.lean" = none := by decide +kernel
example : stem ".lean" ".Docs.lean.swp" = none := by decide +kernel
example : stem ".lean" ".lean" = none := by decide +kernel
example : stem ".lean" "README" = none := by decide +kernel
example : stem ".lean" "Évil.lean" = none := by decide +kernel
example : stem ".lean" "x.json" = none := by decide +kernel
example : modelOf "Docs" = "Models.Docs.model" := by decide +kernel

/-! ## Which plugins -/

/-- One entry that `find <folder> -mindepth 1` lists, at any depth. -/
structure Entry where
  /-- What `find` prints: the folder's path as given, then the names below it, joined by `/`. -/
  path : String
  /-- The last name of `path`. -/
  name : String
  /-- 1 for an entry directly in the folder. -/
  depth : Nat
  /-- A regular file: `-type f`, which does not follow a link. -/
  regular : Bool
  deriving Repr, DecidableEq

/-- What is at a folder's path. -/
inductive Folder where
  /-- No directory there, also through a link: `[ -d <path> ]` fails. -/
  | none
  /-- A symbolic link to a directory. -/
  | link
  /-- A directory, and each entry under it, a directory before what it holds. -/
  | dir (entries : List Entry)
  deriving Repr, DecidableEq

/-- An entry of `Plugins/` that is a plugin: a regular file `<P>.lean` directly in it. -/
def pluginFile (e : Entry) : Bool := e.regular && e.depth == 1 && (stem ".lean" e.name).isSome

/-- The paths of the entries that are not plugins, in walk order. -/
def strays (es : List Entry) : String :=
  ", ".intercalate ((es.filter fun e => !pluginFile e).map (·.path))

/-- The `P` of each entry `<P>.lean` directly in the folder, in byte order, as `sort` orders them
under `LC_ALL=C`. -/
def names (es : List Entry) : List String :=
  (es.filterMap fun e => if e.depth == 1 then stem ".lean" e.name else none).mergeSort

/-- The plugins that `Plugins/` holds, in byte order, or why there are none. -/
def discover (plugins : Folder) : Except String (List String) :=
  match plugins with
  | .none => .error "Plugins/ holds no plugin to judge"
  | .link => .error "Plugins/ must be a directory in the workspace, not a symbolic link"
  | .dir es =>
    if ¬∀ e ∈ es, pluginFile e then
      .error s!"Plugins/ holds a nonregular Lean entry, subdirectory or invalid plugin name: {strays es}"
    else if names es = [] then .error "Plugins/ holds no plugin to judge"
    else .ok (names es)

theorem mem_names {q : String} {es : List Entry} :
    q ∈ names es ↔ ∃ e ∈ es, e.depth = 1 ∧ e.name = q ++ ".lean" ∧ isIdent q = true := by
  simp only [names, List.mem_mergeSort, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    split at h
    · rename_i hd
      exact ⟨e, he, by simpa using hd, stem_eq_some.mp h⟩
    · cases h
  · rintro ⟨e, he, hd, hn⟩
    exact ⟨e, he, by simp [hd, stem_eq_some.mpr hn]⟩

/-- `names` lists the plugins in byte order, whatever order the walk gave. -/
theorem names_sorted (es : List Entry) : (names es).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : String => decide (a ≤ b))
    (fun _ _ _ hab hbc => decide_eq_true (Std.le_trans (of_decide_eq_true hab)
      (of_decide_eq_true hbc)))
    (fun a b => by
      cases (Std.le_total : a ≤ b ∨ b ≤ a) with
      | inl h => simp [h]
      | inr h => simp [h])
    (es.filterMap fun e => if e.depth == 1 then stem ".lean" e.name else none)
  simpa [names] using h

/-- What `discover` accepts: a directory in which each entry is a plugin, at least one, and the
result is exactly their names, in byte order. -/
theorem discover_eq_ok {plugins : Folder} {ps : List String} :
    discover plugins = .ok ps ↔ ∃ es, plugins = .dir es ∧ (∀ e ∈ es, pluginFile e = true) ∧
      ps = names es ∧ ps ≠ [] := by
  cases plugins with
  | none => simp [discover]
  | link => simp [discover]
  | dir es =>
    simp only [discover, Folder.dir.injEq, exists_eq_left']
    by_cases h1 : ∀ e ∈ es, pluginFile e = true
    · rw [ite_eq_right (not_not_intro h1)]
      by_cases h2 : names es = []
      · simp only [h2, ite_true, reduceCtorEq, false_iff]
        rintro ⟨-, rfl, h⟩
        exact h rfl
      · simp only [h2, ite_false, Except.ok.injEq]
        exact ⟨fun h => ⟨h1, h.symm, h ▸ h2⟩, fun h => h.2.1.symm⟩
    · simp [h1]

/-- The plugin `only` names, or all of `found`, each with its model. -/
def select (found : List String) (only : Option String) : Except String (List (String × String)) :=
  match only with
  | none => .ok (found.map fun p => (p, modelOf p))
  | some p => if p ∈ found then .ok [(p, modelOf p)] else .error s!"there is no plugin {p}"

/-- What `select` picks: every plugin found, or the one named, which was found. -/
theorem select_eq_ok {found : List String} {only : Option String} {plan : List (String × String)} :
    select found only = .ok plan ↔
      (only = none ∧ plan = found.map fun p => (p, modelOf p)) ∨
        ∃ p ∈ found, only = some p ∧ plan = [(p, modelOf p)] := by
  cases only with
  | none => simp [select, eq_comm]
  | some p =>
    simp only [select, reduceCtorEq, false_and, Option.some.injEq, false_or]
    split
    · rename_i h
      simp only [Except.ok.injEq]
      exact ⟨fun e => ⟨p, h, rfl, e.symm⟩, fun ⟨_, _, hq, e⟩ => by subst hq; exact e.symm⟩
    · rename_i h
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_, hq, rfl, -⟩
      exact h hq

/-- The naming rule over a whole plan: each plugin is judged against `Models.<P>.model`. -/
theorem select_model {found : List String} {only : Option String} {plan : List (String × String)}
    (h : select found only = .ok plan) : ∀ x ∈ plan, x.1 ∈ found ∧ x.2 = modelOf x.1 := by
  rcases select_eq_ok.mp h with ⟨-, rfl⟩ | ⟨p, hp, -, rfl⟩
  · simp
  · simpa using hp

/-! ## The command -/

inductive Mode where
  /-- Print the plugins and judge none. -/
  | list
  /-- Gates 0 and 1 only (`accept --lint-only`). -/
  | lintOnly
  /-- Every gate. -/
  | judge
  deriving DecidableEq, Repr

structure Args where
  mode : Mode
  /-- The one plugin to judge, or all. -/
  only : Option String := none
  deriving DecidableEq, Repr

/-- `--list` and `--lint-only` alone, `--judge` with at most one plugin name, which is not empty. -/
def parseArgs : List String → Option Args
  | ["--list"] => some { mode := .list }
  | ["--lint-only"] => some { mode := .lintOnly }
  | ["--judge"] => some { mode := .judge }
  | ["--judge", p] => if p = "" then none else some { mode := .judge, only := some p }
  | _ => none

example : parseArgs ["--judge", "Docs"] = some { mode := .judge, only := some "Docs" } := by
  decide +kernel
example : parseArgs ["--judge"] = some { mode := .judge } := by decide +kernel
example : parseArgs ["--lint-only"] = some { mode := .lintOnly } := by decide +kernel
example : parseArgs ["--list"] = some { mode := .list } := by decide +kernel
example : parseArgs ["--judge", ""] = none := by decide +kernel
example : parseArgs ["--list", "Docs"] = none := by decide +kernel
example : parseArgs ["--lint-only", "Docs"] = none := by decide +kernel
example : parseArgs ["--judge", "Docs", "Notes"] = none := by decide +kernel
example : parseArgs ["--record"] = none := by decide +kernel
example : parseArgs ["--bogus"] = none := by decide +kernel
example : parseArgs [] = none := by decide +kernel

/-- The workspace whose plugins `accept --all` judges, from the repository root. -/
def workspace : String := "examples/acme"

/-- The arguments of Lake for judging plugin `p` against model `m`. -/
def childArgs (mode : Mode) (p m : String) : List String :=
  ["exe", "mitos-gate", "accept", "--workspace", workspace, "--plugin", p, "--model", m,
    "--paranoid"] ++
  match mode with
  | .lintOnly => ["--lint-only"]
  | .list | .judge => []

example : childArgs .judge "P" "Models.P.model" = ["exe", "mitos-gate", "accept", "--workspace",
    "examples/acme", "--plugin", "P", "--model", "Models.P.model", "--paranoid"] := by
  decide +kernel
example : childArgs .lintOnly "P" "M" = ["exe", "mitos-gate", "accept", "--workspace",
    "examples/acme", "--plugin", "P", "--model", "M", "--paranoid", "--lint-only"] := by
  decide +kernel
/-- Every entry under `dir`, which `find` prints as `shown`: each directory, not followed through a
link, before what it holds, and the entries of one directory by name. -/
partial def walk (dir : System.FilePath) (shown : String) (depth : Nat) : IO (List Entry) := do
  let mut out : Array Entry := #[]
  for e in (← dir.readDir).qsort (·.fileName < ·.fileName) do
    let path := shown ++ "/" ++ e.fileName
    let kind := (← e.path.symlinkMetadata).type
    out := out.push { path, name := e.fileName, depth, regular := kind == .file }
    if kind == .dir then
      out := out ++ (← walk e.path path (depth + 1)).toArray
  return out.toList

def folder (path : String) : IO Folder := do
  let p : System.FilePath := path
  if !(← p.isDir) then return .none
  if (← p.symlinkMetadata).type == .symlink then return .link
  return .dir (← walk p path 1)

/-- Print `msg` as one `::error::` workflow command and give exit code 1. -/
def fail (msg : String) : IO UInt32 := do
  IO.eprintln s!"::error::{escapeData (oneLine s!"accept --all: {msg}")}"
  return 1

/-- Run `cmd` with the script's `LC_ALL=C`, its output on this process's, and give its exit code. -/
def runChild (cmd : String) (args : List String) : IO UInt32 := do
  flushParentStdoutBeforeChild
  (← IO.getStderr).flush
  let child ← IO.Process.spawn { cmd, args := args.toArray, env := #[("LC_ALL", some "C")] }
  child.wait

/-- Judge the plugin `p`. After `mitos-gate units plan` this binary does it, with only the files that the
plugin declares, since Lake could not check the binary against the gate's sources there. -/
def judgeChild (p m : String) : IO UInt32 := do
  let args := childArgs .judge p m
  UnitView.withinIfEnabled "." s!"{workspace}/Plugins/{p}.lean" fun _ view => do
    if view.isEmpty then return ← runChild "lake" args
    let words := view ++ #[(← IO.appPath).toString] ++ args.drop 2
    runChild words[0]! (words.toList.drop 1)

def run (a : Args) : IO UInt32 := do
  match discover (← folder s!"{workspace}/Plugins") with
  | .error e => fail e
  | .ok found =>
    match select found a.only with
    | .error e => fail e
    | .ok plan =>
      if a.mode = .list then
        IO.println (Json.arr (plan.map fun x => Json.str x.1).toArray).compress
        return 0
      for (p, m) in plan do
        let code ← if a.mode = .judge then judgeChild p m else runChild "lake" (childArgs a.mode p m)
        if code ≠ 0 then return code
      return 0

def cli (args : List String) (usage : String) : IO UInt32 := do
  match parseArgs args with
  | none =>
    IO.eprintln usage
    return 2
  | some a =>
    try run a
    catch e => fail s!"stopped on an I/O error: {e}"

end MitosGate.AcceptAll
