module

public import Mathlib.Logic.Relation
public import MitosGate.CodeAudit
public import MitosGate.Lint
public import MitosGate.Surface
meta import MitosGate.Lint
meta import MitosGate.Surface

@[expose] public section

/-!
Which files the gate judges as one plugin: `Plugins/<P>.lean` and every module that it reaches in
`Plugins/<P>/` and `Plugins/Shared/` (`Imports.pluginRoots`).

`closureOf` follows the imports with the search that the audits of compiled code share.
`mem_closureOf` says that it returns the reached files and no others. `judged_of_allowed` says that an
import which gate 1 allows in a judged file is a library, core or model module, or one of the judged
files. So no module that a plugin loads from `Plugins/` stays out of the lint, the built check or the
inputs digest.
-/

namespace MitosGate.PluginModules

open Lean (Name)

/-- Files of `Plugins/` by their paths in the workspace, each with the modules that it imports. -/
abbrev Files := List (String × Array Name)

/-- Where a file of a plugin is: the workspace that holds its `Plugins/`, and its path from there. -/
structure Place where
  workspace : String
  rel : String
  deriving BEq, Repr

/-- Each way to read `path` as a file of a plugin, one for each folder `Plugins` in it, the innermost
first. A plugin may have a folder `Plugins` too, so the caller picks the one in a workspace. -/
def places (path : String) : List Place :=
  let parts := path.splitOn "/"
  (List.range (parts.length - 1)).reverse.filterMap fun i =>
    if parts[i]? == some "Plugins" then
      some { workspace := "/".intercalate (parts.take i), rel := "/".intercalate (parts.drop i) }
    else none

/-- The plugin that the file `rel` belongs to, by the name of its file or folder in `Plugins/`. -/
def Place.plugin (p : Place) : String :=
  match p.rel.splitOn "/" with
  | [_, file] => (file.dropSuffix ".lean").toString
  | _ :: folder :: _ => folder
  | _ => ""

#guard (places "/w/Plugins/P/Plugins/X.lean").map (fun p => (p.workspace, p.rel, p.plugin)) ==
  [("/w/Plugins/P", "Plugins/X.lean", "X"), ("/w", "Plugins/P/Plugins/X.lean", "P")]
#guard ["/w/Plugins/P.lean", "/w/Plugins/Shared/Go/A.lean", "/w/PluginsX/P.lean", "/w/Plugins"].map
    (fun f => (places f).map fun p => (p.workspace, p.plugin)) ==
  [[("/w", "P")], [("/w", "Shared")], [], []]

/-- The plugin's own file. -/
def rootPath (plugin : String) : String := s!"Plugins/{plugin}.lean"

/-- Whether gate 1 lets the file `rel` of `plugin` import `n` from `Plugins/`. -/
def follows (plugin rel : String) (n : Name) : Bool :=
  (Lint.plainComponents n).any (Lint.moduleAllowed (Imports.pluginRoots plugin rel))

/-- The files of the modules in `Plugins/` that `rel` imports, in the order of its imports. -/
def next (files : Files) (plugin rel : String) : Array String :=
  (((Surface.importsOf files rel).getD #[]).filter (follows plugin rel)).map Surface.modulePath

/-- The files that the plugin reaches, breadth first and its own file first. `none` is a run out of
fuel, which `search_isSome` rules out. -/
def search (files : Files) (plugin : String) : Option (Array String) :=
  CodeAudit.closure (next files plugin) #[rootPath plugin] files.length

/-- The files that make up the plugin, or the first reached file that `files` does not hold. -/
def closureOf (files : Files) (plugin : String) : Except String (Array String) :=
  match search files plugin with
  | none => .error s!"the import closure of {rootPath plugin} did not finish"
  | some reached =>
    match reached.find? fun p => (Surface.importsOf files p).isNone with
    | some p => .error s!"the plugin imports the module of {p}, which is not a regular UTF-8 file of the workspace"
    | none => .ok reached

/-- `b` is the file of a module in `Plugins/` that the file `a` imports. -/
def Imported (files : Files) (plugin a b : String) : Prop :=
  ∃ ns, Surface.importsOf files a = some ns ∧ ∃ n ∈ ns, follows plugin a n = true ∧
    b = Surface.modulePath n

/-- The files that the plugin reaches from its own file. -/
def Reached (files : Files) (plugin : String) : String → Prop :=
  Relation.ReflTransGen (Imported files plugin) (rootPath plugin)

private theorem mem_next {files : Files} {plugin a b : String} :
    b ∈ next files plugin a ↔ Imported files plugin a b := by
  cases h : Surface.importsOf files a <;> simp [next, Imported, h, and_assoc, eq_comm (a := b)]

/-- **The search never runs out of fuel**, whatever the files and their imports. -/
theorem search_isSome (files : Files) (plugin : String) : (search files plugin).isSome := by
  refine CodeAudit.closure_isSome (univ := files.map (·.1)) (fun a ha => ?_) _ (by simp)
  obtain ⟨b, hb⟩ := Array.exists_mem_of_ne_empty _ ha
  obtain ⟨ns, hns, _⟩ := mem_next.1 hb
  simp only [Surface.importsOf, Option.map_eq_some_iff] at hns
  obtain ⟨f, hf, -⟩ := hns
  have hp : f.1 = a := by simpa using List.find?_some hf
  exact hp ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hf)

private theorem mem_search {files : Files} {plugin : String} {out : Array String}
    (h : search files plugin = some out) (p : String) : p ∈ out ↔ Reached files plugin p := by
  simp [CodeAudit.mem_closure_iff h, CodeAudit.Reached, Reached, mem_next]

/-- **The judged files are exactly the reached ones.** -/
theorem mem_closureOf {files : Files} {plugin : String} {out : Array String}
    (h : closureOf files plugin = .ok out) (p : String) : p ∈ out ↔ Reached files plugin p := by
  obtain ⟨reached, hs⟩ := Option.isSome_iff_exists.1 (search_isSome files plugin)
  simp only [closureOf, hs] at h
  split at h <;> cases h
  exact mem_search hs p

/-- **The gate refuses the modules only for a missing file**: `closureOf` gives a result exactly when
each reached file is one of `files`. -/
theorem closureOf_isOk_iff (files : Files) (plugin : String) :
    (∃ out, closureOf files plugin = .ok out) ↔
      ∀ p, Reached files plugin p → (Surface.importsOf files p).isSome := by
  obtain ⟨reached, hs⟩ := Option.isSome_iff_exists.1 (search_isSome files plugin)
  have key : (∃ out, closureOf files plugin = .ok out) ↔
      reached.find? (fun p => (Surface.importsOf files p).isNone) = none := by
    simp only [closureOf, hs]
    split <;> simp_all
  simp [key, Array.find?_eq_none, mem_search hs, Option.isSome_iff_ne_none]

/-- **No import escapes.** When gate 1's import rule allows the import of `n` in a judged file, `n`
is a library, core or model module, or its file is judged too. -/
theorem judged_of_allowed {files : Files} {plugin p : String} {out : Array String}
    (h : closureOf files plugin = .ok out) (hp : p ∈ out) {ns : Array Name}
    (hns : Surface.importsOf files p = some ns) {n : Name} (hn : n ∈ ns) {mod : List String}
    (hm : Lint.plainComponents n = some mod)
    (ha : Lint.moduleAllowed (Imports.pluginAllowed plugin p) mod = true) :
    Lint.moduleAllowed Imports.Layer.plugin.allowed mod = true ∨ Surface.modulePath n ∈ out := by
  simp only [Lint.moduleAllowed, Imports.pluginAllowed, List.any_append, Bool.or_eq_true] at ha
  refine ha.imp id fun ha => (mem_closureOf h _).2 (((mem_closureOf h p).1 hp).tail ?_)
  exact ⟨ns, hns, n, hn, by simp [follows, hm, Lint.moduleAllowed, ha], rfl⟩

/-- The files that none of `plugins` reaches, or why the files of one of them cannot be told. -/
def unreached (files : Files) (plugins : List String) : Except String (List String) := do
  let reached ← plugins.mapM (closureOf files)
  return (files.map (·.1)).filter fun p => !reached.any (·.contains p)

private theorem exists_of_mem_mapM {files : Files} : ∀ {plugins : List String}
    {outs : List (Array String)}, plugins.mapM (closureOf files) = .ok outs →
      ∀ out ∈ outs, ∃ plugin ∈ plugins, closureOf files plugin = .ok out
  | [], outs, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    simp [← h]
  | q :: qs, outs, h => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i a ha
      split at h
      · cases h
      · rename_i as has
        cases h
        intro out hout
        rcases List.mem_cons.1 hout with rfl | hout
        · exact ⟨q, by simp, ha⟩
        · obtain ⟨p, hp, h⟩ := exists_of_mem_mapM has out hout
          exact ⟨p, by simp [hp], h⟩

/-- **Every file is judged.** When `unreached` finds none, each file belongs to one of the plugins, so
judging these plugins lints it. -/
theorem reached_of_unreached_nil {files : Files} {plugins : List String}
    (h : unreached files plugins = .ok []) {p : String} (hp : p ∈ files.map (·.1)) :
    ∃ plugin ∈ plugins, Reached files plugin p := by
  simp only [unreached, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i outs hs
    simp only [Except.ok.injEq, List.filter_eq_nil_iff] at h
    have hr := h p hp
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true, Array.contains_iff_mem] at hr
    obtain ⟨out, hout, hmem⟩ := hr
    obtain ⟨plugin, hq, hc⟩ := exists_of_mem_mapM hs out hout
    exact ⟨plugin, hq, (mem_closureOf hc p).1 hmem⟩

private def gives (files : Files) (expect : Except String (Array String)) : Bool :=
  match closureOf files "P", expect with
  | .error a, .error b => a == b
  | .ok a, .ok b => a == b
  | _, _ => false

-- A plugin of one file.
#guard gives [("Plugins/P.lean", #[`Mitos.Core, `Models.P])] (.ok #["Plugins/P.lean"])

-- Its own modules and the shared ones, through one another, and not the ones that nothing imports.
#guard gives [
    ("Plugins/P.lean", #[`Models.P, `Plugins.P.Reads]),
    ("Plugins/P/Reads.lean", #[`Plugins.P.Sub.Rows, `Plugins.Shared.Go.Tokens]),
    ("Plugins/P/Sub/Rows.lean", #[]),
    ("Plugins/P/Unused.lean", #[]),
    ("Plugins/Shared/Go/Tokens.lean", #[`Plugins.Shared.Go.Rows]),
    ("Plugins/Shared/Go/Rows.lean", #[])]
  (.ok #["Plugins/P.lean", "Plugins/P/Reads.lean", "Plugins/P/Sub/Rows.lean",
    "Plugins/Shared/Go/Tokens.lean", "Plugins/Shared/Go/Rows.lean"])

-- Gate 1 refuses these imports, so nothing follows them: another plugin and its folder, a name that
-- only starts like the plugin's, and a plugin's module from a shared one.
#guard gives [("Plugins/P.lean", #[`Plugins.Q, `Plugins.Q.Run, `Plugins.PX.Run, `Plugins.Shared.A]),
    ("Plugins/Shared/A.lean", #[`Plugins.P.Run])]
  (.ok #["Plugins/P.lean", "Plugins/Shared/A.lean"])

#guard gives [("Plugins/P.lean", #[`Plugins.P.Run])] (.error
  "the plugin imports the module of Plugins/P/Run.lean, which is not a regular UTF-8 file of the workspace")

-- An import cycle ends the search. Lake refuses it.
#guard gives [("Plugins/P.lean", #[`Plugins.P.Run]), ("Plugins/P/Run.lean", #[`Plugins.P])]
  (.ok #["Plugins/P.lean", "Plugins/P/Run.lean"])

-- A module that only another plugin or an unreached module imports is still unreached.
#guard (unreached [("Plugins/P.lean", #[`Plugins.P.Run]), ("Plugins/P/Run.lean", #[]),
    ("Plugins/Q.lean", #[`Plugins.P.Bad]), ("Plugins/P/Bad.lean", #[]),
    ("Plugins/Shared/A.lean", #[`Plugins.Shared.B]), ("Plugins/Shared/B.lean", #[])]
  ["P", "Q"]).toOption == some ["Plugins/P/Bad.lean", "Plugins/Shared/A.lean", "Plugins/Shared/B.lean"]

end MitosGate.PluginModules
