module

public import MitosRun.Git
public import MitosRun.LeanPilot.Reviewed
public import Mitos.Core.Snapshot.Record
public import Std.Data.HashMap

@[expose] public section

/-!
The Lean build contexts of a scan (#1390). Every folder of a pinned repository that holds a
`lakefile.toml` or a `lakefile.lean` is one context: what `lake` sees from there. The pinned trees
are the files that are known, and every repository of the scan is a checkout that a manifest can
point to at its commit. `MitosRun.LeanPilot.Inputs.context` reads the Lake files with the decoders
of the pinned Lake and runs none of them.

A `lakefile.lean` is a program. Its package has the libraries that a person read in that very file
(`LeanPilot.Reviewed`), or none, and either way it leaves every answer of its context unconfirmed.

The decisions are `folders`, `contextName` and `complete`, with their theorems: which folders are
contexts, what they are called, and when the known files are all files. Reading the blobs and the Lake
files is glue. The known files are the regular files of the repositories that hold a Lake file, so a
repository with a link or a submodule makes every context incomplete: Lake follows a link, such as a
`lakefile.lean` that is one, and the scan does not.
-/

namespace MitosRun.Builds

open Mitos
open Mitos.LeanProvider (Loc)
open MitosRun.LeanPilot (Inputs Checkout)

/-- A path of a tree as the parts of a `Loc`. -/
def locOf (repo path : String) : Loc := ⟨repo, MitosTable.splitStr '/' path⟩

/-- The names of the Lake files that make a folder a context. -/
def lakeFiles : List String := ["lakefile.toml", "lakefile.lean"]

/-- The folder of a Lake file, or `none` for any other path. -/
def folderOf (path : List String) : Option (List String) :=
  match path.getLast? with
  | some f => if lakeFiles.contains f then some path.dropLast else none
  | none => none

/-- The folders of a repository's files that hold a Lake file, once each, in the order of the
files. -/
def folders (paths : List (List String)) : List (List String) :=
  (paths.filterMap folderOf).dedup

theorem folders_nodup (paths : List (List String)) : (folders paths).Nodup :=
  List.nodup_dedup _

theorem folderOf_eq_some {p d : List String} : folderOf p = some d ↔ ∃ f ∈ lakeFiles, p = d ++ [f] := by
  unfold folderOf
  constructor
  · intro h
    split at h
    · rename_i f hf
      split at h
      · cases h
        obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hf
        exact ⟨f, by simpa using ‹lakeFiles.contains f = true›, by simp⟩
      · cases h
    · cases h
  · rintro ⟨f, hf, rfl⟩
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat]
    simp_all

theorem mem_folders {paths : List (List String)} {d : List String} :
    d ∈ folders paths ↔ ∃ f ∈ lakeFiles, d ++ [f] ∈ paths := by
  simp only [folders, List.mem_dedup, List.mem_filterMap, folderOf_eq_some]
  constructor
  · rintro ⟨p, hp, f, hf, rfl⟩
    exact ⟨f, hf, hp⟩
  · rintro ⟨f, hf, hp⟩
    exact ⟨_, hp, f, hf, rfl⟩

/-- The name of a context: the repository, then its folder. A repository's name holds no `/`
(`validName`), so two contexts have one name only when they are one folder of one repository. -/
def contextName (repo : String) (folder : List String) : String :=
  "/".intercalate (repo :: folder)

theorem split_contextName {r : String} {d : List String} (h : ∀ a ∈ r :: d, '/' ∉ a.toList) :
    MitosTable.splitStr '/' (contextName r d) = r :: d := by
  unfold contextName MitosTable.splitStr
  rw [String.toList_intercalate, show "/".toList = ['/'] from rfl,
    List.splitOn_intercalate _ (by simpa using h) (by simp)]
  simp [Function.comp_def]

theorem contextName_inj {r r' : String} {d d' : List String} (h : ∀ a ∈ r :: d, '/' ∉ a.toList)
    (h' : ∀ a ∈ r' :: d', '/' ∉ a.toList) (he : contextName r d = contextName r' d') :
    r = r' ∧ d = d' := by
  have e := congrArg (MitosTable.splitStr '/') he
  rw [split_contextName h, split_contextName h'] at e
  simpa using e

/-! ## Glue -/

/-- One repository of the scan: its row, where Git holds it, and its tree. -/
structure Tree where
  name : String
  url : String
  commit : String
  dir : System.FilePath
  entries : List TreeEntry
  complete : Bool

def Tree.isRegular (e : TreeEntry) : Bool := e.mode = .file || e.mode = .exec

/-- Whether the regular files of the trees are all their files: every path has a name, and none is a
link or a submodule. -/
def complete (ts : List Tree) : Bool := ts.all fun t => t.complete && t.entries.all Tree.isRegular

theorem complete_iff {ts : List Tree} :
    complete ts = true ↔ ∀ t ∈ ts, t.complete = true ∧ ∀ e ∈ t.entries, Tree.isRegular e = true := by
  simp [complete]

/-- The contexts of the scanned repositories, each with the Lake files that were read for it and the
text of its folder's `lean-toolchain`. `rows` is what people read in a `lakefile.lean`. A thrown string
aborts the scan. -/
def derive (rows : List LeanPilot.Reviewed) (ts : List Tree)
    (readBlob : System.FilePath → String → IO (Except String ByteArray)) :
    IO (Except String (List Snapshot.Build)) := do
  -- Only a repository with a Lake file can be a package, so only its files are listed.
  let paths (t : Tree) := (t.entries.filter (Tree.isRegular ·)).map fun e => MitosTable.splitStr '/' e.path
  let lean := ts.filter fun t => !(folders (paths t)).isEmpty
  let files := lean.flatMap fun t =>
    (t.entries.filter (Tree.isRegular ·)).map fun e => locOf t.name e.path
  let oid : Std.HashMap (String × String) (System.FilePath × String) :=
    .ofList <| ts.flatMap fun t =>
      (t.entries.filter (Tree.isRegular ·)).map fun e => ((t.name, e.path), (t.dir, e.oid))
  let pathOf (l : Loc) : String := "/".intercalate l.path
  let read (seen : IO.Ref (List Snapshot.Input)) (l : Loc) : IO String := do
    let some (dir, blob) := oid[(l.repo, pathOf l)]? |
      throw <| .userError s!"{l.repo}: {pathOf l} is not a file of the tree"
    match ← readBlob dir blob with
    | .error e => throw <| .userError s!"{l.repo}: {e}"
    | .ok bytes =>
      let some text := String.fromUTF8? bytes |
        throw <| .userError s!"{l.repo}: {pathOf l} is not UTF-8"
      seen.modify fun xs =>
        let i : Snapshot.Input := ⟨l.repo, pathOf l, blob⟩
        if xs.contains i then xs else xs ++ [i]
      return text
  let checkouts : List Checkout := ts.map fun t => ⟨t.name, some t.url, some t.commit⟩
  try
    let mut out := #[]
    for t in lean do
      for d in folders (paths t) do
        let seen ← IO.mkRef []
        let inputs : Inputs :=
          { checkouts, files, complete := complete lean, read := read seen
            reviewed := fun package dir file text => do
              let some (_, blob) := oid[(file.repo, pathOf file)]? |
                throw <| .userError s!"{file.repo}: {pathOf file} is not a file of the tree"
              match LeanPilot.Reviewed.targets rows blob text package dir with
              | .ok ds => return ds
              | .error e => throw <| .userError s!"{LeanPilot.Reviewed.file}: {e}" }
        let (context, _) ← inputs.context (contextName t.name d) ⟨t.name, d⟩
        let toolchainAt : Loc := ⟨t.name, d ++ ["lean-toolchain"]⟩
        let toolchain ← if files.contains toolchainAt then
            pure ((← read seen toolchainAt).trimAscii.toString)
          else pure ""
        out := out.push { toolchain, context, inputs := ← seen.get }
    return .ok out.toList
  catch e => return .error e.toString

end MitosRun.Builds
