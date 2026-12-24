module

public import Lean.Elab.Import
public import Lean.Util.Path
public import MitosGate.Imports
public import MitosGate.Lint
public import MitosGate.Util
public import MitosGate.Workflow.UnitCache

@[expose] public section

/-!
A checkout as a `UnitCache.Repo`: each tracked file under its path, with the files it imports. It
refuses rather than guesses. A file that Git tracks in another mode, that is not UTF-8, whose header
does not parse, or that imports a module found nowhere or in two folders gets no node, so nothing
that reaches it has a key, and it runs. The same holds for an import whose name has a component that is
not a plain identifier: Lean joins components into a path, so `Mathlib.«..».«..».A` can name a file of
this checkout.

It follows imports only. A file that a module reads in another way, such as by `include_str`, is a
dependency that the unit has to declare.

`dep`, `node` and `parseEntry` decide and have theorems. `read` and `keyOf` are glue around Git,
Lean's header parser and `sha256sum`.
-/

namespace MitosGate.Workflow.UnitCache

open Lean (Name)

/-- A module of the toolchain or of a pinned package. `lean-toolchain` and the manifests fix its text,
so every unit has to depend on those files. -/
def pinned (n : Name) : Bool :=
  (["Lean", "Lake"] ++ Imports.libraryRoots).contains (n.getRoot.toString (escape := false))

/-- The file that an import adds, given the tracked files a module name could mean. A tracked file
counts before a pinned library of that name. -/
def dep (find : Name → List String) (n : Name) : Option (List String) :=
  if (Lint.plainComponents n).isNone then none
  else match find n with
  | [p] => some [p]
  | [] => if pinned n then some [] else none
  | _ => none

/-- The node of a regular file. `imports` is `none` when its header does not parse. -/
def node (find : Name → List String) (mode text : String) (imports : Option (List Name)) :
    Option Node :=
  if mode = "100644" ∨ mode = "100755" then
    (imports.bind (·.mapM (dep find))).map fun ds => ⟨mode, text, ds.flatten⟩
  else none

/-- **A node has every import accounted for.** Its dependencies are exactly the tracked files that
its imports name, and an import that names none is a plain name under a pinned library's root. -/
theorem node_spec {find : Name → List String} {mode text : String} {imports : Option (List Name)}
    {x : Node} (h : node find mode text imports = some x) :
    x.mode = mode ∧ x.text = text ∧ ∃ ns, imports = some ns ∧
      (∀ p, p ∈ x.deps ↔ ∃ n ∈ ns, find n = [p]) ∧
      ∀ n ∈ ns, (Lint.plainComponents n).isSome ∧
        ((∃ p, find n = [p]) ∨ find n = [] ∧ pinned n = true) := by
  unfold node at h
  split at h
  case isFalse => cases h
  obtain ⟨ds, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨ns, hns, hds⟩ := Option.bind_eq_some_iff.mp hb
  refine ⟨rfl, rfl, ns, hns, ?_⟩
  rw [List.mapM_eq_some_iff_forall₂] at hds
  clear h hb hns
  induction hds with
  | nil => simp
  | @cons n d ns ds hd _ ih =>
    have : (∀ p, p ∈ d ↔ find n = [p]) ∧
        (Lint.plainComponents n).isSome ∧
        ((∃ p, find n = [p]) ∨ find n = [] ∧ pinned n = true) := by
      unfold dep at hd
      split at hd
      · cases hd
      have plain : (Lint.plainComponents n).isSome := by simp_all [Option.isSome_iff_ne_none]
      split at hd
      · next p e =>
        cases hd
        rw [e]
        exact ⟨fun q => by grind, plain, .inl ⟨p, rfl⟩⟩
      · next e => split at hd <;> simp_all
      · cases hd
    simp only [List.flatten_cons, List.mem_append, List.mem_cons, exists_eq_or_imp, this.1, ih.1,
      forall_eq_or_imp, implies_true, true_and]
    exact ⟨this.2, ih.2⟩

/-- One record of `git ls-files --format='%(objectmode) %(stage) %(path)'`: the mode and the path. A
path with a merge conflict has another stage and gives nothing. -/
def parseEntry (s : String) : Option (String × String) :=
  let cs := s.toList
  if (cs.drop 6).take 3 = [' ', '0', ' '] then
    some (String.ofList (cs.take 6), String.ofList (cs.drop 9))
  else none

theorem parseEntry_record {mode path : String} (h : mode.length = 6) :
    parseEntry (mode ++ " 0 " ++ path) = some (mode, path) := by
  have h : mode.toList.length = 6 := by rwa [String.length_toList]
  have e : (mode ++ " 0 " ++ path).toList = mode.toList ++ ([' ', '0', ' '] ++ path.toList) := by
    simp
  simp only [parseEntry, e]
  rw [List.drop_left' h, List.take_left' h, show 9 = 6 + 3 from rfl, ← List.drop_drop,
    List.drop_left' h]
  simp

#guard parseEntry "100755 0 a b.sh" == some ("100755", "a b.sh")
#guard parseEntry "100644 2 a" == none

/-- The names that a Lean file imports, by the parser that Lean builds the file with: every
`import`, whether `public`, `meta` or `all`, and `Init` when it is implicit. The errors come first,
because `HeaderSyntax.imports` panics on some headers that have one. -/
def importsOf (text : String) : IO (Option (List Name)) := do
  let (header, _, msgs) ← Lean.Parser.parseHeader (Lean.Parser.mkInputContext text "<header>")
  return if msgs.hasErrors then none
    else some ((Lean.Elab.HeaderSyntax.imports header).toList.map (·.module))

/-- Every tracked file of the checkout at `root` that has a node. `dirs` are the source folders of
its Lean packages, and must hold them all: a file that shadows a library in a folder left out would
count as that library. -/
def read (root : System.FilePath) (dirs : List System.FilePath) : IO (Std.HashMap String Node) := do
  let args := #["-C", root.toString, "ls-files", "-z", "--format=%(objectmode) %(stage) %(path)"]
  let out ← IO.Process.output { cmd := "git", args }
  if out.exitCode != 0 then throw <| IO.userError s!"git ls-files failed: {out.stderr}"
  let mut files := #[]
  for record in (out.stdout.splitOn "\x00").filter (!·.isEmpty) do
    let some file := parseEntry record
      | throw <| IO.userError s!"git ls-files: {(repr record).pretty} is not a merged file"
    files := files.push file
  let tracked := Std.HashSet.ofArray (files.map (·.2))
  let find (n : Name) : List String :=
    (dirs.map fun d => (Lean.modToFilePath d n "lean").toString).filter tracked.contains
  let mut nodes := {}
  for (mode, path) in files do
    let some text ← (some <$> IO.FS.readFile (root / path)) <|> pure none | continue
    let imports ← if path.endsWith ".lean" then importsOf text else pure (some [])
    if let some x := node find mode text imports then nodes := nodes.insert path x
  return nodes

/-- The key of `name`, or nothing when something it reaches has no node. -/
def keyOf (nodes : Std.HashMap String Node) (name : String) : IO (Option String) :=
  (input nodes.size (nodes[·]?) name).mapM fun i => sha256 (encode i)

end MitosGate.Workflow.UnitCache
