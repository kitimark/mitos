module

public import Lean.Elab.Import
public import Lean.Util.Path
public import MitosGate.Imports
public import MitosGate.Lint
public import MitosGate.Util
public import MitosGate.Workflow.UnitCache
import Mathlib.Data.List.Basic

@[expose] public section

/-!
A checkout as a `UnitCache.Repo`: each tracked file under its path, with the files it imports. It
refuses rather than guesses. A file that Git tracks in another mode, that is not UTF-8, whose header
does not parse, or that imports a module found nowhere or in two folders gets no node, so nothing
that reaches it has a key, and it runs. The same holds for an import whose name has a component that is
not a plain identifier: Lean joins components into a path, so `Mathlib.«..».«..».A` can name a file of
this checkout.

It follows imports only. A file that a module reads in another way, such as by `include_str`, is a
dependency that the unit has to declare. Each file also has a node under `textOf` its path, with no
dependencies, for a unit that reads the file and does not build it.

`dep`, `node`, `textNode` and `parseEntry` decide and have theorems. `read` and `keyOf` are glue around Git,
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

/-- Each byte as the character with its number. -/
def bytesText (b : ByteArray) : String :=
  String.ofList (b.data.toList.map fun x => Char.ofNat x.toNat)

theorem byteChar_injective : Function.Injective fun x : UInt8 => Char.ofNat x.toNat := by
  have back : ∀ n < 256, (Char.ofNat n).toNat = n := by decide +kernel
  intro a b h
  have h := congrArg Char.toNat h
  exact UInt8.toNat_inj.mp (by simpa only [back _ a.toNat_lt, back _ b.toNat_lt] using h)

theorem bytesText_injective : Function.Injective bytesText := fun _ _ h =>
  ByteArray.ext (Array.toList_inj.mp
    (List.map_injective_iff.mpr byteChar_injective (String.ofList_injective h)))

/-- The node of a regular file's bytes alone, for a unit that reads the file and does not build it.
Bytes that are not UTF-8 are marked in the mode. -/
def textNode (mode : String) (bytes : ByteArray) : Option Node :=
  if mode = "100644" ∨ mode = "100755" then
    match String.fromUTF8? bytes with
    | some text => some ⟨mode, text, []⟩
    | none => some ⟨mode ++ " bytes", bytesText bytes, []⟩
  else none

theorem fromUTF8?_some {b : ByteArray} (h : String.fromUTF8? b = some t) : t.toByteArray = b := by
  unfold String.fromUTF8? at h
  split at h
  · cases h; rfl
  · cases h

/-- **A file has the same text node only with the same mode and bytes.** -/
theorem textNode_injective (h : textNode mode bytes = some x) (h' : textNode mode' bytes' = some x) :
    mode = mode' ∧ bytes = bytes' := by
  unfold textNode at h h'
  split at h <;> split at h' <;> try contradiction
  rename_i m m'
  split at h <;> split at h' <;> cases h <;> simp only [Option.some.injEq, Node.mk.injEq] at h'
  · next e _ _ e' =>
    exact ⟨h'.1.symm, (fromUTF8?_some e).symm.trans (h'.2.1 ▸ fromUTF8?_some e')⟩
  · rcases m with rfl | rfl <;> rcases m' with rfl | rfl <;> simp at h'
  · rcases m with rfl | rfl <;> rcases m' with rfl | rfl <;> simp at h'
  · refine ⟨?_, bytesText_injective h'.2.1.symm⟩
    rcases m with rfl | rfl <;> rcases m' with rfl | rfl <;> simp at h' ⊢

/-- The tracked paths of a checkout, and the nodes of those that have one. -/
structure Checkout where
  paths : List String
  nodes : Std.HashMap String Node

/-- The mode and path of each tracked file of the checkout at `root`. -/
def trackedFiles (root : System.FilePath) : IO (List (String × String)) := do
  let args := #["-C", root.toString, "ls-files", "-z", "--format=%(objectmode) %(stage) %(path)"]
  let out ← IO.Process.output { cmd := "git", args }
  if out.exitCode != 0 then throw <| IO.userError s!"git ls-files failed: {out.stderr}"
  ((out.stdout.splitOn "\x00").filter (!·.isEmpty)).mapM fun record => do
    let some file := parseEntry record
      | throw <| IO.userError s!"git ls-files: {(repr record).pretty} is not a merged file"
    return file

/-- The tracked files of the checkout at `root`. `dirs` are the source folders of
its Lean packages, and must hold them all: a file that shadows a library in a folder left out would
count as that library. -/
def read (root : System.FilePath) (dirs : List System.FilePath) : IO Checkout := do
  let files ← trackedFiles root
  let tracked := Std.HashSet.ofList (files.map (·.2))
  let find (n : Name) : List String :=
    (dirs.map fun d => (Lean.modToFilePath d n "lean").toString).filter tracked.contains
  let mut nodes := {}
  for (mode, path) in files do
    -- Neither kind of node takes another mode, and a link would be followed out of the checkout.
    unless mode == "100644" || mode == "100755" do continue
    let some bytes ← (some <$> IO.FS.readBinFile (root / path)) <|> pure none | continue
    if let some x := textNode mode bytes then nodes := nodes.insert (textOf path) x
    let some text := String.fromUTF8? bytes | continue
    let imports ← if path.endsWith ".lean" then importsOf text else pure (some [])
    if let some x := node find mode text imports then nodes := nodes.insert path x
  return { paths := files.map (·.2), nodes }

/-- The key of `name`, or nothing when something it reaches has no node. -/
def keyOf (nodes : Std.HashMap String Node) (name : String) : IO (Option String) :=
  (input nodes.size (nodes[·]?) name).mapM fun i => sha256 (encode i)

end MitosGate.Workflow.UnitCache
