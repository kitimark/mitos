module

public import MitosGate.Workflow.UnitCache.Read
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace

@[expose] public section

/-!
The keys of CI units (`MitosGate.Workflow.UnitCache`) on real files: a scratch Git repository, where
each case makes one change and names the files whose key changes, and this checkout.
-/

namespace MitosGateTest.Suite.UnitCache

open System (FilePath)
open MitosGate.Workflow.UnitCache (read keyOf)

/-- `Top` reaches `Leaf` through `Mid`. `Other` reaches none of them. -/
def files : List (String × String) :=
  [ ("src/Top.lean", "import Mid\n"),
    ("src/Mid.lean", "module\n\npublic import Leaf\nimport Lean.Data.Json\n"),
    ("src/Leaf.lean", "def leaf := 1\n"),
    ("src/Other.lean", "import Init\n"),
    ("data.txt", "data\n") ]

def names : List String := files.map (·.1)

def keys (dir : FilePath) (dirs : List FilePath := ["src", "lib"]) : IO (List (Option String)) := do
  Workspace.git dir #["add", "-A"] |> discard
  let nodes := (← read dir dirs).nodes
  names.mapM (keyOf nodes)

/-- After `change`, exactly the files of `moved` have another key, and those of `lost` have none. -/
def case (name : String) (moved lost : List String) (change : FilePath → IO Unit) :
    CheckM Unit := do
  let dir ← IO.FS.createTempDir
  try
    Workspace.git dir #["init", "-q"] |> discard
    for (path, text) in files do Workspace.writeFile dir path text
    let before ← keys dir
    expect s!"{name}: every file has a key before" (before.all (·.isSome)) s!"{before}"
    change dir
    let after ← keys dir
    let pick (p : Option String × Option String → Bool) :=
      ((names.zip (before.zip after)).filter fun x => p x.2).map (·.1)
    expectEq s!"{name}: the keys that changed" (pick fun (b, a) => a.isSome && b != a) moved
    expectEq s!"{name}: the keys that are gone" (pick fun (_, a) => a.isNone) lost
  finally IO.FS.removeDirAll dir

def chain : List String := ["src/Top.lean", "src/Mid.lean", "src/Leaf.lean"]

def checkout (root : FilePath) : CheckM Unit := do
  let nodes := (← read root ["core", "gate", "gate/vendor/l4yaml", "gate-test", "tools"]).nodes
  for path in ["gate/Main.lean", "gate-test/MitosGateTest/Main.lean"] do
    expect s!"{path} has a key" (← keyOf nodes path).isSome

@[mitos_suite]
def suite : Suite where
  module := this_module%
  run ctx := do
    case "no change" [] [] fun _ => pure ()
    case "one byte, two imports down" chain [] (Workspace.writeFile · "src/Leaf.lean" "def leaf := 2\n")
    case "an unrelated file" ["data.txt"] [] (Workspace.writeFile · "data.txt" "Data\n")
    case "a file mode" chain [] fun d => Workspace.runOk "chmod" #["+x", (d / "src/Leaf.lean").toString]
    for word in ["import", "public import", "meta import", "import all"] do
      case s!"a new `{word}`" ["src/Other.lean"] []
        (Workspace.writeFile · "src/Other.lean" s!"module\n\n{word} Leaf\n")
      case s!"a missing module under `{word}`" [] ["src/Other.lean"]
        (Workspace.writeFile · "src/Other.lean" s!"module\n\n{word} Gone\n")
    for name in ["Mathlib.«..».src.Leaf", "Lean.«a/b»", "Mathlib.«.».Leaf"] do
      case s!"an import of `{name}`" [] ["src/Other.lean"]
        (Workspace.writeFile · "src/Other.lean" s!"import {name}\n")
    case "a deleted module" [] chain fun d => IO.FS.removeFile (d / "src/Leaf.lean")
    case "a module in two folders" [] (chain.take 2) (Workspace.writeFile · "lib/Leaf.lean" "")
    case "a tracked file shadows a library" (chain.take 2) []
      (Workspace.writeFile · "src/Lean/Data/Json.lean" "")
    case "a header that does not parse" [] chain (Workspace.writeFile · "src/Leaf.lean" "import\n")
    case "a symbolic link" [] chain fun d => do
      IO.FS.removeFile (d / "src/Leaf.lean")
      Workspace.runOk "ln" #["-s", "../data.txt", (d / "src/Leaf.lean").toString]
    case "bytes that are not UTF-8" [] ["data.txt"] fun d =>
      IO.FS.writeBinFile (d / "data.txt") ⟨#[0xff]⟩
    case "an import cycle" chain [] (Workspace.writeFile · "src/Leaf.lean" "import Top\n")
    checkout ctx.root

end MitosGateTest.Suite.UnitCache
