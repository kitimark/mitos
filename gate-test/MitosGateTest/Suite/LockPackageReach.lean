module

public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Suite.LockMeaning
meta import MitosGateTest.Suite.LockMeaning
public import MitosGateTest.Suite.LockPackageManifest
public import MitosGateTest.Workspace

@[expose] public section

/-!
What a spec reaches through a Git package. The examples and expected lines come from
`gate/lock-package-test.sh`. Each change is a new local commit. Lake resolves the new
pin in core and in the root before we build and run the real gate in the scratch tree.
-/

namespace MitosGateTest.Suite.LockPackageReach

open System (FilePath)
open Workspace (git has writeFile)
open LockPackageManifest (lake lakePaths runLock expectLock)
open LockMeaning (entryLines)

structure Toy where
  root : FilePath
  repo : FilePath
  dir : FilePath

def setup (root tmp : FilePath) : IO Toy := do
  let repo := tmp / "remote"
  let dir := tmp / "ws"
  let toolchain ← IO.FS.readFile (root / "lean-toolchain")
  for d in [repo, dir, dir / "core"] do writeFile d "lean-toolchain" toolchain
  discard <| git repo #["init", "-q"]
  writeFile repo "lakefile.toml" "name = \"toyext\"
defaultTargets = [\"ToyExt\"]

[[lean_lib]]
name = \"ToyExt\"
globs = [\"ToyExt\", \"ToyExt.+\"]
"
  writeFile dir "lakefile.toml"
    "name = \"toy-root\"\n\n[[require]]\nname = \"toy-core\"\npath = \"core\"\n"
  return { root, repo, dir }

def Toy.spec (t : Toy) (modName extra : String) : IO Unit := do
  let more := if modName.isEmpty then "" else s!"import ToyExt.{modName}\n"
  writeFile t.dir "core/Mitos/Core/Spec.lean" s!"import ToyExt
{more}
namespace Mitos.Core.Spec

def used : Nat := ToyExt.box 0
def usedThm : ToyExt.box 0 ≥ 0 := ToyExt.box_ge 0
def usedWrap : Nat := ToyExt.wrapped 0
{extra}
end Mitos.Core.Spec
"

def Toy.publish (t : Toy) (file source : String) : IO Unit := do
  writeFile t.repo file source
  discard <| git t.repo #["add", "-A"]
  discard <| git t.repo #["commit", "-q", "-m", file]
  let rev ← git t.repo #["rev-parse", "HEAD"]
  let core := t.dir / "core"
  writeFile core "lakefile.toml" s!"name = \"toy-core\"
packagesDir = \"../.lake/packages\"
defaultTargets = [\"ToyCore\"]

[[require]]
name = \"toyext\"
git = \"file://{t.repo}\"
rev = \"{rev}\"

[[lean_lib]]
name = \"ToyCore\"
globs = [\"Mitos.Core.+\"]
"
  discard <| lake core #["update", "toyext"]
  discard <| lake t.dir #["update"]
  discard <| lake core #["build"]
  unless (← git (t.dir / ".lake/packages/toyext") #["rev-parse", "HEAD"]) == rev do
    throw <| IO.userError s!"Lake did not check out {file} at {rev}"

def Toy.lock (t : Toy) (name : String) : CheckM String := do
  let file := t.dir / "statements.lock"
  if ← file.pathExists then IO.FS.removeFile file
  let (lp, path) ← lakePaths t.root t.dir
  expectLock name (← runLock t.root t.dir lp path #[]) 0 ["wrote statements.lock"]
  return ← IO.FS.readFile file

/-- Compare exact entries with multiplicity, ignoring comments, blank lines and order. -/
def minus (a b : String) : List String :=
  (entryLines b).foldl List.erase (entryLines a)

def movesOnly (start a b : String) : Bool :=
  match minus a b, minus b a with
  | [old], [new] => old.startsWith start && new.startsWith start
  | _, _ => false

theorem movesOnly_iff (start a b : String) :
    movesOnly start a b = true ↔ ∃ old new : String,
      minus a b = [old] ∧ minus b a = [new] ∧
        old.startsWith start = true ∧ new.startsWith start = true := by
  unfold movesOnly
  split <;> simp_all

#guard movesOnly "box " "x\nbox a" "# header\nbox b\n\nx"
#guard !movesOnly "box " "box a" "box a"
#guard !movesOnly "box " "box a" "box b\nbox b"
#guard !movesOnly "box " "x\nbox a" "y\nbox b"
#guard !movesOnly "box " "box a" "boxed b"

def toy (box helper : Nat) (extra : String := "") : String := s!"namespace ToyExt

def box (n : Nat) : Nat := n + {box}

theorem box_ge (n : Nat) : box n ≥ n := by
  unfold box
{extra}  exact Nat.le_add_right n _

private def helper (n : Nat) : Nat := n + {helper}

def wrapped (n : Nat) : Nat := helper n

end ToyExt
"

def definitions (t : Toy) : CheckM Unit := do
  t.spec "" ""
  t.publish "ToyExt.lean" (toy 1 2)
  expect "toy workspace builds from a file:// package"
    (← (t.dir / "core/.lake/build/lib/lean/Mitos/Core/Spec.olean").pathExists)
  let base ← t.lock "initial spec"
  let lines := entryLines base
  expect "a spec definition using a toy definition gives ext lines"
    (["ext def ToyExt.box ", "ext theorem ToyExt.box_ge ", "ext def ToyExt.wrapped ",
      "def Mitos.Core.Spec.used "].all (fun s => lines.any (·.startsWith s)) &&
      !has base "helper") base

  t.publish "ToyExt.lean" (toy 3 2)
  let body ← t.lock "definition change"
  expect "a toy definition body change moves only its ext line"
    (movesOnly "ext def ToyExt.box " base body) body

  t.publish "ToyExt.lean" (toy 1 2 "  have h := Nat.le_add_right n (n + 1)\n")
  expectEq "a toy theorem proof change moves nothing" (← t.lock "proof change") base

  t.publish "ToyExt.lean" (toy 1 5)
  let helper ← t.lock "private helper change"
  expect "a toy private helper change moves the referencing line"
    (movesOnly "ext def ToyExt.wrapped " base helper) helper

  t.publish "ToyExt.lean" (toy 1 2)
  expectEq "restore the toy package" (← t.lock "restored spec") base

def colorLines (lock order : String) (indices : List (String × Nat)) : Bool :=
  let lines := entryLines lock
  let hasLine (start stop : String) := lines.any fun l =>
    l.startsWith start && l.endsWith stop && l.length ≥ start.length + stop.length
  hasLine "ext inductive ToyExt.Color " (" ctors=" ++ order) &&
    indices.all fun (name, i) => hasLine ("ext ctor ToyExt.Color." ++ name ++ " ") s!" cidx={i}"

theorem colorLines_iff (lock order : String) (indices : List (String × Nat)) :
    colorLines lock order indices = true ↔
    let present := fun (left right : String) => ∃ l ∈ entryLines lock,
      l.startsWith left = true ∧ l.endsWith right = true ∧ left.length + right.length ≤ l.length
    present "ext inductive ToyExt.Color " (" ctors=" ++ order) ∧
      ∀ p ∈ indices, present ("ext ctor ToyExt.Color." ++ p.1 ++ " ") s!" cidx={p.2}" := by
  simp [colorLines, List.any_eq_true, List.all_eq_true, and_assoc, ge_iff_le]

#guard colorLines "ext inductive ToyExt.Color x ctors=A\next ctor ToyExt.Color.red x cidx=0"
  "A" [("red", 0)]
#guard !colorLines "ext inductive ToyExt.Color x ctors=A\next ctor ToyExt.Color.red x cidx=1"
  "A" [("red", 0)]

def colors (t : Toy) : CheckM Unit := do
  t.spec "Color" "def usedColor : ToyExt.Color := ToyExt.Color.red"
  let change (ctors : String) : CheckM String := do
    t.publish "ToyExt/Color.lean" s!"namespace ToyExt\n\ninductive Color\n{ctors}\n\nend ToyExt\n"
    t.lock ctors
  let two ← change "| red | green"
  expect "a reached toy inductive gives ext lines for its constructors"
    (colorLines two "ToyExt.Color.red,ToyExt.Color.green" [("red", 0), ("green", 1)] &&
     !has two "Color.blue") two
  let three ← change "| red | green | blue"
  expect "adding a toy constructor changes the lock"
    (two != three && (minus three two).any (·.startsWith "ext ctor ToyExt.Color.blue ")) three
  let rev ← change "| blue | green | red"
  expect "reordering toy constructors changes the lock"
    (rev != three && colorLines rev "ToyExt.Color.blue,ToyExt.Color.green,ToyExt.Color.red"
      [("blue", 0), ("green", 1), ("red", 2)] &&
     colorLines three "ToyExt.Color.red,ToyExt.Color.green,ToyExt.Color.blue"
      [("red", 0), ("green", 1), ("blue", 2)]) rev

/-- The same lock must pass at the original revision and fail for each edit. -/
def privateCase (t : Toy) (modName spec source name : String) (pinned : String → Bool)
    (changes : List (String × String)) : CheckM Unit := do
  let file := s!"ToyExt/{modName}.lean"
  t.spec modName spec
  t.publish file source
  let saved ← t.lock modName
  expect name (pinned saved) saved
  let check (label : String) (code : UInt32) (diagnostic : String) : CheckM Unit := do
    let lock := t.dir / "statements.lock"
    IO.FS.writeFile lock saved
    let (lp, path) ← lakePaths t.root t.dir
    expectLock label (← runLock t.root t.dir lp path #["--check"]) code [diagnostic]
    expectEq s!"{label} preserves the lock" (← IO.FS.readFile lock) saved
  check s!"{modName} before editing" 0 "statements.lock up to date"
  for (label, edit) in changes do
    t.publish file edit
    check label 1 "out of date"

def hole (value : String) (k : Nat) : String := s!"import Lean
open Lean Meta Elab Term

namespace ToyExt

inductive Foo
| a
| b

private instance : Inhabited Foo := ⟨Foo.{value}⟩

private def privK : Nat := {k}

elab \"privKTerm\" : term => do
  let n := mkPrivateNameCore `ToyExt.Hole `ToyExt.privK
  mkConst n

end ToyExt
"

def privateCases (t : Toy) : CheckM Unit := do
  let card (ctors : String) :=
    s!"namespace ToyExt\nprivate inductive H\n{ctors}\ndef Card : Type := H\nend ToyExt\n"
  privateCase t "Card" "def usedCard : Prop := ∀ x y : ToyExt.Card, x = y"
    (card "| left\n| right") "a private toy inductive is pinned"
    (fun s => has s "left" && has s "right" && (entryLines s).any (·.startsWith "ext inductive "))
    [("dropping a private toy constructor changes the lock", card "| left")]

  let pair (ty : String) :=
    s!"namespace ToyExt\nstructure S where\n  private mk ::\n  x : {ty}\nend ToyExt\n"
  privateCase t "Pair" "def usedS : Prop := ∀ a b : ToyExt.S, a = b"
    (pair "Unit") "a private toy constructor is pinned"
    (fun s => (entryLines s).any fun l => l.startsWith "ext ctor " && l.endsWith " cidx=0")
    [("changing a private toy field changes the lock", pair "Bool")]

  let kw (n : Nat) := s!"namespace ToyExt\ndef Kw : Nat := {n}\nend ToyExt\n"
  privateCase t "Kw" "private inductive W : Type
| mk : ToyExt.Kw = 1 → W
def usedW : Prop := Nonempty W"
    (kw 1) "a package constant behind an unlisted spec constructor is pinned"
    (fun s => (entryLines s).any (·.startsWith "ext def ToyExt.Kw "))
    [("bumping a package constant behind an unlisted spec constructor changes the lock", kw 2)]

  privateCase t "Hole" "private inductive WI
| mk : (default : ToyExt.Foo) = ToyExt.Foo.a → WI
def claimInst : Prop := Nonempty WI
private inductive WK
| mk : privKTerm = 1 → WK
def claimK : Prop := Nonempty WK"
    (hole "a" 1) "an unlisted package definition behind an unlisted spec constructor is pinned"
    (fun s => has s "WI.mk" && has s "WK.mk" && !has s "instInhabitedFoo" && !has s "privK")
    [("bumping a private instance behind an unlisted spec constructor changes the lock", hole "b" 1),
     ("bumping a private definition behind an unlisted spec constructor changes the lock", hole "a" 2)]

def run (ctx : Context) : CheckM Unit := do
  let root ← IO.FS.realPath ctx.root
  for rel in ["gate/MitosGate/Lock.lean", "gate/Main.lean"] do
    let text ← IO.FS.readFile (root / rel)
    expect s!"{rel}: lock never names loadExts or enableInitializersExecution"
      (!has text "loadExts" && !has text "enableInitializersExecution")
  IO.FS.withTempDir fun tmp => do
    let t ← setup root (← IO.FS.realPath tmp)
    definitions t
    colors t
    privateCases t

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.LockPackageReach
