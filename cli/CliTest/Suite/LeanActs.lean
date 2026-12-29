module

public import CliTest.Suite.Grpc

public section

/-! When a name of a Lean project can act in a file that does not write it. Each file here has one command that Lean forgets. -/

namespace CliTest.Suite

private def kit : String := "import Lean
open Lean

namespace Acts

structure Foo where
  one : Nat
  two : Nat := 1
  deriving BEq

def made : Foo := ⟨1, 2⟩

@[ext] structure Pair where
  left : Nat
  right : Nat

def big (n : Nat) : Prop := n > 100

@[simp]
theorem big_two : big 200 := by unfold big; decide

@[simp] theorem big_made : big made.two = False := by simp [big, made]

@[simp] theorem min_seven (n : Nat) (h : n = 7) : min n 9 = 7 := by subst h; decide

class Shape (α : Type) where
  area : α → Nat

instance natShape : Shape Nat := ⟨fun n => n⟩

structure Mid where
  mid : Nat

instance natMid : Coe Nat Mid := ⟨Mid.mk⟩
instance midText : Coe Mid String := ⟨fun m => toString m.mid⟩

structure Odd where
  text : String

instance addOdd : HAdd String Nat Odd := ⟨fun s _ => ⟨s⟩⟩

theorem self (n : Nat) : n = n := rfl
def checked (n : Nat) (_h : n = n := by apply Acts.self) : Nat := n

def hiddenOne : Nat := 1
def writeIt : MacroM Syntax.Term := `(hiddenOne)
macro \"it!\" : term => writeIt

def noted : Nat := 7
scoped notation \"noted!\" => (noted + 0)

structure Far where
  distance : Nat
  deriving BEq

def farOne : Far := ⟨1⟩
scoped notation \"far!\" => (id farOne)

def slow (n : Nat) : Nat := go n
where go (n : Nat) : Nat := n

def fast (n : Nat) : Nat := n
@[csimp] theorem slow_fast : @slow = @fast := rfl

opaque gauge : Nat → Nat
axiom gauge_low (n : Nat) : gauge n ≤ 9
attribute [grind .] gauge_low

structure Sure where
  sureOf : Nat
  sure : sureOf = sureOf := by apply Acts.held

theorem held (n : Nat) : n = n := rfl

@[simp, local grind =] theorem big_four : big 400 = True := by simp [big]

def later : Nat := 8
def nested : Nat := 9
open Nat in attribute [odd_one] later
namespace More
  attribute [odd_one] nested
end More

def documented : Nat := 7
@[inherit_doc documented] scoped notation \"doc!\" => (id documented)

namespace Inside
  elab \"mark \" n:ident : command => do Elab.Command.elabCommand (← `(attribute [odd_one] $n))
  def markedInside : Nat := 11
  mark markedInside
  def markedBehind : Nat := 12
end Inside
open Inside in mark Inside.markedBehind

structure Value where
  size : Nat
  deriving BEq, ToExpr
elab \"value!\" : term => return toExpr (Value.mk 3)

@[export acts_real] def real (n : Nat) : Nat := n + 1

theorem heldBy (n : Nat) : n = n := rfl
section
variable (m : Nat) (h : m = m := by apply Acts.heldBy)
def viaVariable : Nat := (fun _ => m) h
end

@[odd_one] def marked : Nat := 5
@[to_additive (attr := odd_one)] def inner : Nat := 6
@[to_additive (attr:=odd_one)] def close : Nat := 6

elab \"#keep \" n:ident : command => do Elab.Command.elabCommand (← `(attribute [odd_one] $n))
def keptOne : Nat := 10
#keep keptOne

end Acts
"

private def marks : String := "import Lean
open Lean
syntax (name := odd_one) \"odd_one\" : attr
syntax (name := to_additive) \"to_additive\" \" (\" &\"attr\" \" := \" ident \")\" : attr
initialize registerBuiltinAttribute { name := `odd_one, descr := \"\", add := fun _ _ _ => pure () }
initialize registerBuiltinAttribute { name := `to_additive, descr := \"\", add := fun _ _ _ => pure () }
"

/-- A file with one command, and the names that can act there without being written. -/
private def commands : List (String × String × List String) := [
  ("Equal", "#guard Acts.made == Acts.made", ["Acts.instBEqFoo"]),
  ("Update", "example : Nat := { Acts.made with one := 3 }.one", ["Acts.Foo.two"]),
  ("Simp", "example : Acts.big 200 := by simp", ["Acts.big_two"]),
  ("Library", "example : min 7 9 = 7 := by simp", ["Acts.min_seven"]),
  ("Class", "#guard Acts.Shape.area 3 == 3", ["Acts.natShape"]),
  ("Between", "example (n : Nat) : String := n", ["Acts.natMid", "Acts.midText"]),
  ("Output", "example := \"a\" + (1 : Nat)", ["Acts.addOdd"]),
  ("Default", "#guard Acts.checked 3 == 3", ["Acts.self"]),
  ("Quoted", "#guard it! == 1", ["Acts.hiddenOne"]),
  ("Notation", "open Acts in\n#guard noted! == 7", ["Acts.noted"]),
  ("Through", "open Acts in\n#guard far! == far!", ["Acts.instBEqFar"]),
  ("Value", "#guard value! == value!", ["Acts.instBEqValue"]),
  ("Variable", "example := Acts.viaVariable 3", ["Acts.heldBy"]),
  ("Compiled", "#guard Acts.slow 3 == 3", ["Acts.slow_fast"]),
  ("Field", "example : Acts.Sure := { sureOf := 3 }", ["Acts.held"]),
  ("Partly", "example : Acts.big 400 := by simp", ["Acts.big_four"]),
  ("Lint", "#grind_lint inspect Acts.gauge_low", ["Acts.gauge_low"]),
  ("Local", "@[local simp] theorem near : Acts.big 300 := by unfold Acts.big; decide\nexample : Acts.big 300 := by simp", ["near"])]

/-- Names that act only where something of theirs is. Before, each file with a command opened the answers about them. -/
private def still : List String := ["Acts.instBEqFoo", "Acts.Foo.two", "Acts.Foo.mk", "Acts.Pair.ext", "Acts.big_two", "Acts.natShape", "Acts.slow.go",
  "Acts.slow_fast", "Acts.gauge_low", "Acts.self", "Acts.held", "Acts.big_four", "near"]

/-- Names that could act in each file, as far as the reader can tell. -/
private def always : List String := ["Acts.min_seven", "Acts.midText", "Acts.natMid", "Acts.addOdd", "Acts.hiddenOne", "Acts.noted", "Acts.marked", "Acts.inner", "Acts.close", "Acts.later", "Acts.nested", "Acts.keptOne", "Acts.documented", "Acts.Inside.markedInside",
  "Acts.Inside.markedBehind", "Acts.real"]

def leanActs : Suite where
  name := "LeanActs"
  run c := do
    let p ← c.project "acts" ([("lean-toolchain", ← IO.FS.readFile (c.cli / "lean-toolchain")), (".gitignore", ".lake/\nlake-manifest.json\n"), ("mitos.toml", "use = [\"lean\"]\n"),
      ("lakefile.toml", "name = \"acts\"\ndefaultTargets = [\"Acts\"]\n[[lean_lib]]\nname = \"Acts\"\nglobs = [\"Acts.+\"]\n"),
      ("Acts/Marks.lean", marks), ("Acts/Kit.lean", "import Acts.Marks\n" ++ kit),
      -- It imports each of the others.
      ("Acts/Plain.lean", "import Acts.Kit\nimport Acts.Local\n\n#guard 1 + 1 == 2\n\nexample : 3 < 4 := by decide\n"),
      ("notes/Bare.lean", "import Acts.Kit\n#guard Acts.made.one == 1\n"), ("notes/First.lean", "import Acts.Kit\ndef start := Acts.made\n"),
      ("notes/Second.lean", "import notes.First\nexample : Acts.big start.two = False := by simp [start]\n"), ("notes/None.lean", "import Acts.Kit\nimport Acts.Local\n#guard 1 + 1 == 2\n")] ++
      commands.map fun (f, text, _) => (s!"Acts/{f}.lean", s!"import Acts.Kit\n\n{text}\n"))
    discard <| must p.dir "lake" #["build"]
    let opens (n : String) : CheckM (List String) := do
      let r ← p.run ["ask", n, "--back", "--json"]
      texts (← IO.ofExcept (Lean.Json.parse r.out)) "open_because"
    p.case "a name that can act in a file without being written there" do
      for (f, _, names) in commands do for n in names do
        expect s!"{n} in {f}" ((← opens n).any (·.startsWith s!"Acts/{f}.lean has an example or a command"))
    p.case "a name that cannot act where nothing of it is" do
      for n in still do
        let why ← opens n
        expectEq s!"{n} in a built file" (why.filter (has · "Acts/Plain.lean")) []
        expectEq s!"{n} in a file that is not built" (why.filter (has · "notes/None.lean")) []
      for n in ["Acts.big_two", "Acts.natShape", "Acts.Pair.ext"] do
        expectEq s!"{n} next to another type" ((← opens n).filter fun w => has w "Acts/Equal.lean" || has w "notes/Bare.lean") []
      -- Lean registers each constructor for `grind`, and this command tries all of them.
      expectEq "what opens the last one" ((← opens "Acts.Pair.ext").map (·.startsWith "Acts/Lint.lean")) [true]
      p.write "Acts/Lint.lean" "import Acts.Kit\n"
      discard <| must p.dir "lake" #["build"]
      (← p.run ["ask", "Acts.Pair.ext", "--back"]).says ["COMPLETE"]
    p.case "a doubt counts as a use" do
      for n in always do
        let why ← opens n
        for f in ["Acts/Plain.lean has an example or a command", "notes/None.lean is not built"] do expect s!"{n}: {f}" (why.any (·.startsWith f))
    p.case "a file that is not built also has what another one writes that it imports" do
      -- Only `First` has `made`, and only `Second` has `big`. The theorem needs both.
      let why ← opens "Acts.big_made"
      expectEq "the one that has both" (why.filter (·.startsWith "notes/")) ["notes/Second.lean is not built"]
    p.case "one package keeps a name for its own file, and another one does not" do
      for (d, how) in [("one", "local simp"), ("two", "simp")] do
        p.write s!"{d}/lakefile.toml" s!"name = \"{d}\"\ndefaultTargets = [\"K\"]\n[[lean_lib]]\nname = \"K\"\nglobs = [\"K.+\"]\n"
        p.write s!"{d}/K/A.lean" s!"def far (n : Nat) : Prop := n > 100\n@[{how}] theorem far_two : far 200 := by unfold far; decide\n"
      p.write "two/K/B.lean" "import K.A\nexample : far 200 := by simp\n"
      for d in ["one", "two"] do discard <| must (p.dir / d) "lake" #["build"]
      expect "the one for all" ((← opens "two/K/A.lean/far_two").any (·.startsWith "two/K/B.lean has an example"))
    p.case "an instance that Lean may ask for before its type is known" do
      p.write "Acts/Order.lean" ("namespace Order\nstructure Foo where\n  one : Nat\nclass Conv (α β : Type) where\n  conv : α → β\nclass Base (α : Type) where\n  base : α → Nat\n" ++
        "class Both (α : Type) where\n  both : α → Nat\ninstance natConv : Conv Nat Foo := ⟨Foo.mk⟩\ninstance fooBase : Base Foo := ⟨Foo.one⟩\n" ++
        "set_option synthInstance.checkSynthOrder false in\ninstance mid {α β : Type} [Conv α β] [Base β] : Both α := ⟨fun a => Base.base (Conv.conv a : β)⟩\nend Order\n")
      p.write "Acts/Ask.lean" "import Acts.Order\n#guard Order.Both.both 3 == 3\n"
      discard <| must p.dir "lake" #["build"]
      for n in ["Order.natConv", "Order.fooBase"] do expect n ((← opens n).any (·.startsWith "Acts/Ask.lean has an example"))
    p.case "a name that Lean made, and that has a short name by `export`" do
      p.write "Acts/Short.lean" "structure Wide where\n  one : Nat\n  two : Nat\nexport Wide.mk (injEq)\n"
      p.write "notes/Short.lean" "import Acts.Short\nexample := @injEq\n"
      discard <| must p.dir "lake" #["build"]
      expect "Wide" ((← opens "Wide").contains "notes/Short.lean is not built")
    p.case "a file that is not built gets to a type through what it writes" do
      for n in ["Acts.instBEqFoo", "Acts.Foo.two"] do expect n ((← opens n).contains "notes/Bare.lean is not built")

end CliTest.Suite
