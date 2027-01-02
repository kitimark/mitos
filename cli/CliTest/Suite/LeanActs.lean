module

public import CliTest.Suite.Grpc
-- The proofs about what this suite tries out. Nothing else builds them.
import Cli.Registered.NeedsProofs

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

def turned (n : Nat) : Nat := n + 1
def turnedToo (n : Nat) : Nat := n + 1
theorem turned_eq (n : Nat) : turned n = turnedToo n := rfl
attribute [grind norm] turned_eq
@[simp, grind norm] theorem turned_both (n : Nat) : turned (n + 0) = turnedToo n := rfl

def hidA : Nat := 7
def pad1 : Nat := 1 macro \"hid1!\" : term => `((id hidA : Nat))
def pad2 : Nat := 1 notation \"hid2!\" => (id hidA)
def hidB : String := \"b\"
macro \"hid3!\" x:term : term => `(s!\"{$x})\" ++ hidB)
def pad3 : Nat := 1
  attribute [odd_one] pad3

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
private def always : List String := ["Acts.min_seven", "Acts.midText", "Acts.natMid", "Acts.addOdd"]

/-- Names that no file here can use without writing something that it does not have: an attribute that keeps nothing in the compiled file, a syntax that the file does not have,
and a theorem for `grind` about a function that the file does not get to. -/
private def never : List String := ["Acts.hiddenOne", "Acts.noted", "Acts.marked", "Acts.inner", "Acts.close", "Acts.later", "Acts.nested", "Acts.keptOne", "Acts.turned_eq",
  "Acts.turned_both", "Acts.hidA", "Acts.hidB", "Acts.pad3", "Acts.documented", "Acts.Inside.markedInside", "Acts.Inside.markedBehind", "Acts.real"]

def leanActs : Suite where
  name := "LeanActs"
  run c := do
    let p ← c.project "acts" ([("lean-toolchain", ← IO.FS.readFile (c.cli / "lean-toolchain")), (".gitignore", ".lake/\nlake-manifest.json\n"), ("mitos.toml", "use = [\"lean\"]\n"),
      ("lakefile.toml", "name = \"acts\"\ndefaultTargets = [\"Acts\"]\n[[lean_lib]]\nname = \"Acts\"\nglobs = [\"Acts.+\"]\n"),
      ("Acts/Marks.lean", marks), ("Acts/Kit.lean", "import Acts.Marks\n" ++ kit),
      -- It imports each of the others.
      ("Acts/Plain.lean", "import Acts.Kit\nimport Acts.Local\n\n#guard 1 + 1 == 2\n\nexample : 3 < 4 := by decide\n"),
      ("notes/Bare.lean", "import Acts.Kit\n#guard Acts.made.one == 1\n"), ("Acts/Quiet.lean", "def quietly : Nat := 1\n"), ("notes/First.lean", "import Acts.Kit\ndef start := Acts.made\n"),
      ("notes/Second.lean", "import notes.First\nexample : Acts.big start.two = False := by simp [start]\n"), ("notes/None.lean", "import Acts.Kit\nimport Acts.Local\n#guard 1 + 1 == 2\n")] ++
      commands.map fun (f, text, _) => (s!"Acts/{f}.lean", s!"import Acts.Kit\n\n{text}\n"))
    discard <| must p.dir "lake" #["build"]
    let opens (n : String) : CheckM (List String) := do
      let r ← p.run ["ask", n, "--back", "--json"]
      if r.out == "" then throw (.userError r.show)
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
      (← p.run ["ask", "Acts.Pair.ext", "--back"]).whole
    p.case "a doubt counts as a use" do
      for n in always do
        let why ← opens n
        for f in ["Acts/Plain.lean has an example or a command", "notes/None.lean is not built"] do expect s!"{n}: {f}" (why.any (·.startsWith f))
    p.case "a name that nothing in the file leads to" do
      for n in never do
        let why ← opens n
        for f in ["Acts/Plain.lean has an example or a command", "notes/None.lean is not built"] do expect s!"{n}: {f}" (!why.any (·.startsWith f))
    p.case "a file that is not built also has what another one writes that it imports" do
      -- Only `First` has `made`, and only `Second` has `big`. The theorem needs both.
      let why ← opens "Acts.big_made"
      expectEq "the one that has both" (why.filter (·.startsWith "notes/")) ["notes/Second.lean is not built"]
    p.case "code behind a text that looks like a comment" do
      p.write "notes/Flag.lean" "import Acts.Kit\ndef line (v : Bool) := s!\"{if v then \"--verbose\" else \"\"} {Acts.pad1}\"\n"
      p.write "notes/Open.lean" "import Acts.Kit\ndef line (v : Bool) := s!\"{if v then \"/-\" else \"\"}\"\ndef next := Acts.pad2\n"
      p.write "notes/Plain.lean" "import Acts.Kit\nexample (v : Bool) : MetaM Unit := throwError \"{if v then \"--x\" else \"\"} {Acts.hidB}\"\n"
      p.write "notes/Said.lean" "import Acts.Kit\n-- \"{pad3}\" and pad3\ndef said := \"a\" -- pad3\n"
      for (n, f) in [("Acts.pad1", "Flag"), ("Acts.pad2", "Open"), ("Acts.hidB", "Plain")] do
        expect s!"{n} in {f}" ((← opens n).contains s!"notes/{f}.lean is not built")
      -- A comment stays a comment.
      p.write "notes/Said.lean" "import Acts.Quiet\n-- \"{x}\" and quietly\ndef said := \"a\" -- quietly\n"
      discard <| must p.dir "lake" #["build"]
      expectEq "a comment" (← opens "quietly") []
    p.case "a bracket that is only a letter" do
      p.write "notes/Letter.lean" ("import Acts.Quiet\ndef opener : String := s!\"{'{'}\"\ndef prime' := 1\ndef second := prime'\ndef b : String := \"/-\"\n" ++
        "def tab := s!\"{'\\t'}{'\\u{7b}'}\"\ndef d : String := \"/-\"\ndef c := quietly\n")
      expectEq "what stands behind it" (← opens "quietly") ["notes/Letter.lean is not built"]
    p.case "a folder that needs a sign around it" do
      p.write "my-notes/First.lean" "import Acts.Quiet\n"
      p.write "notes/Signed.lean" "import «my-notes».First\n#guard quietly == 1\n"
      expectEq "through it" (← opens "quietly") ["notes/Signed.lean is not built"]
      p.append ".gitignore" "my-notes/\n"
      expectEq "also if Git ignores it" (← opens "quietly") ["notes/Signed.lean is not built"]
    p.case "an import through a file that Git ignores" do
      p.append ".gitignore" "made/\n"
      p.write "made/Step.lean" "import Acts.Quiet\n"
      p.write "made/Else.lean" "import Acts.Quiet\n#guard quietly == 1\n"
      p.write "notes/Far.lean" "import made.Step\n#guard quietly == 1\n"
      -- Nothing imports `made/Else.lean`.
      expectEq "what opens it" (← opens "quietly") ["notes/Far.lean is not built"]
      p.write "made/Step.lean" "\n"
      expectEq "without the import" (← opens "quietly") []
      p.remove "notes/Far.lean"
    p.case "a tactic that tries each theorem" do
      for t in ["exact?", "apply?", "simp +suggestions"] do
        p.write "notes/Search.lean" s!"import Acts.Quiet\nexample : 1 = 1 := by {t}\n"
        expect t ((← opens "quietly").contains "notes/Search.lean is not built")
      p.remove "notes/Search.lean"
      p.write "Acts/Search.lean" "import Acts.Quiet\ntheorem lonely (a b : Nat) (h : a = b + 1) : b + 1 = a := h.symm\nexample (a b : Nat) (h : a = b + 1) : b + 1 = a := by exact?\n"
      discard <| must p.dir "lake" #["build"]
      expect "in a built file" ((← opens "quietly").any (·.startsWith "Acts/Search.lean has an example"))
      p.remove "Acts/Search.lean"
    p.case "a syntax that looks through all declarations, in a pattern and in what a macro makes" do
      p.write "Acts/Scan.lean" ("import Lean\nimport Acts.Quiet\nopen Lean Elab Command\nsyntax (name := scanCmd) \"scan_all \" term : command\n" ++
        "@[command_elab scanCmd] def elabScan : CommandElab\n  | `(scan_all $_) => do\n    let n := (← getEnv).constants.fold (fun k _ _ => k + 1) 0\n    if n == 0 then throwError \"none\"\n  | _ => throwUnsupportedSyntax\n")
      discard <| must p.dir "lake" #["build"]
      expectEq "who only asks for the syntax" (← opens "quietly") []
      p.write "Acts/Scan2.lean" "import Acts.Scan\nopen Lean Elab Command\ndef scanned (t : TSyntax `term) : CommandElabM (TSyntax `command) := `(scan_all $t)\n"
      discard <| must p.dir "lake" #["build"]
      expect "who makes it" ((← opens "quietly").any (·.startsWith "scanned can run an elaborator"))
      for f in ["Acts/Scan.lean", "Acts/Scan2.lean"] do p.remove f
    p.case "a command that looks through all declarations" do
      p.write "Acts/Look.lean" ("import Lean\nopen Lean Elab Command\nsyntax (name := countCmd) \"#count_all\" : command\n" ++
        "def countAll : CommandElabM Nat := return (← getEnv).constants.fold (fun k _ _ => k + 1) 0\n@[command_elab countCmd] def elabCount : CommandElab := fun _ => do logInfo m!\"{← countAll}\"\n")
      p.write "Acts/Looked.lean" "import Acts.Look\nimport Acts.Quiet\n#count_all\n"
      discard <| must p.dir "lake" #["build"]
      expectEq "who looks" (← opens "quietly") ["Acts/Looked.lean has a command that looks through all declarations"]
      p.write "Acts/Looked.lean" "import Acts.Look\nimport Acts.Quiet\nopen Lean Elab Command in\nrun_cmd logInfo m!\"{← countAll}\"\n"
      discard <| must p.dir "lake" #["build"]
      expectEq "a function that looks" (← opens "quietly") ["Acts/Looked.lean has a command that looks through all declarations"]
      p.write "Acts/Looked.lean" "import Acts.Look\nimport Acts.Quiet\n"
      discard <| must p.dir "lake" #["build"]
      expectEq "and only the command" (← opens "quietly") []
      for f in ["Acts/Look.lean", "Acts/Looked.lean"] do p.remove f
    p.case "a command that is not at the margin" do
      p.write "Acts/Place.lean" "structure Spot where\n  at_ : Nat\ninstance spotAdd : Add Spot := ⟨fun a _ => a⟩\n"
      for (what, text) in [("below a section", "noncomputable section\n  variable (x : Spot) (h : x + x = x)\nend\n"), ("behind a section", "section variable (x : Spot) (h : x + x = x)\nend\n"),
          ("behind an open", "open Lean run_meta do let _ := fun (x : Spot) => x + x\n"), ("below an open", "open Lean\n  variable (x : Spot) (h : x + x = x)\n"),
          ("behind a universe", "universe u variable (x : Spot) (h : x + x = x)\n"), ("behind an attribute", "attribute [simp] Nat.add_comm variable (x : Spot) (h : x + x = x)\n")] do
        p.write "Acts/Placed.lean" ("import Lean\nimport Acts.Place\n" ++ text)
        discard <| must p.dir "lake" #["build"]
        expect what ((← opens "spotAdd").any (·.startsWith "Acts/Placed.lean has an example"))
      p.write "Acts/Placed.lean" "import Lean\nimport Acts.Place\nopen Lean\nnoncomputable section\n  def one (x : Spot) := x + x\nend\n"
      discard <| must p.dir "lake" #["build"]
      expectEq "nothing but a declaration" (← opens "spotAdd") []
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
