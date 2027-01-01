module

public import CliTest.Suite.Grpc

public section

/-! What an elaborator or a macro of the project computes with. The compiled declaration has only what it gave back. -/

namespace CliTest.Suite

private def syntaxes : String := "import Lean
open Lean Elab
def size : Nat := 3
elab \"sizeText\" : term => return mkStrLit (toString size)
def width : Nat := 3
macro \"widthText\" : term => return Syntax.mkStrLit (toString width)
macro \"wrapped\" : term => `(sizeText)
def depth : Nat := 3
syntax withPosition(\"deep\" (\"er\")?) : tactic
elab_rules : tactic | `(tactic| deep) => do if depth == 3 then Tactic.evalTactic (← `(tactic| rfl))
def count : Nat := 3
elab \"make \" n:ident : command => do Command.elabCommand (← `(def $n : Nat := $(quote count)))
@[term_parser] def hand := leading_parser \"byHand\"
def height : Nat := 3
@[term_elab hand] def elabHand : Term.TermElab := fun _ _ => return mkNatLit height
def plainly : Nat := 3
structure Has where
  plain : Nat
notation \"plain\" => plainly
def goal : Nat := 3
def looked : Nat := 3
elab \"valueOf\" s:str : term => do
  let some v := (← getConstInfo (.mkSimple s.getString)).value? | throwError \"no value\"
  return v
initialize kept : SimplePersistentEnvExtension Name Name ← registerSimplePersistentEnvExtension {
  addEntryFn := fun _ n => n, addImportedFn := fun es => es.foldl (fun s e => e.foldl (fun _ n => n) s) .anonymous }
elab \"keep \" x:ident : command => Command.liftCoreM do
  let n ← realizeGlobalConstNoOverload x
  modifyEnv (kept.addEntry · n)
elab \"recalled\" : term => return mkStrLit (toString (kept.getState (← getEnv)))
register_option loudly : Bool := { defValue := false }
class Made (α : Type) where
  made : Nat
def maker : Nat := 2
initialize registerDerivingHandler ``Made fun ns => do
  for n in ns do Command.elabCommand (← `(instance : Made $(mkIdent n) := ⟨$(quote maker)⟩))
  return true
macro \"shown\" : tactic => `(tactic| show _ = goal)
"

private def uses : String := "import K.Syntax
def text : String := sizeText
theorem text_eq : text = \"3\" := rfl
def textWide : String := widthText
def textWrapped : String := wrapped
theorem deepest : 1 = 1 := by
  -- behind a comment
  deep
make made
def handed : Nat := byHand
def noted : Nat := plain
theorem behind (n : Nat) (h : n = 3) : n = 3 := by shown; exact h
def field (h : Has) : Nat := h.plain
/-- It says sizeText in a comment. -/
def apart (mysizeText : Nat) : Nat := mysizeText
"

/-- What an attribute of Lean ties to a syntax, and what it makes run for everything. -/
private def stages : String := "import Lean
open Lean Elab Term Quotation Meta Sym.Simp
syntax (name := q) \"q!\" ident : term
elab_rules : term | `(q! $_) => return mkNatLit 1
@[quot_precheck q] def checked : Precheck := fun _ => pure ()
opaque sealed : Nat → Nat
axiom sealed_eq : sealed 3 = 7
cbv_simproc cbvSealed (sealed 3) := fun _ => return .step (mkNatLit 7) (mkConst ``sealed_eq)
"

def leanRan : Suite where
  name := "LeanRan"
  run c := do
    let p ← c.project "ran" [("lean-toolchain", ← IO.FS.readFile (c.cli / "lean-toolchain")), (".gitignore", ".lake/\nlake-manifest.json\n"),
      ("mitos.toml", "use = [\"lean\"]\n"), ("lakefile.toml", "name = \"k\"\ndefaultTargets = [\"K\"]\n[[lean_lib]]\nname = \"K\"\nglobs = [\"K.+\"]\n"),
      ("K/Syntax.lean", syntaxes), ("K/Use.lean", uses), ("K/Stages.lean", stages),
      ("K/Staged.lean", "import K.Stages\nopen Lean\ndef quoted : MacroM Term := ``(q! x)\ntheorem byCbv : sealed 3 = 7 := by cbv\ntheorem bySimp (n : Nat) : n + 0 = n := by simp\n"),
      ("K/Kept.lean", "import K.Syntax\ndef noticed : Nat := 1\nkeep noticed\n"),
      ("K/Last.lean", "import K.Kept\ndef found : Nat := valueOf \"looked\"\ndef remembers : String := recalled\ndef free : Nat := 1\n" ++
        "structure Two where\n  n : Nat\nderiving Made\nset_option loudly true in\ndef first : Nat := 1\ndef second : Nat := 2\nset_option loudly true\ndef third : Nat := 3\n")]
    discard <| must p.dir "lake" #["build"]
    for (name, value, user) in [("an elaborator of a term", "size", "text"), ("a theorem about what it gave back", "size", "text_eq"), ("a macro that computes", "width", "textWide"),
        ("a macro that writes the syntax of an elaborator", "size", "textWrapped"), ("a tactic with a part that is optional", "depth", "deepest"),
        ("a command", "count", "made"), ("a parser that is written by hand", "height", "handed")] do
      p.case name do
        expectEq "forward" (← text (← p.answer 0 ["ask", user, "--to", value]) "leads") "yes"
        reaches (← p.answer 0 ["ask", value, "--back"]) s!"declaration:{user}"
    p.case "the only deriving handler of a class" do
      expectEq "forward" (← text (← p.answer 0 ["ask", "instMadeTwo", "--to", "maker"]) "leads") "yes"
      reaches (← p.answer 0 ["ask", "maker", "--back"]) "declaration:instMadeTwo"
    p.case "a name in a text, and an extension" do
      for (user, name, why) in [("found", "looked", "which name that looked up"), ("remembers", "noticed", "noticed is registered in kept")] do
        openFor (← p.answer 3 ["ask", user, "--to", name]) why
        openFor (← p.answer 3 ["ask", name, "--back"]) (if user == "remembers" then why else s!"{user} can")
      discard <| p.answer 0 ["ask", "free"]
    p.case "what an attribute of Lean ties to a syntax or to a stage" do
      reaches (← p.answer 0 ["ask", "quoted"]) "declaration:checked"
      openFor (← p.answer 3 ["ask", "byCbv", "--to", "cbvSealed"]) "cbvSealed is a simproc"
      discard <| p.answer 0 ["ask", "bySimp"]
    p.case "an option of the project" do
      reaches (← p.answer 0 ["ask", "first"]) "declaration:loudly"
      discard <| p.answer 0 ["ask", "second"]
      openFor (← p.answer 3 ["ask", "third"]) "sets the option loudly above it"
    p.case "a syntax of the project, and what its macro writes" do
      let j ← p.answer 0 ["ask", "behind"]
      reaches j "declaration:tacticShown"; reaches j "declaration:goal"
      reaches (← p.answer 0 ["ask", "noted"]) "declaration:termPlain"
      let r ← p.run ["uses", "termPlain"]
      r.says [" noted"]; r.silent "field"
    p.case "a notation, and a word that only looks like the syntax" do
      reaches (← p.answer 0 ["ask", "noted"]) "declaration:plainly"
      discard <| p.answer 0 ["ask", "apart"]
      for n in ["noted", "apart"] do noReach (← p.answer 0 ["ask", "size", "--back"]) s!"declaration:{n}"
    p.case "a class with two deriving handlers" do
      p.write "K/Second.lean" "import K.Syntax\nopen Lean Elab\ndef nameOf (n : Name) : Name := n\ninitialize registerDerivingHandler (nameOf ``Made) fun _ => return false\n"
      p.write "K/Third.lean" "import K.Second\nstructure Three where\n  n : Nat\nderiving Made\n"
      discard <| must p.dir "lake" #["build"]
      openFor (← p.answer 3 ["ask", "instMadeThree", "--to", "maker"]) "a deriving handler"
    -- A symbol is the only name that both languages have, and it is no name of a declaration.
    let yes (p : Project) (a b : String) : CheckM Unit := do expectEq s!"{a} to {b}" (← text (← p.answer 0 ["ask", a, "--to", b]) "leads") "yes"
    (← c.project "lean-c" [("lean-toolchain", ← IO.FS.readFile (c.cli / "lean-toolchain")), (".gitignore", ".lake/\nlake-manifest.json\n"), ("mitos.toml", "use = [\"lean\", \"c\"]\n"),
      ("lakefile.toml", "name = \"k\"\ndefaultTargets = [\"L\"]\n[[lean_lib]]\nname = \"L\"\n"),
      ("L.lean", "@[export l_back] def target (n : UInt32) : UInt32 := n + 1\n@[extern \"l_go\"] opaque start (n : UInt32) : UInt32\ndef caller (n : UInt32) : UInt32 := start n\n"),
      ("a.c", "unsigned l_back(unsigned);\nunsigned l_go(unsigned n) { return l_back(n); }\n")]) |> fun p => p.case "from Lean to C and back" do
      discard <| must p.dir "lake" #["build"]
      for a in ["start", "caller", "l_go"] do yes p a "target"
    (← c.project "go-c" [("mitos.toml", "use = [\"grpc\", \"c\"]\n"), ("go.mod", "module x\n\ngo 1.21\n"), ("a.c", "int back(void);\nint run(void) { return back(); }\n"),
      ("main.go", "package main\n\n// int run(void);\nimport \"C\"\n\n//export back\nfunc back() C.int { return inner() }\n\nfunc inner() C.int { return 3 }\n\nfunc main() { C.run() }\n")]) |> fun p =>
      p.case "from C to Go" do yes p "run" "inner"

end CliTest.Suite
