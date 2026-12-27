module

public import CliTest.Suite.Grpc

public section

/-! Which Lean declaration uses which, from the compiled files. Each file without a fresh build opens the answer. -/

set_option autoImplicit false

namespace CliTest.Suite

private def files : List (String × String) := [
  (".gitignore", ".lake/\nlake-manifest.json\n"),
  ("mitos.toml", "use = [\"lean\"]\n"),
  ("pkg/lakefile.toml", "name = \"toy\"\ndefaultTargets = [\"Toy\"]\n[[lean_lib]]\nname = \"Toy\"\nsrcDir = \"src\"\nglobs = [\"Toy.+\"]\n"),
  ("pkg/src/Toy/Base.lean", "module\n\npublic section\n\nnamespace Toy\n
@[expose] def two : Nat := 2\n
@[simp] theorem two_eq : two = 2 := rfl\n
@[simp] theorem odd (n : Nat) (h : n = 3) : n ≠ two := by subst h; decide\n
structure Box where\n  size : Nat\n  deriving Repr\n
theorem box_eta (b : Box) : Box.mk b.size = b := by cases b; rfl\n
private def hidden : Nat := 5\n
def shown : Nat := hidden\n
theorem sourced : 3 = 3 := rfl\n
@[expose] def alone : Nat := 7\n\nend Toy\n"),
  ("pkg/src/Toy/Use.lean", "module\n\npublic import Toy.Base\n\npublic section\n\nnamespace Toy\n
theorem by_tactic (n : Nat) (h : n = 3) : n ≠ two := by simp [-two_eq, h]\n
theorem by_rfl : two + 0 = 2 := by simp\n
theorem says (b : Box) : b.size ≤ b.size := Nat.le_refl _\n
theorem unfolds : two < 3 := by\n  simp only [sourced, two]\n  first | done | decide\n
def big : Nat := two * 2\n\nend Toy\n")]

/-- The relations of the links between two names. -/
private def ways (j : Lean.Json) (a b : String) : IO (List String) := do
  let hops ← (← items j "hops").filterM fun h => return (← text (← key h "from") "name") == a && (← text (← key h "to") "name") == b
  return (← hops.mapM (text · "rel")).mergeSort

def lean : Suite where
  name := "Lean"
  run c := do
    let p ← c.project "toy" (("lean-toolchain", ← IO.FS.readFile (c.cli / "lean-toolchain")) :: files)
    discard <| must (p.dir / "pkg") "lake" #["build"]
    p.case "a use by a tactic that the source does not name" do
      let j ← p.answer 0 ["ask", "Toy.odd", "--back"]
      reaches j "declaration:Toy.by_tactic"
      expectEq "by its proof" (← ways j "Toy.odd" "Toy.by_tactic") ["proves"]
      (← p.run ["ask", "Toy.odd", "--back"]).says ["COMPLETE, given lean", "Toy.by_tactic  pkg/src/Toy/Use.lean:9"]
    p.case "a use by a tactic that leaves no trace" do
      let j ← p.answer 3 ["ask", "Toy.two_eq", "--back"]
      noReach j "Toy.by_rfl"
      let why := "Toy.two_eq is a simp theorem that holds by rfl, and simp leaves no trace of it"
      openFor j why; openFor (← p.answer 3 ["ask", "Toy.by_rfl"]) why
      -- A definition has no proof that could use it.
      discard <| p.answer 0 ["ask", "Toy.big"]
    p.case "type, value, proof and source are told apart" do
      let j ← p.answer 3 ["ask", "Toy.two", "--back"]
      expectEq "what a theorem says" (← ways j "Toy.two" "Toy.two_eq") ["proves", "states"]
      expectEq "a value" (← ways j "Toy.two" "Toy.big") ["computes"]
      expectEq "only the source" (← ways (← p.answer 0 ["ask", "Toy.sourced", "--back"]) "Toy.sourced" "Toy.unfolds") ["names"]
    p.case "what Lean makes for a type is a part of it" do
      let j ← p.answer 0 ["ask", "Toy.Box", "--back"]
      reaches j "declaration:Toy.box_eta"; reaches j "declaration:Toy.instReprBox"
      for made in ["Toy.Box.casesOn", "Toy.Box.rec", "Toy.instReprBox.repr"] do noReach j made
    p.case "with the wiring of another language beside it" do
      discard <| p.answer 0 ["ask", "Toy.big", "--use", "grpc"]
    p.case "a private name" do
      let j ← p.answer 0 ["ask", "Toy.hidden", "--back"]
      reaches j "declaration:Toy.shown"
    p.case "nothing uses it" do
      (← p.run ["ask", "Toy.alone", "--back"]).says ["COMPLETE", "is reached by nothing"]
    p.case "a file that is not built" do
      p.write "cases/Late.lean" "import Toy.Base\nexample : Toy.alone = 7 := rfl\n"
      p.write "cases/Later.lean" "import cases.Late\n"
      p.write "cases/Other.lean" "import Init\ndef x := 1\n"
      let j ← p.answer 3 ["ask", "Toy.alone", "--back"]
      openFor j "cases/Late.lean is not built"; openFor j "cases/Later.lean is not built"
      let r ← p.run ["ask", "Toy.alone", "--back"]
      r.says ["is not built [1 more like this]"]
      expectEq "both are in the full answer" (((← p.run ["ask", "Toy.alone", "--back", "--all"]).out.splitOn "is not built").length) 3
      expectEq "one that imports nothing of it does not matter" ((← texts j "open_because").filter (has · "Other")) []
      -- What a built declaration uses does not depend on files that were not built.
      discard <| p.answer 0 ["ask", "Toy.big"]
    p.case "a file that changed" do
      p.append "pkg/src/Toy/Base.lean" "\n-- later\n"
      openFor (← p.answer 3 ["ask", "Toy.alone", "--back"]) "pkg/src/Toy/Base.lean changed since it was built"
      openFor (← p.answer 3 ["ask", "Toy.big"]) "pkg/src/Toy/Use.lean was built before pkg/src/Toy/Base.lean changed"
    p.case "an example keeps no name for what it uses" do
      p.append "pkg/src/Toy/Use.lean" "\nexample : Toy.alone = 7 := rfl\n"
      discard <| must (p.dir / "pkg") "lake" #["build"]
      let j ← p.answer 3 ["ask", "Toy.alone", "--back"]
      reaches j "declaration:pkg/src/Toy/Use.lean"
      openFor j "pkg/src/Toy/Use.lean has an example or a command"
    discard <| must (p.dir / "pkg") "lake" #["build"]
    p.case "with the index and without the compiled files" do
      let built := p.dir / "pkg/.lake/build/lib/lean/Toy"
      for e in ← built.readDir do
        if has e.fileName ".olean" then IO.FS.removeFile e.path
      let r ← p.run ["ask", "Toy.two", "--back"]
      r.code? 1; r.says ["nothing is named Toy.two", "pkg/src/Toy/Base.lean is not built"]

end CliTest.Suite
