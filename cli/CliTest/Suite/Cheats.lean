module

public import CliTest.Suite.Acme

public section

/-! Attempts to get a wrong extension, or one without a proof, past `mitos ask`. -/

set_option autoImplicit false

namespace CliTest.Suite

private def ext := "tools/acme/Extension.lean"
private def ask := ["ask", "POST /checkout"]

def cheats : Suite where
  name := "Cheats"
  run c := do
    let p ← c.acme
    p.case "the example is accepted before it is changed" do discard <| p.answer 0 ask
    p.case "a reader that turns a link round" do
      p.edit ext "some (r, c) => ([⟨\"runs\", r, c, ⟨f.path, n⟩⟩], [])" "some (r, c) => ([⟨\"runs\", c, r, ⟨f.path, n⟩⟩], [])"
      let r ← p.run ["ask", "web.Refund"]; r.code? 1; r.says ["does not compile"]
    p.case "a proof that is not there" do
      p.editTo ext "  sound := by\n" "  complete := by\n" "  sound := by sorry\n"
      let r ← p.run ask; r.code? 1; r.says ["its proof rests on sorryAx"]
    p.case "an axiom of its own" do
      p.edit ext "def extension : Proved where" "axiom trust (p : Prop) : p\n\ndef extension : Proved where"
      p.editTo ext "  sound := by\n" "  complete := by\n" "  sound := fun _ _ _ => trust _\n"
      let r ← p.run ask; r.code? 1; r.says ["its proof rests on trust"]
    p.case "no proof is said to be none" do
      p.edit ext "def extension : Proved where" "def proved : Proved where"
      p.edit ext "def main := extension.main" "def extension : Extension := proved.toExtension\ndef main := extension.main"
      let given ← texts (← p.answer 0 ask) "given"
      expect "not proved" (given.contains "acme (not proved)") s!"{given}"
    p.case "a line that is no route" do
      p.append "edge/shop.routes" "POST /pay\n"; openFor (← p.answer 3 ask) "edge/shop.routes:3 has a line that is no route: POST /pay"
    p.case "an extension that finds new code" do
      p.edit ext "newCode := false" "newCode := true"; openFor (← p.answer 3 ask) "nobody read `uses` in acme"
    p.case "a relation without a wire" do
      p.edit "mitos.toml" "follow = \"handles\"" "follow = \"hears\""
      let r ← p.run ask; r.code? 1; r.says ["reports `handles`, which no wire follows"]
    p.case "build output that is not ignored" do
      p.remove ".gitignore"
      let r ← p.run ask; r.code? 1; r.says ["add `.lake/` to .gitignore"]

end CliTest.Suite
