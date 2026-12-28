module

public import CliTest.Suite.Acme

public section

/-! Extensions with a real proof that run something else than what they proved. Each one is refused, with the reason. -/

set_option autoImplicit false

namespace CliTest.Suite

private def ext := "tools/acme/Extension.lean"
private def ask := ["ask", "POST /checkout"]

/-- It leaves every line out, and the proved `ofLine` does not. -/
private def quietly := "def quietly (_ : File) (_ : String) (_ : Nat) : List Fact × List Gap := ([], [])\n\n"

def swaps : Suite where
  name := "Swaps"
  run c := do
    let p ← c.acme
    let refused (why : String) : CheckM Unit := do
      let r ← p.run ask; r.code? 1; r.says ["it says that it is proved, and ", why]
    p.case "other code in the place of the proved one" do
      p.edit ext "def ofLine (f" (quietly ++ "@[implemented_by quietly] def ofLine (f"); refused "ofLine runs quietly in its place (implemented_by)"
    p.case "other code, in another file" do
      p.write "tools/acme/Helper.lean" "module\n\npublic def quiet (_ : String) : Bool := true\n
@[implemented_by quiet] public def empty (l : String) : Bool := l == \"\"\n"
      p.append "tools/acme/lakefile.toml" "\n[[lean_lib]]\nname = \"Helper\"\n"
      p.edit ext "public import Mitos.Extension\n" "public import Mitos.Extension\npublic import Helper\n"
      p.edit ext "newCode := false" "newCode := empty \"\""
      refused "empty runs quiet in its place"
    p.case "code that is not Lean" do
      p.edit ext "  newCode := false" "  newCode := other 0 1"
      p.edit ext "def extension : Proved where" "@[extern \"lean_nat_dec_eq\"] def other (_ _ : Nat) : Bool := false\n\ndef extension : Proved where"
      refused "other runs code that is not Lean (extern)"
    p.case "a theorem for the compiler, without a proof" do
      p.edit ext "def parts (i" (quietly ++ "@[csimp] theorem same : @ofLine = @quietly := by sorry\n\ndef parts (i"); refused "its proof rests on sorryAx"
    p.case "a proof by running the program" do
      p.edit ext "  newCode := false" "  newCode := (⟨false, by native_decide⟩ : { b : Bool // b = false }).1"; refused "its proof rests on "
    p.case "a program that does not run the extension" do
      p.edit ext "def main := extension.main" "def main (args : List String) : IO UInt32 := do\n  let c ← extension.main args\n  return c"
      refused "`main` is not `extension.main`"
    p.case "a program from another file" do
      p.write "tools/acme/Other.lean" (← p.read ext)
      p.edit "tools/acme/lakefile.toml" "root = \"Extension\"" "root = \"Other\""; refused "its program is not made from Extension.lean"
    p.case "a function that Lean cannot show to end is no cheat" do
      p.edit ext "  newCode := false" "  newCode := forever 0 && false"
      p.edit ext "def extension : Proved where" "partial def forever (n : Nat) : Bool := if n == 0 then true else forever (n + 1)\n\ndef extension : Proved where"
      discard <| p.answer 0 ask

end CliTest.Suite
