module

public import CliTest.Suite.Acme

public section

/-! Attempts to get a wrong extension, or one without a proof, past `mitos ask`. -/

namespace CliTest.Suite

private def ext := "tools/acme/Extension.lean"
private def ask := ["ask", "POST /checkout"]

/-- Mathlib as a requirement of the extension itself, at the revision of this checkout and from its folder. -/
private def withMathlib (p : Project) (cli : String) : IO Unit := do
  let packages := s!"{cli}/../core/.lake/packages"
  let core ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile s!"{cli}/../core/lake-manifest.json"))
  let all ← items core "packages"
  let some mathlib ← all.findM? fun x => return (← text x "name") == "mathlib" | throw (.userError "core has no mathlib")
  let file := "tools/acme/lakefile.toml"
  p.edit file "name = \"acme\"\n" s!"name = \"acme\"\npackagesDir = \"{packages}\"\n"
  p.edit file "[[lean_exe]]" s!"[[require]]\nname = \"mathlib\"\ngit = \"{← text mathlib "url"}\"\nrev = \"{← text mathlib "inputRev"}\"\n\n[[lean_exe]]"
  let own : Lean.Json := .mkObj [("type", "path"), ("scope", ""), ("name", "«mitos-cli»"), ("dir", cli), ("inherited", false),
    ("copy", false), ("configFile", "lakefile.toml"), ("manifestFile", "lake-manifest.json")]
  let j := (core.setObjVal! "name" "acme").setObjVal! "packagesDir" packages
  p.write "tools/acme/lake-manifest.json" (j.setObjVal! "packages" (.arr (own :: all).toArray)).pretty

def cheats : Suite where
  name := "Cheats"
  run c := do
    let p ← c.acme
    p.case "the example is accepted before it is changed" do discard <| p.answer 0 ask
    p.case "a proof can use Mathlib" do
      withMathlib p (← IO.FS.realPath c.cli).toString
      p.edit ext "public import Mitos.Extension\n" "public import Mitos.Extension\nimport Mathlib.Tactic.Tauto\n"
      p.edit ext "exact .publishes c _ _ hc ‹_› ‹_›" "have := Means.publishes c _ _ hc ‹_› ‹_›; tauto"
      let given ← texts (← p.answer 0 ask) "given"
      expect "proved" (given.contains "acme (proved)") s!"{given}"
    p.case "a reader that turns a link round" do
      p.edit ext "some (r, c) => ([⟨\"runs\", r, c, s!\"{f.path}:{n}\"⟩], [])" "some (r, c) => ([⟨\"runs\", c, r, s!\"{f.path}:{n}\"⟩], [])"
      let r ← p.run ["ask", "web.Refund"]; r.code? 1; r.says ["does not compile"]
    p.case "a proof that is not there" do
      p.editTo ext "  sound := by\n" "  complete := by\n" "  sound := by sorry\n"
      let r ← p.run ask; r.code? 1; r.says ["its proof rests on sorryAx"]
    p.case "an axiom of its own" do
      p.edit ext "def extension : Proved where" "axiom trust (p : Prop) : p\n\ndef extension : Proved where"
      p.editTo ext "  sound := by\n" "  complete := by\n" "  sound := fun _ _ _ => trust _\n"
      let r ← p.run ask; r.code? 1; r.says ["its proof rests on trust"]
    p.case "another Mitos, which does not print the holes" do
      let some home := (← IO.FS.realPath c.cli).toString.dropSuffix? "/cli" | throw (.userError "the checkout has no folder cli")
      for f in (← must home.copy "git" #["ls-files", "cli/Mitos"]).splitOn "\n" do
        if f != "" then p.write s!"tools/fork/{(f.drop 4).copy}" (← IO.FS.readFile s!"{home}/{f}")
      p.write "tools/fork/lean-toolchain" (← IO.FS.readFile (c.cli / "lean-toolchain"))
      p.write "tools/fork/lakefile.toml" "name = \"mitos-cli\"\nrequiresModuleSystem = true\n[leanOptions]\nautoImplicit = false\n[[lean_lib]]\nname = \"Mitos\"\nglobs = [\"Mitos.+\"]\n"
      p.edit "tools/acme/lakefile.toml" s!"path = \"{home}/cli\"" "path = \"../fork\""
      -- The same text in another folder is the same Mitos.
      discard <| p.answer 0 ask
      p.edit "tools/fork/Mitos/Extension.lean" "  p.holes.map (fun h =>" "  ([] : List Hole).map (fun h =>"
      let r ← p.run ["ask", "web.Refund"]; r.code? 3; r.says ["its Mitos is not the one of this program: Mitos.Extension"]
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
