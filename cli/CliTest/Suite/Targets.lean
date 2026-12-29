module

public import CliTest.Kit

public section

/-! Each form of a target in `lake help build`, with Lake as the second tool: a check is named for a changed file exactly if
Lake compiles that file. -/

namespace CliTest.Suite

private def files (toolchain : String) : List (String × String) := [
  (".gitignore", ".lake/\nlake-manifest.json\n"), ("a/lean-toolchain", toolchain), ("b/lean-toolchain", toolchain), ("mitos.toml", ""),
  ("a/lakefile.toml", "name = \"a\"\ndefaultTargets = [\"A\"]\n[[lean_lib]]\nname = \"A\"\n[[lean_lib]]\nname = \"Other\"\n"),
  ("a/A/Base.lean", "def a := 1\n"), ("a/A.lean", "import A.Base\n"), ("a/Other.lean", "def o := 1\n"),
  -- The name of the `require` is not the one of the package.
  ("b/lakefile.toml", "name = \"b\"\ndefaultTargets = [\"B\"]\n[[require]]\nname = \"aa\"\npath = \"../a\"\n[[lean_lib]]\nname = \"B\"\n"),
  ("b/B.lean", "def b := 1\n")]

/-- The forms, each in the folder where it runs. -/
private def forms : List (String × String) := [
  ("b", "A"), ("b", "A.Base"), ("b", "+A.Base"), ("b", "aa"), ("b", "@aa"), ("b", "aa/A"), ("b", "@aa/A"), ("b", "@aa/+A.Base"), ("b", "+A.Base:olean"),
  ("b", "@/B"), ("b", "@b"), ("b", "Other"), ("b", "aa/Other"), ("a", "A/Base.lean"), ("a", "@a/Other"), ("a", "@/A")]

def targets : Suite where
  name := "Targets"
  run c := do
    let p ← c.project "repo" (files (← IO.FS.readFile (c.cli / "lean-toolchain")))
    for (dir, form) in forms do
      let row := s!"cd {dir} && lake build {form}"
      p.case row do
        p.write "mitos.toml" s!"[[check]]\nrun = \"{row}\"\n"
        let j ← p.answer 0 ["checks", "a/A/Base.lean"]
        if ← (p.dir / "a/.lake").pathExists then IO.FS.removeDirAll (p.dir / "a/.lake")
        let r ← exec p.dir "bash" #["-c", row]
        r.code? 0 "Lake knows the form"
        let compiled ← (p.dir / "a/.lake/build/lib/lean/A/Base.olean").pathExists
        expect "named exactly if Lake compiles it" ((← items j "checks").length == if compiled then 1 else 0) s!"compiled: {compiled}\n{j.pretty}"
    p.case "a target that nothing defines" do
      p.write "mitos.toml" "[[check]]\nrun = \"lake --dir b build @gone/A\"\n"
      openFor (← p.answer 3 ["checks", "a/A/Base.lean"]) "names @gone/A, which no lakefile defines"

end CliTest.Suite
