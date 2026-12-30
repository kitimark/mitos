module

public import CliTest.Kit

public section

/-! `mitos run` leaves out a build only if another check says all that it says. Each change here breaks a build, so a run that
left out the wrong one would say `PASSED`. -/

namespace CliTest.Suite

private def files (toolchain : String) : List (String × String) := [
  (".gitignore", ".lake/\nlake-manifest.json\n"), ("a/lean-toolchain", toolchain), ("b/lean-toolchain", toolchain), ("mitos.toml", ""),
  ("a/lakefile.toml", "name = \"a\"\ndefaultTargets = [\"A\"]\nlintDriver = \"l\"\n[[lean_lib]]\nname = \"A\"\n[[lean_exe]]\nname = \"l\"\nroot = \"Lint\"\n"),
  ("a/A/Base.lean", "def a := 1\n"), ("a/A.lean", "import A.Base\n"), ("a/Lint.lean", "def main : IO Unit := pure ()\n"),
  ("b/lakefile.toml", "name = \"b\"\n[[require]]\nname = \"a\"\npath = \"../a\"\n"), ("t.sh", "exit 1\n")]

def one (toolchain : String) : List (String × String) := [(".gitignore", ".lake/\nlake-manifest.json\n.claude/\n"), ("lean-toolchain", toolchain), ("A.lean", "def a := 1\n"),
  ("M.lean", "def main : IO UInt32 := return 0\n"), ("T.lean", "import A\n#check a\n")]

private def table (p : Project) (rows : List String) : IO Unit :=
  p.write "mitos.toml" ("skip = [\"mitos.toml\"]\n" ++ String.join (rows.map fun r => s!"[[check]]\nrun = \"{r}\"\nwhen = \"often\"\n"))

/-- A package with a library `A`, which is a default target, and a program `m`. -/
def small (root : String) (more : String := "") : String :=
  s!"name = \"p\"\ndefaultTargets = [\"A\"]\n{more}[[lean_lib]]\nname = \"A\"\n[[lean_lib]]\nname = \"L\"\nroots = [\"M\"]\n[[lean_exe]]\nname = \"m\"\nroot = \"{root}\"\n"

/-- What CI runs is red after the change, so `mitos` has to name it, also with the draft that `mitos setup` made. -/
def red (p : Project) (name : String) (lakefile : String) (steps : List String) (change : Project → IO Unit) (which : String) : CheckM Unit :=
  p.case name do
    p.write "lakefile.toml" lakefile
    p.write ".github/workflows/ci.yml" ("jobs:\n  t:\n    steps:\n" ++ String.join (steps.map (s!"      - run: {·}\n")))
    discard <| must p.dir "bash" #["-c", "find . -name '*.sh' -not -path './.lake/*' -exec chmod +x {} +; if [ -d ci ]; then chmod -R +x ci; fi"]
    if ← (p.dir / "mitos.toml").pathExists then p.remove "mitos.toml"
    discard <| p.run ["setup"]; p.edit "mitos.toml" "draft = true" "# draft = true"
    p.commit
    for s in steps do discard <| must p.dir "bash" #["-c", s]
    change p
    expect s!"{which} is red" ((← exec p.dir "bash" #["-c", which]).code != 0)
    let r ← p.run ["run"]; r.code? 1; r.says [s!"[FAILED] {which}"]

private def programs (p : Project) : CheckM Unit := do
  let ends (n : String) (p : Project) := p.write "M.lean" s!"def main : IO UInt32 := return {n}\n"
  red p "lake exec is another name for lake exe" (small "M") ["lake build", "lake exec m"] (ends "1") "lake exec m"
  red p "lake lint starts its driver" (small "M" "lintDriver = \"m\"\n") ["lake build A m", "lake lint"] (ends "1") "lake lint"
  -- The library has the same file. It compiles, and only the linker sees that nothing has this symbol.
  red p "a program is linked, and a library with the same file is not" (small "M") ["lake build L", "lake build m"] (·.write "M.lean" "@[extern \"no_such\"] opaque f : Nat → Nat\ndef main : IO Unit := IO.println (f 1)\n") "lake build m"
  red p "lake lean compiles one file" (small "M") ["lake build", "lake lean T.lean"] (·.write "T.lean" "def t : Nat := \"x\"\n") "lake lean T.lean"
  red p "lake env lean compiles one file" (small "M") ["lake build", "lake env lean T.lean"] (·.write "T.lean" "def t : Nat := \"x\"\n") "lake env lean T.lean"
  red p "lake query builds" (small "M") ["lake query L"] (·.write "M.lean" "def b : Nat := \"x\"\n") "lake query L"
  red p "a library with a facet of its own" ((small "M").replace "name = \"A\"\n" "name = \"A\"\ndefaultFacets = [\"static\"]\n") ["lake build +A", "lake build"]
    (·.write "A.lean" "def a : Nat := \"x\"\n") "lake build"

def standsIn : Suite where
  name := "StandsIn"
  run c := do
    programs (← c.project "one" (one (← IO.FS.readFile (c.cli / "lean-toolchain"))))
    let p ← c.project "repo" (files (← IO.FS.readFile (c.cli / "lean-toolchain")))
    let build := "lake --dir a build"
    for row in ["lake --dir a lint", "lake --dir a check-test", s!"{build} A || true", s!"{build} A | cat"] do
      p.case s!"{row} is no build that passed" do
        p.write "a/A/Base.lean" "def a : Nat := \"x\"\n"; table p [row, build]
        let r ← p.run ["run"]; r.code? 1; r.says [s!"[FAILED] {build}  ("]
    for more in ["; bash t.sh", " $(bash t.sh)"] do
      p.case s!"a row with `{more}` is more than a build" do
        p.write "a/A/Base.lean" "def a := 2\n"; table p [build, s!"{build} A{more}"]
        let r ← p.run ["checks"]; r.says [s!"[to run] {build} A{more}\n"]; r.silent "Left out"
    p.case "a changed lakefile that only one of two builds reads" do
      p.append "b/lakefile.toml" "[[require]]\nname = \"z\"\npath = \"../z\"\n"; p.write "a/A/Base.lean" "def a := 2\n"
      table p [s!"{build} --wfail", "lake --dir b build A"]
      let r ← p.run ["run"]; r.code? 1; r.says [s!"[passed] {build} --wfail", "[FAILED] lake --dir b build A"]

end CliTest.Suite
