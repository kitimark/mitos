module

public import CliTest.Kit
-- The proof about what this suite tries out. Nothing else builds it.
import Cli.Proofs.MayUse

public section

/-! `mitos checks` after a build: the files that use what changed come first, and no check is left out. -/

namespace CliTest.Suite

private def toml := "[[check]]\nrun = \"lake --dir pkg build\"\nwhen = \"every pull request\"\n" ++
  String.join (["Use", "Far", "Top"].map fun m => s!"\n[[check]]\nrun = \"./{m}.sh\"\nwhen = \"every pull request\"\nbuilds = [\"pkg/Toy/{m}.lean\"]\n")

private def files : List (String × String) := [
  (".gitignore", ".lake/\nlake-manifest.json\n"), ("mitos.toml", toml),
  ("pkg/lakefile.toml", "name = \"toy\"\ndefaultTargets = [\"Toy\"]\n[[lean_lib]]\nname = \"Toy\"\nglobs = [\"Toy.+\"]\n"),
  ("pkg/Toy/Base.lean", "def two : Nat := 2\n\ndef alone : Nat := 7\n\ntheorem small : two < 3 := by\n  decide\n"),
  -- `small` is in a proof here, so what it says is all that the next file sees.
  ("pkg/Toy/Use.lean", "import Toy.Base\n\ntheorem less : two < 4 := Nat.lt_succ_of_lt small\n"),
  ("pkg/Toy/Far.lean", "import Toy.Base\n\ndef far : Nat := 1\n"),
  ("pkg/Toy/Top.lean", "import Toy.Use\n\ntheorem top : True := (fun _ => trivial) less\n")]

private def base := "pkg/Toy/Base.lean"

/-- The files that use the change, by the checks that compile them. `none` if nothing is known. -/
private def using_ (p : Project) (args : List String := []) : CheckM (Option (List String)) := do
  let j ← p.answer 0 ("checks" :: args)
  -- Whatever is known of the uses, each check stays in the answer.
  expectEq "each check is there" (← items j "checks").length 4
  if (← key j "uses_not_known_because") != .null then return none
  let all ← (← items j "checks").mapM fun c => return (← texts c "uses") ++ (← texts c "may_use")
  return some (all.flatten.eraseDups.map fun f => (f.splitOn "/").getLast!).mergeSort

/-- A coercion in a file of its own. Who takes it names only its types, and Lean leaves no trace of it. -/
private def coercion : List (String × String) := [
  (".gitignore", ".lake/\nlake-manifest.json\n"),
  ("mitos.toml", String.join (["Take", "Plain", "Far"].map fun m => s!"[[check]]\nrun = \"lake build A.{m}\"\nwhen = \"every pull request\"\n")),
  ("lakefile.toml", "name = \"a\"\ndefaultTargets = [\"A\"]\n[[lean_lib]]\nname = \"A\"\nglobs = [\"A.+\"]\n"),
  ("A/Mid.lean", "structure Mid where\n  mid : Nat\n"), ("A/Coe.lean", "import A.Mid\ninstance natMid : Coe Nat Mid := ⟨Mid.mk⟩\n"),
  ("A/Take.lean", "import A.Coe\ndef take (n : Nat) : Mid := by exact (n : Mid)\n"), ("A/Plain.lean", "import A.Coe\ndef plain (n : Nat) : List Mid := [n]\n"), ("A/Far.lean", "import A.Coe\ndef far : Nat := 1\n")]

def uses : Suite where
  name := "Uses"
  run c := do
    let p ← c.project "uses" (("lean-toolchain", ← IO.FS.readFile (c.cli / "lean-toolchain")) :: files)
    let build : IO Unit := discard <| must (p.dir / "pkg") "lake" #["build"]
    p.case "nothing is built" do
      expectEq "uses" (← using_ p [base]) none
      (← p.run ["checks", base]).says ["COMPLETE", "Who uses what changed is not known, so this follows imports alone: "]
    build
    p.case "before an edit, all of the file counts" do
      expectEq "uses" (← using_ p [base]) (some ["Top.lean", "Use.lean"])
    p.case "an edit that is not built yet" do
      p.edit base "Nat := 7" "Nat := 8"
      expectEq "uses" (← using_ p) (some [])
      (← p.run ["checks"]).says ["none was found to use it. Run them last:\n[to run] ./Far.sh\n[to run] ./Use.sh\n[to run] ./Top.sh", "compiles or reads pkg/Toy/Base.lean"]
    p.case "an edit that is built" do
      p.edit base "def two" "\n\ndef two"; p.edit base "Nat := 7" "Nat := 8"; build
      expectEq "uses" (← using_ p) (some [])
    p.case "after a build of another text the lines are those of the commit, and nobody uses this one" do
      p.edit base "Nat := 7" "Nat := 9"
      expectEq "uses" (← using_ p) (some [])
    build
    p.case "a use through what a theorem says" do
      p.edit base "two : Nat := 2" "two : Nat := 1 + 1"
      expectEq "uses" (← using_ p) (some ["Top.lean", "Use.lean"])
      let r ← p.run ["checks"]
      r.says ["2 of them use what changed.\n", "\n  pkg/Toy/Use.lean:3  theorem less", "\n  pkg/Toy/Top.lean:3  theorem top : True := (fun _ => trivial) less\n", "look first at pkg/Toy/Use.lean", "Run them last:\n[to run] ./Far.sh"]
    p.case "a use in a proof goes no further" do
      p.edit base "  decide" "  exact Nat.lt_succ_self 2"
      expectEq "uses" (← using_ p) (some ["Use.lean"])
    p.case "a new theorem that nobody names" do
      p.append base "\ntheorem new : two = 2 := rfl\n"
      expectEq "uses" (← using_ p) (some [])
    p.case "what acts without being named counts for the whole file" do
      p.append base "\n@[simp] theorem new : two = 2 := rfl\n"
      expectEq "an attribute" (← using_ p) (some ["Top.lean", "Use.lean"])
      p.edit base "@[simp] theorem new : two = 2 := rfl" "open Nat"
      expectEq "a command" (← using_ p) (some ["Top.lean", "Use.lean"])
    p.case "a name that is gone counts for the whole file" do
      p.edit base "alone" "other"
      expectEq "before the build" (← using_ p) (some ["Top.lean", "Use.lean"])
      build
      expectEq "after the build" (← using_ p) (some ["Top.lean", "Use.lean"])
    build
    p.case "a file that was edited may use it" do
      p.edit base "Nat := 7" "Nat := 8"; p.append "pkg/Toy/Far.lean" "\ndef now : Nat := alone\n"
      expectEq "uses" (← using_ p [base]) (some ["Far.lean"])
    let q ← c.project "coercion" (("lean-toolchain", ← IO.FS.readFile (c.cli / "lean-toolchain")) :: coercion)
    discard <| must q.dir "lake" #["build"]
    q.case "a use without a trace, which the reader knows only as a group" do
      q.edit "A/Coe.lean" "⟨Mid.mk⟩" "⟨fun n => ⟨n + 0⟩⟩"
      let j ← q.answer 0 ["checks"]
      expectEq "may use it" (← (← items j "checks").mapM (texts · "may_use")).flatten ["A/Take.lean"]
      expectEq "uses it" (← (← items j "checks").mapM (texts · "uses")).flatten ["A/Plain.lean"]
    p.case "a changed file that is not built" do
      p.write "pkg/Toy/New.lean" "import Toy.Base\n"; p.write "pkg/Toy/Newer.lean" "import Toy.New\n"
      p.edit base "Nat := 7" "Nat := 8"
      expectEq "only who imports it may use it" (← using_ p [base, "pkg/Toy/New.lean"]) (some ["Newer.lean"])
    let w ← c.project "where" [("lean-toolchain", ← IO.FS.readFile (c.cli / "lean-toolchain")), ("lakefile.toml", "name = \"w\"\ndefaultTargets = [\"W\"]\n[[lean_lib]]\nname = \"W\"\nglobs = [\"W.+\"]\n"),
      (".gitignore", ".lake/\nlake-manifest.json\n"),
      ("mitos.toml", "[[check]]\nrun = \"lake build\"\nwhen = \"every push\"\n"),
      ("W/Loop.lean", "def loop (n : Nat) : Nat := go n + 1\n  where\n  go : Nat → Nat\n    | 0 => 7\n    | n + 1 => go n\ndef loop.apart : Nat := 1\n"),
      ("W/Spec.lean", "import W.Loop\ntheorem go_zero : loop.go 0 = loop.go 0 := rfl\n"), ("W/Act.lean", "instance : Add String := ⟨fun a _ => a⟩\ndef doubled : String := \"a\" + \"b\"\n"), ("W/Hid.lean", "private def twin : Nat := 3\ndef shower : Nat := twin\n"), ("W/Open.lean", "def twin : Nat := 4\n"), ("W/Deep.lean", "def deep : Nat := 3\n"), ("W/Around.lean", "import W.Deep\ndef around : Nat := go\n  where\n  go :=\n    deep\n"), ("W/Turn.lean", "partial def turn (n : Nat) : Nat := go n\n  where\n  go (n : Nat) : Nat := if n = 0 then 0 else\n    turn (n - 1)\nstructure Plain where\n  one : Nat\n"), ("W/Caller.lean", "import W.Loop\ndef caller : Nat := loop 3\n"), ("W/Apart.lean", "import W.Loop\ndef far : Nat := loop.apart\n")]
    discard <| must w.dir "lake" #["build"]
    let using_ : CheckM (List String) := do
      return (← (← items (← w.answer 0 ["checks"]) "checks").mapM fun c => return (← texts c "uses") ++ (← texts c "may_use")).flatten.mergeSort
    w.case "a function after `where` that uses the one around it" do
      expectEq "turn" ((← items (← w.answer 0 ["uses", "turn", "--use", "lean"]) "itself").length) 1
      expectEq "Plain" ((← items (← w.answer 0 ["uses", "Plain", "--use", "lean"]) "itself").length) 0
    w.case "a place means the declaration there, also if another file has the name" do
      (← w.run ["uses", "W/Hid.lean:1", "--use", "lean"]).says ["(W/Hid.lean:1), who uses it: 1 user", "shower  W/Hid.lean:2"]
      (← w.run ["ask", "W/Hid.lean:1", "--back", "--use", "lean"]).says ["(W/Hid.lean:1), what reaches it: 1 declaration"]
      (← w.run ["uses", "W/Open.lean:1", "--use", "lean"]).says ["(W/Open.lean:1), who uses it: nobody"]
    w.case "who leads to a function after `where` alone is said apart" do
      (← w.run ["ask", "loop", "--back", "--use", "lean"]).says ["Its `go` is used apart from it too, by 1 more: go_zero (`mitos ask loop.go --back`)"]
      (← w.run ["ask", "turn", "--back", "--use", "lean"]).silent "apart from it"
    w.case "a place means an instance without a name" do
      (← w.run ["ask", "W/Act.lean:1", "--back", "--use", "lean"]).says ["(W/Act.lean:1), what reaches it: 1 declaration", "doubled"]
    w.case "a use in a function after `where` says so" do
      (← w.run ["uses", "deep", "--use", "lean"]).says ["  around  W/Around.lean:5  in its go   deep"]
    w.case "an edit in a function after `where`, which a theorem speaks of" do
      w.edit "W/Loop.lean" "| 0 => 7" "| 0 => 8"
      expectEq "uses" (← using_) ["W/Caller.lean", "W/Spec.lean"]
      discard <| must w.dir "lake" #["build"]
      expectEq "after a build" (← using_) ["W/Caller.lean", "W/Spec.lean"]

end CliTest.Suite
