module

public import CliTest.Kit
public import Cli.Case.Words

public section

/-!
A made-up case that shows a wrong answer. `testdata/case/<id>.txt` has ten of them. Each showed a real bug in the release `cli-622027e60fff`, and the ten were
drawn at random from the 57 that were known, so the check has to let such cases through.
-/

namespace CliTest.Suite
open Cli.Case

/-- One file with this line, and why it is refused. -/
private def line (l : String) (path : String := "a.go") : List String := (refused (fun _ => false) [⟨path, [l]⟩]).map (·.text)

def madeUpCase : Suite where
  name := "Case"
  run c := do
    group "ten cases of real bugs" do
      let dir := c.cli / "CliTest" / "testdata" / "case"
      let found := (← dir.readDir).toList
      expectEq "all are there" found.length 10
      for e in found do
        let text ← IO.FS.readFile e.path
        let some fs := parse text | expect e.fileName false "it is no case"
        expectEq s!"{e.fileName} is accepted" ((refused (fun _ => false) fs).map (·.text)) []
        expectEq s!"{e.fileName} stays the same" (render fs) text
    group "what comes from private code" do
      for (l, w) in [("func PaymentGateway() {}", "PaymentGateway"), ("// from billing", "from billing"), ("f(\"acme/v4\")", "acme"),
          ("x := 184467", "184467"), ("a@corp.net", "corp"), ("f_acme()", "f_acme"), ("f12()", "f12"), ("ab", "ab"), ("acme", "acme")] do
        expect s!"refuses {l}" (!(line l).isEmpty) w
      expectEq "names the word and its place" (line "  acme.f(g)") ["a.go:1 has the word acme"]
      expectEq "a path" (line "f()" "acme/a.go") ["the path acme/a.go has the word acme"]
      expect "a refusal cannot move the cursor" ((line "f" "\x1b[2Ja.go").all fun s => !s.contains '\x1b') ""
      expectEq "a letter of another alphabet" (line "аcme").length 2
      expectEq "made up" (line "func f1(x T) { g.H(\"b/c\", 42) }") []
    group "paths" do
      for p in ["../a.go", "/a.go", "a/../../b", ".git/a", ".GIT/a", "a//b", ""] do
        expect s!"refuses {p}" ((refused (fun _ => false) [⟨p, []⟩]).contains (.path p)) ""
    group "size" do
      let big (files lines width : Nat) := refused (fun _ => false) (List.replicate files ⟨"a", List.replicate lines ("".pushn ' ' width)⟩)
      expectEq "the largest" (big 12 9 160) []
      expectEq "files" (big 13 1 1) [.size]; expectEq "lines" (big 1 120 1) [.size]; expectEq "a line" (big 1 1 161) [.size]

end CliTest.Suite
