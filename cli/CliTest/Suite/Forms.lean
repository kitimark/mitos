module

public import CliTest.Kit
public import Coverage.Forms

public section

/-!
# The compilers as judges of our list of forms

Go, TypeScript and Lean are asked which forms of code they know. If one knows a form that has no row in `eval/coverage/forms/`, somebody has to look at it: is
there a case, does no code follow from it, or has nobody looked yet?
-/

namespace CliTest.Suite
open Coverage

def forms : Suite where
  name := "Forms"
  run c := do
    let some repo := c.cli.parent | throw (.userError "cli/ has no parent")
    let folder : Folder := ⟨repo / "eval" / "coverage"⟩
    for l in listers do
      group l.language do
        let known ← folder.known l
        let rows ← folder.stands l.language
        expect "the compiler knows many" (known.length > 50) (toString known.length)
        expectEq "has no row" (unlisted known rows) []
        expectEq "names a case that is not there or does not have the form" (wrongCases known rows (← folder.names [])) []
    group "a form that is lost shows" do
      let known : List Known := [⟨"a", some ["go/x"]⟩, ⟨"b", none⟩, ⟨"c", none⟩]
      let rows : List (String × Stand) := [("a", .case "go/x"), ("b", .nothing "why"), ("c", .open_)]
      expectEq "none" (unlisted known rows, wrongCases known rows ["go/x"]) ([], [])
      expectEq "one without a row" (unlisted known (rows.drop 1)) ["a"]
      expectEq "a case that is not there" (wrongCases known rows ["go/y"]) [("a", "go/x")]
      expectEq "a case without the form" (wrongCases (⟨"a", some []⟩ :: known.drop 1) rows ["go/x"]) [("a", "go/x")]
      expectEq "a case that nobody can search" (wrongCases (⟨"a", none⟩ :: known.drop 1) rows ["go/x"]) []
      expectEq "one that this version does not know" (unlisted known (("d", .open_) :: rows)) []

end CliTest.Suite
