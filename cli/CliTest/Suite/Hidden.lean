module

public import CliTest.Kit
public import Coverage.Project

public section

/-!
# A use that nobody wrote the name for

`mitos uses` says `missing: none` if each direct use is listed or cannot be there. That rests on a sentence about the language: a direct use has the word in its text, but
for a few forms. Nobody proves such a sentence, so here each of these forms hides a use of `target`. The answer has to list it, or to say that one can be missing.
The cases `ts/hidden-…` of `eval/coverage/` have the forms of TypeScript, and running them shows that `start` gets to `target`.
-/

namespace CliTest.Suite
open Coverage

private structure Asked where
  name : String
  target : String
  start : Option String
  project : Project

/-- What is wrong with the answer, or nothing. -/
private def Asked.wrong (a : Asked) : IO (Option String) := do
  let r ← a.project.run ["uses", a.target, "--json", "--all"]
  let .ok j := Lean.Json.parse r.out | return some r.show
  let users ← (← items j "uses").mapM (text · "name")
  if a.start.any fun s => users.any fun u => u == s!"a.{s}" || u.startsWith s!"a.{s}." then return none
  return if (← text (← key j "missing") "word") == "none" then some s!"it says that no use is missing\n{r.show}" else none

def hidden : Suite where
  name := "Hidden"
  run c := do
    let some repo := c.cli.parent | throw (.userError "cli/ has no parent")
    let folder : Folder := ⟨repo / "eval" / "coverage"⟩
    let cases ← (← folder.names []).filter (·.startsWith "ts/hidden-") |>.mapM fun n => do return (n, ← IO.ofExcept (← folder.load n))
    let ts ← cases.mapM fun (n, k) => do
      let p ← c.project (n.replace "/" "-") (k.files.map fun f => (f.path, "\n".intercalate f.lines))
      return { name := n, target := k.target, start := some k.start, project := p : Asked }
    expect "has the cases" (ts.length > 30) (toString ts.length)
    -- Each one reads a project of its own, so four of them go side by side.
    let parts := (List.range 4).map fun i => ts.zipIdx.filterMap fun (a, k) => if k % 4 == i then some a else none
    let tasks ← parts.mapM fun as => IO.asTask (prio := .dedicated) (as.mapM fun a => return (a.name, ← a.wrong))
    for t in tasks do for (name, wrong) in ← IO.ofExcept t.get do expect name wrong.isNone (wrong.getD "")

end CliTest.Suite
