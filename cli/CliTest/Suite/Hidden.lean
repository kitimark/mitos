module

public import CliTest.Kit
public import Coverage.Project

public section

/-!
# A use that nobody wrote the name for

`mitos uses` lists what a type checker resolves. A use can also be made without the name, or of a value whose type does not say what it is. Nobody can list all these forms, so for
TypeScript the answer never says a plain `missing: none`. Here each of the forms that are known hides a use of `target`. The answer has to list it, or to name the place.
The cases `ts/hidden-…` of `eval/coverage/` have the forms of TypeScript, and running them shows that `start` gets to `target`.
-/

namespace CliTest.Suite
open Coverage

private structure Asked where
  name : String
  target : String
  start : String
  project : Project

/-- What is wrong with the answer, or nothing. In TypeScript the use is listed, or the answer names a place in `a.ts`, where `start` is. -/
private def Asked.wrong (a : Asked) : IO (Option String) := do
  let r ← a.project.run ["uses", a.target, "--json", "--all"]
  let .ok j := Lean.Json.parse r.out | return some r.show
  let users ← (← items j "uses").mapM (text · "name")
  let missing ← key j "missing"
  let kinds := (← items missing "opens") ++ (← items missing "unless")
  let places := (← kinds.mapM (texts · "reasons")).flatten
  let word ← text missing "word"
  if word != "resolved" then return some s!"it says {word}\n{r.show}"
  let listed := users.any fun u => u == s!"a.{a.start}" || u.startsWith s!"a.{a.start}."
  return if listed || places.any (·.startsWith "a.") then none else some s!"the use is not listed, and neither is its place\n{r.show}"

def hidden : Suite where
  name := "Hidden"
  run c := do
    let some repo := c.cli.parent | throw (.userError "cli/ has no parent")
    let folder : Folder := ⟨repo / "eval" / "coverage"⟩
    let cases ← (← folder.names []).filter (·.startsWith "ts/hidden-") |>.mapM fun n => do return (n, ← IO.ofExcept (← folder.load n))
    let ts ← cases.mapM fun (n, k) => do
      let p ← c.project (n.replace "/" "-") (k.files.map fun f => (f.path, "\n".intercalate f.lines))
      return { name := n, target := k.target, start := k.start, project := p : Asked }
    expect "has the cases" (ts.length > 30) (toString ts.length)
    -- Each one reads a project of its own, so four of them go side by side.
    let parts := (List.range 4).map fun i => ts.zipIdx.filterMap fun (a, k) => if k % 4 == i then some a else none
    let tasks ← parts.mapM fun as => IO.asTask (prio := .dedicated) (as.mapM fun a => return (a.name, ← a.wrong))
    for t in tasks do for (name, wrong) in ← IO.ofExcept t.get do expect name wrong.isNone (wrong.getD "")

end CliTest.Suite
