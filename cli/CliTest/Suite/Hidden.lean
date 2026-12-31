module

public import CliTest.Kit
public import Coverage.Project

public section

/-!
# A use that nobody wrote the name for

`mitos uses` says `missing: none` if each direct use is listed or cannot be there. That rests on a sentence about the language: a direct use has the word in its text, but
for a few forms. Nobody proves such a sentence, so here each of these forms hides a use of `target`. The answer has to list it, or to say that one can be missing.
The cases `ts/hidden-…` of `eval/coverage/` have the forms of TypeScript, and running them shows that `start` gets to `target`. Those of Go stand here, because the module
that hides the use needs a package that is not there, so nobody can run it.
-/

namespace CliTest.Suite
open Coverage

/-- A package with something to use, and next to it a module that Go does not load. `imports` and `body` are what this one has. -/
private def unloaded (body : String) (imports : String := "\"m/a\"") : List (String × String) := [
  ("mitos.toml", "use = [\"grpc\"]\n"), ("go.mod", "module m\n\ngo 1.24\n"),
  ("a/a.go", "package a

type T struct{ F int }

func (T) Target() {}

type I interface{ Target() }

func Start(i I) { i.Target() }

type E struct{ T }

func Fn() {}

func init() {}

func hidden() {}
"),
  ("sub/go.mod", "module sub\n\ngo 1.24\n\nrequire (\n\tm v0.0.0\n\texample.invalid/gone v1.0.0\n)\n\nreplace m => ../\n"),
  ("sub/s.go", s!"package main\n\nimport (\n\t_ \"example.invalid/gone\"\n\t{imports}\n)\n\n{body}\n\nfunc main() \{}\n")]

/-- The name that is asked for, and the files. -/
private def inGo : List (String × String × List (String × String)) := [
  ("a plain call", "a.Fn", unloaded "func x() { a.Fn() }"),
  ("a dot import", "a.Fn", unloaded "func x() { Fn() }" ". \"m/a\""),
  ("a method of an embedded type", "a.T.Target", unloaded "type U struct{ a.T }\n\nfunc x() { a.Start(U{}) }"),
  ("a method of a type in an embedded type", "a.T.Target", unloaded "type U struct{ *a.E }\n\nfunc x() { a.Start(U{}) }"),
  ("a method of a type with a new name", "a.T.Target", unloaded "type U = a.E\n\nfunc x() { a.Start(U{}) }"),
  ("a field without its name", "a.T.F", unloaded "func x() { _ = a.T{1} }"),
  ("a method by a computed name", "a.T.Target", unloaded "func x() { reflect.ValueOf(a.T{}).MethodByName(\"Tar\" + \"get\").Call(nil) }" "\"m/a\"\n\t\"reflect\""),
  ("a link to a name", "a.hidden", unloaded "//go:linkname y m/a.hidden\nfunc y()" "_ \"m/a\"\n\t_ \"unsafe\""),
  ("what runs before main", "a.init", unloaded "func x() {}" "_ \"m/a\""),
  ("a file with an error", "a.T.Target", unloaded "type U struct{ a.T }\n\nfunc x() { a.Start(U{} }")]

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
    let go ← inGo.zipIdx.mapM fun ((name, target, files), i) => do return { name, target, start := none, project := ← c.project s!"go-{i}" files : Asked }
    expect "has the cases" (ts.length > 30) (toString ts.length)
    -- Each one reads a project of its own, so four of them go side by side.
    let parts := (List.range 4).map fun i => (ts ++ go).zipIdx.filterMap fun (a, k) => if k % 4 == i then some a else none
    let tasks ← parts.mapM fun as => IO.asTask (prio := .dedicated) (as.mapM fun a => return (a.name, ← a.wrong))
    for t in tasks do for (name, wrong) in ← IO.ofExcept t.get do expect name wrong.isNone (wrong.getD "")
    group "a module that does not load and has no word of it" do
      for (name, target, body) in [("function", "a.Fn", "func x() { _ = a.T{} }"), ("method", "a.T.Target", "func x() { _ = a.T{} }")] do
        let j ← (← c.project s!"apart-{name}" (unloaded body)).answer 0 ["uses", target]
        expectEq s!"{name}: nothing is missing" (← text (← key j "missing") "word") "none"

end CliTest.Suite
