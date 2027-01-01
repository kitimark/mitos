module

public import CliTest.Kit
public import Coverage.Project

public section

/-!
# A use that nobody wrote the name for

`mitos uses` lists what a type checker resolves. A use can also be made without the name, or of a value whose type does not say what it is. Nobody can list all these forms, so for
TypeScript the answer never says a plain `missing: none`. Here each of the forms that are known hides a use of `target`. The answer has to list it, or to name the place.
The cases `ts/hidden-…` of `eval/coverage/` have the forms of TypeScript, and running them shows that `start` gets to `target`. `mitos ask` is asked for each too, since it may not be surer. Those of Go stand here, because the module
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
  ("a package that is not there", "a.Fn", unloaded "func x() { gen.Run() }" "\"sub/gen\""),
  ("a function of a file that is not there", "a.Fn", unloaded "func x() { run() }" "_ \"m/a\""),
  ("a function of a missing file, in a module that loads", "a.Fn", (unloaded "").filter (!·.1.startsWith "sub/") ++ [("b/b.go", "package b\n\nimport \"m/a\"\n\nfunc x() { start() }\n\nvar _ = a.T{}\n")]),
  ("a test that needs a package that is not there", "a.Fn", (unloaded "").filter (!·.1.startsWith "sub/") ++
    [("b/b.go", "package b\n\nimport _ \"m/a\"\n"), ("b/b_test.go", "package b\n\nimport \"m/gen\"\n\nfunc x() { gen.Run() }\n")]),
  ("a file with an error", "a.T.Target", unloaded "type U struct{ a.T }\n\nfunc x() { a.Start(U{} }")]

/-- What code of Go does with a struct that has no name, so that it needs the fields of `a.T`. Each compiles. -/
private def fields : List (String × String) :=
  let two := "func two() (struct{ F int }, int) { return struct{ F int }{1}, 1 }\n\n"
  let into (more loop : String) := s!"{more} \{\n\tvar x a.T\n\t{loop}\n\t_ = x\n}"
  [("compared", "func start() bool { return (a.T{}) == (struct{ F int }{}) }"),
   ("switched", "func start() {\n\tswitch (a.T{}) {\n\tcase struct{ F int }{}:\n\t}\n}"),
   ("ranged", into "func start()" "for _, x = range []struct{ F int }{{1}} {\n\t}"),
   ("the key of a loop", into "func start(m map[struct{ F int }]int)" "for x = range m {\n\t}"),
   ("one of two results", two ++ into "func start()" "x, _ = two()"),
   ("one of two results, with a new variable", two ++ into "func start()" "x, n := two()\n\t_ = n"),
   ("two results handed on", two ++ "func start() { a.Many(two()) }"),
   ("two results given back", two ++ "func start() (a.T, int) { return two() }"),
   ("out of a map", into "func start(m map[int]struct{ F int })" "x, _ = m[1]"),
   ("out of a channel", into "func start(c chan struct{ F int })" "select {\n\tcase x = <-c:\n\t}"),
   ("out of an interface", into "func start(v any)" "x, _ = v.(struct{ F int })"),
   ("the key of a map", "func start(m map[a.T]int) int { return m[struct{ F int }{1}] }"),
   ("appended", "func start(l []a.T) []a.T { return append(l, struct{ F int }{1}) }")]

/-- What a file does with a module that is not there, and whose code can use `target`. -/
private def gone : List (String × String) := [
  ("a name", "import { run } from \"./gen\"\nrun()"), ("all of it", "import * as g from \"./gen\"\ng.run()"), ("a class", "import { P } from \"./gen\"\nnew P().run()"),
  ("another name", "import { other } from \"./gen\"\nother()"), ("an export of all", "export * from \"./gen\""), ("an export of a name", "export { run } from \"./gen\""),
  ("the form of CommonJS", "import g = require(\"./gen\")\ng.run()"), ("only that it runs", "import \"./gen\"")]

private structure Asked where
  name : String
  target : String
  /-- Whose use it is. Without it nobody knows. -/
  start : Option String
  /-- Whether all of the project has its types, so that a plain "none" is true. -/
  whole : Bool := false
  project : Project

/-- What is wrong with the answer, or nothing. In TypeScript the use is listed, or the answer names a place in `a.ts`, where `start` is. In Go it says at least that somebody could not resolve all. -/
private def Asked.wrong (a : Asked) : IO (Option String) := do
  let r ← a.project.run ["uses", a.target, "--json", "--all"]
  let .ok j := Lean.Json.parse r.out | return some r.show
  let users ← (← items j "uses").mapM (text · "name")
  let missing ← key j "missing"
  let kinds := (← items missing "opens") ++ (← items missing "unless")
  let places := (← kinds.mapM (texts · "reasons")).flatten
  let word ← text missing "word"
  let some start := a.start | return if word == "none" then some s!"it says that no use is missing\n{r.show}" else none
  if word != "resolved" && !a.whole then return some s!"it says {word}\n{r.show}"
  let listed := users.any fun u => u == start || u.startsWith (start ++ ".")
  return if listed || places.any (·.startsWith "a.") then none else some s!"the use is not listed, and neither is its place\n{r.show}"

/-- `mitos ask` follows the values, so it can say that nothing is missing. Then the use that the form hides has to be in its list, and `--to` has to find it. Where nobody
knows the user, as in code of Go that is not loaded, it says no plain "none". -/
private def Asked.surer (a : Asked) : IO (Option String) := do
  let r ← a.project.run ["ask", a.target, "--back", "--json"]
  -- A field of Go has no name for a walk, and a file alone is no function.
  if has r.err "is named" then return none
  let .ok j := Lean.Json.parse r.out | return some r.show
  let word ← text (← key j "missing") "word"
  -- A walk through Go reads no tests, and its line `basis` says so. So a doubt that is only about tests is none of its own.
  if a.name.startsWith "a test that" && has r.out "without tests" then return none
  let sure := word == "none" || word == "unless" || (← flag j "complete")
  let some start := a.start | return if sure then some s!"`--back` says {word}\n{r.show}" else none
  let users ← (← items j "reached").mapM (text · "name")
  if sure && !users.any fun u => u == start || u.startsWith (start ++ ".") then return some s!"`--back` says {word} and does not list {start}\n{r.show}"
  let r ← a.project.run ["ask", start, "--to", a.target, "--json"]
  if has r.err "is named" then return none
  let .ok j := Lean.Json.parse r.out | return some r.show
  return if (← text j "leads") == "no" then some s!"`--to` says no\n{r.show}" else none

def hidden : Suite where
  name := "Hidden"
  run c := do
    let some repo := c.cli.parent | throw (.userError "cli/ has no parent")
    let folder : Folder := ⟨repo / "eval" / "coverage"⟩
    let cases ← (← folder.names []).filter (·.startsWith "ts/hidden-") |>.mapM fun n => do return (n, ← IO.ofExcept (← folder.load n))
    let ts ← cases.mapM fun (n, k) => do
      let p ← c.project (n.replace "/" "-") (k.files.map fun f => (f.path, "\n".intercalate f.lines))
      return { name := n, target := k.target, start := some s!"a.{k.start}", project := p : Asked }
    let go ← inGo.zipIdx.mapM fun ((name, target, files), i) => do return { name, target, start := none, project := ← c.project s!"go-{i}" files : Asked }
    let rows ← fields.zipIdx.mapM fun ((name, body), i) => do
      let p ← c.project s!"field-{i}" [("mitos.toml", "use = [\"grpc\"]\n"), ("go.mod", "module m\n\ngo 1.24\n"),
        ("a/a.go", "package a\n\ntype T struct{ F int }\n\nfunc Many(t T, n int) {}\n"), ("b/b.go", s!"package b\n\nimport \"m/a\"\n\n{body}\n")]
      return { name := s!"a struct that is {name}", target := "a.T.F", start := some "b.start", whole := true, project := p : Asked }
    let lost ← gone.zipIdx.mapM fun ((name, code), i) => do
      let p ← c.project s!"gone-{i}" [("b.ts", "export function target() {}\n"), ("a.ts", code ++ "\n")]
      return { name := s!"a module that is not there: {name}", target := "b.target", start := some "a.start", project := p : Asked }
    let go := go ++ rows ++ lost
    expect "has the cases" (ts.length > 30) (toString ts.length)
    -- Each one reads a project of its own, so four of them go side by side.
    let parts := (List.range 4).map fun i => (ts ++ go).zipIdx.filterMap fun (a, k) => if k % 4 == i then some a else none
    let tasks ← parts.mapM fun as => IO.asTask (prio := .dedicated) (as.mapM fun a => return [(a.name, ← a.wrong), (a.name ++ ", with ask", ← if a.whole then pure none else a.surer)])
    for t in tasks do for (name, wrong) in (← IO.ofExcept t.get).flatten do expect name wrong.isNone (wrong.getD "")
    -- The type stands in one project, and another one puts a getter where a plain value is asked for.
    group "a getter of another project" do
      let of (more : String) := "{ \"compilerOptions\": { \"strict\": true, \"module\": \"esnext\", \"moduleResolution\": \"bundler\" }" ++ more ++ " }\n"
      let p ← c.project "two" [("a/tsconfig.json", of ""), ("a/api.ts", "export interface Api { size: number }\n"),
        ("a/use.ts", "import type { Api } from \"./api\";\nexport function start(x: Api) {\n  void x.size;\n  return x.size;\n}\n"), ("b/tsconfig.json", of ""),
        ("b/b.ts", "import type { Api } from \"../a/api\";\nimport { start } from \"../a/use\";\nconst made: Api = Object.defineProperty({ size: 0 }, \"size\", { get() { return 1; } });\nexport const run = () => start(made);\nexport const other: Api = { get size() { return 2; } };\n")]
      let r ← p.run ["uses", "Api.size"]; r.says ["a/use.start  a/use.ts:3 (and 4)"]
    -- A rule rests on the same walk, so it says the same words.
    group "a rule over TypeScript" do
      let rule (kind : String) := s!"\n[[rule]]\nfrom = \"a.start\"\n{kind} = [\"b.target\"]\nsays = \"it is a rule\"\n"
      let p ← c.project "rule" [("mitos.toml", "use = [\"grpc\"]\n" ++ rule "never"), ("b.ts", "export function target() {}\n"), ("c.ts", "import { target } from \"./b\";\nexport const run = () => target();\n"),
        ("a.ts", "export function start(x: Record<string, number>, k: string) { return x[k as \"a\"]; }\n")]
      let r ← p.run ["rules"]; r.code? 0; r.says ["[holds, as far as TypeScript resolves] it is a rule"]
      p.write "mitos.toml" ("use = [\"grpc\"]\n" ++ rule "must")
      let r ← p.run ["rules"]; r.code? 1; r.says ["[BROKEN, as far as TypeScript resolves] it is a rule"]
      let r ← p.run ["ask", "a.start", "--to", "b.target"]; r.code? 0; r.says ["? no, as far as TypeScript resolves"]
    -- No place in TypeScript can use a name of Go, but a page can send a request to it.
    let ts := ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"types\": [], \"lib\": [\"es2022\", \"dom\"] } }\n")
    let both (name go : String) (web : String) : IO Project := c.project name [("mitos.toml", "use = [\"grpc\"]\n"), ("go.mod", "module x\n\ngo 1.24\n"), ("main.go", "package main\n\n" ++ go), ts, ("web/a.ts", web)]
    group "a name of Go that only its links have" do
      let p ← both "outside" "import \"io\"\n\ntype file struct{}\n\nfunc (file) Close() error { a(); return nil }\nfunc a() {}\nfunc stop(c io.Closer) { c.Close() }\nfunc main() { stop(file{}) }\n"
        "export class Box { get size() { return 1; } }\nexport const copy = (p: Box) => ({ ...p });\n"
      let r ← p.run ["ask", "x.a", "--back"]; r.code? 0; r.says ["io.Closer.Close", "missing: none\n"]
      (← p.run ["uses", "io.Closer.Close"]).says ["missing: none\n"]
      -- The getter is one of TypeScript, so there the place counts.
      (← p.run ["uses", "Box.size"]).says ["missing: none that TypeScript resolves. Not resolved, and can reach it:", "web/a.ts:2"]
    group "one end is enough for a no" do
      let p ← both "one-end" "import \"net/http\"\n\nfunc a() {}\nfunc b(w http.ResponseWriter, r *http.Request) {}\nfunc main() { a(); http.HandleFunc(\"GET /b\", b); http.ListenAndServe(\":1\", nil) }\n"
        "export const page = () => fetch(\"/b\");\nexport const other = () => 1;\nexport function pick(o: Record<string, () => unknown>, k: string) { return o[k](); }\nexport const table = { page, other };\n"
      let plain := "? no, unless the code hands it on as data"
      -- The function of Go reaches nothing, and nothing in TypeScript comes to `a`.
      for (x, y) in [("x.a", "x.b"), ("x.a", "web/a.page"), ("web/a.pick", "x.a")] do
        let r ← p.run ["ask", x, "--to", y]; r.code? 0; r.says [plain]; r.silent "resolves"
        expectEq s!"{x} to {y}" (← text (← p.answer 0 ["ask", x, "--to", y]) "leads") "no"
      -- `pick` can call `page`, which sends the request. So neither end settles it, nor between two names of TypeScript.
      let r ← p.run ["ask", "web/a.pick", "--to", "x.b"]; r.code? 0; r.silent plain; r.silent "? yes"
      let j ← p.answer 3 ["ask", "web/a.pick", "--to", "x.b"]
      expectEq "a program gets no plain no" (← text j "leads") "unknown"
      expectEq "with HTTP it is one as far as a reader resolves" (← text (← key j "missing") "word") "resolved"
      openFor j "web/a.ts:3"
      let r ← p.run ["ask", "web/a.other", "--to", "web/a.pick"]; r.code? 0; r.says ["? no, as far as TypeScript resolves"]
      -- An address that is not known is a doubt over HTTP, and the calls stay as they are.
      p.write "web/a.ts" "export const page = (u: string) => fetch(u);\n"
      let r ← p.run ["ask", "x.b", "--back"]; r.code? 0; r.says ["missing: none in the code; over HTTP can be, for ", "Links can be missing there"]
    group "a module of Go without an error" do
      let files := (unloaded "func x() { _ = a.T{} }").map fun (f, t) => (f, (t.replace "\t_ \"example.invalid/gone\"\n" "").replace "\texample.invalid/gone v1.0.0\n" "")
      let j ← (← c.project "whole" files).answer 0 ["uses", "a.Fn"]
      expectEq "nothing is missing" (← text (← key j "missing") "word") "none"

end CliTest.Suite
