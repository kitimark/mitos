module

public import CliTest.Suite.Grpc

public section

/-! What `mitos ask` leaves out because it is in another program: two of them share a list in a package. -/

namespace CliTest.Suite
private def lib := "package lib\n\ntype H interface{ Run() }\n\nvar all []H\n\nfunc Add(h H) { all = append(all, h) }\n\n" ++
  "func Go() {\n\tfor _, h := range all {\n\t\th.Run()\n\t}\n}\n"

/-- A program with a type of its own, whose method calls `only_<name>`. -/
private def prog (name : String) (imports body : String := "") : String × String := (s!"{name}/main.go",
  "package main\n\nimport (\n\t\"x/lib\"\n" ++ imports ++ s!")\n\ntype T struct\{}\n\nfunc (T) Run() \{ only_{name}() }\n\nfunc only_{name}() \{}\n\nfunc main() \{\n\tlib.Add(T\{})\n\tlib.Go()\n{body}}\n")

private def two := [("go.mod", "module x\n\ngo 1.24\n"), ("lib/lib.go", lib), prog "p", prog "q"]

private def leads (p : Project) (args : List String) (yes : Bool) : CheckM Unit := do
  let r ← p.run ("ask" :: args ++ ["--use", "grpc"])
  r.code? 0; r.says [if yes then "? yes" else "? no"]

def programs : Suite where
  name := "Programs"
  run c := do
    let p ← c.project "programs" two
    p.case "two programs with one list" do
      leads p ["p.main", "--to", "only_q"] false
      leads p ["q.main", "--to", "only_q"] true
      leads p ["only_q", "--to", "p.main", "--back"] false
      leads p ["only_q", "--to", "q.main", "--back"] true
      -- What both programs have can run in each of them.
      leads p ["lib.Go", "--to", "only_q"] true
      leads p ["lib.Go", "--to", "only_p"] true
    p.case "the lists" do
      let j ← p.answer 0 ["ask", "p.main", "--use", "grpc"]
      reaches j "code:p.only_p"; noReach j "only_q"
      let j ← p.answer 0 ["ask", "only_q", "--back", "--use", "grpc"]
      reaches j "code:q.main"; reaches j "code:lib.Go"; noReach j "p.main"
    -- For more than one start nothing is left out, so no `NO` can be wrong.
    p.case "a name with a star" do leads p ["*.main", "--to", "only_q"] true
    let with_ (name : String) (files : List (String × String)) (act : Project → CheckM Unit) : CheckM Unit := do
      let p ← c.project s!"programs-{name}" (two ++ files); p.case name do act p
    with_ "imports" [("far/far.go", "package far\n\nimport \"x/lib\"\n\ntype T struct{}\n\nfunc (T) Run() { only_far() }\n\nfunc only_far() {}\n\nfunc init() { lib.Add(T{}) }\n"),
        ("mid/mid.go", "package mid\n\nimport _ \"x/far\"\n"), prog "r" "\t_ \"x/mid\"\n"] fun p => do
      leads p ["r.main", "--to", "only_far"] true
      leads p ["p.main", "--to", "only_far"] false
      -- `far` is never in one program with `p`, and with `r` it is.
      let j ← p.answer 0 ["ask", "only_far", "--back", "--use", "grpc"]
      reaches j "code:r.main"; noReach j "p.main"
    -- What a plugin has comes in while the program runs. `q` is a program, and nobody loads it.
    with_ "plugin" [prog "r" "\t\"plugin\"\n" "\tplugin.Open(\"s.so\")\n",
        ("s/main.go", "package main\n\nimport \"x/lib\"\n\ntype T struct{}\n\nfunc (T) Run() { only_s() }\n\nfunc only_s() {}\n\nfunc init() { lib.Add(T{}) }\n\nfunc main() {}\n")] fun p => do
      leads p ["r.main", "--to", "only_s"] true
      leads p ["r.main", "--to", "only_q"] false
      leads p ["p.main", "--to", "only_s"] false
      leads p ["only_s", "--to", "r.main", "--back"] true
    -- Nobody knows what an import brings that is not found, so for this program no package is left out but another `main`.
    with_ "a missing import" [("far/far.go", "package far\n\nimport \"x/lib\"\n\ntype T struct{}\n\nfunc (T) Run() { only_far() }\n\nfunc only_far() {}\n"),
        prog "r" "\t_ \"x/nowhere\"\n"] fun p => do
      let r ← p.run ["ask", "r.main", "--to", "only_far", "--use", "grpc"]; r.opens; r.says ["? not known"]
      -- The import is one of another program, and `p` does not import `far`, so nothing of `far` runs in it.
      leads p ["p.main", "--to", "only_far"] false
    -- This one imports the package that does not compile.
    with_ "an import that does not compile" [("far/far.go", "package far\n\nimport \"x/lib\"\n\ntype T struct{}\n\nfunc (T) Run() { only_far() }\n\nfunc only_far() {}\n"),
        prog "r" "\t_ \"x/far\"\n"] fun p => do
      let r ← p.run ["ask", "r.main", "--to", "only_far", "--use", "grpc"]; r.opens; r.says ["? not known", "x/far does not compile"]
    -- An error of types takes no import away.
    with_ "an error of types" [("r/more.go", "package main\n\nvar x int = \"\"\n"), prog "r"] fun p => do
      let r ← p.run ["ask", "r.main", "--to", "only_q", "--use", "grpc"]; r.silent "? yes"
    -- A person can write a link from one program to another.
    let q ← c.project "programs-hand" (two ++ [("mitos.toml", "use = [\"grpc\"]\n\n[[link]]\nrel = \"uses\"\nfrom = \"p.main\"\nto = \"q.main\"\n")])
    q.case "a link that a person wrote" do leads q ["p.main", "--to", "only_q"] true
    let q ← c.project "programs-wire" (two ++ [("mitos.toml",
      "use = [\"grpc\"]\ncomplete = [\"starts\"]\n\n[[wire]]\nfrom = \"code\"\nfollow = \"starts\"\nto = \"code\"\n\n[[link]]\nrel = \"starts\"\nfrom = \"p.main\"\nto = \"q.main\"\n")])
    q.case "a relation that leaves the program" do
      leads q ["p.main", "--to", "only_q"] true
      leads q ["only_q", "--to", "p.main", "--back"] true
      leads q ["q.main", "--to", "only_p"] false

/-- A file of tests that puts a value of its own into the list of `list.ts`. -/
private def test (name : String) (head : String := "") (file : String := name ++ ".test.ts") : String × String := (file,
  s!"import \{ add, go } from \"./list\";\n{head}\nclass T_{name} \{ run(): void \{ only_{name}(); } }\nfunction only_{name}(): void \{}\n" ++
  s!"export function start_{name}(): void \{ add(new T_{name}()); go(); }\ntest(\"{name}\", start_{name});\n")

/-- What was measured with Vitest 5 and Jest 30: four files that share a list see one value each, in the list and in `globalThis`, and with `--no-isolate` up to four. -/
def testsAlone : Suite where
  name := "TestsAlone"
  run c := do
    let package (dev : String) (more : String := "") := ("package.json", s!"\{ \"name\": \"x\", \"devDependencies\": \{ {dev} }{more} }\n")
    let vitest := "\"vitest\": \"5.0.0\""
    let base := [("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"skipLibCheck\": true, \"types\": [], \"module\": \"esnext\", \"moduleResolution\": \"bundler\" } }\n"),
      ("globals.d.ts", "declare function test(name: string, run: () => void): void;\n"),
      ("list.ts", "interface H { run(): void }\nconst all: H[] = [];\nexport function add(h: H): void { all.push(h); }\nexport function go(): void { for (const h of all) h.run(); }\n")]
    let with_ (name : String) (files : List (String × String)) (act : Project → CheckM Unit) : CheckM Unit := do
      let p ← c.project ("alone-" ++ name.replace " " "-") (base ++ files); p.case name do act p
    let apart (p : Project) := leads p ["p.test.start_p", "--to", "only_q"] false
    /- Files that can share a program are never set apart. -/
    let joined (p : Project) := leads p ["p.test.start_p", "--to", "only_q"] true
    with_ "vitest" [package vitest, test "p", test "q"] fun p => do
      apart p
      leads p ["p.test.start_p", "--to", "only_p"] true
      leads p ["only_q", "--to", "p.test.start_p", "--back"] false
      leads p ["only_q", "--to", "q.test.start_q", "--back"] true
      -- All tests reach what they share, and it can reach each of them.
      leads p ["list.go", "--to", "only_p"] true
      leads p ["list.go", "--to", "only_q"] true
      leads p ["list.go", "--to", "p.test.start_p", "--back"] true
      leads p ["list.go", "--to", "q.test.start_q", "--back"] true
      -- What is found is read again when an option changes.
      p.write "vitest.config.ts" "export default { test: { isolate: false } };\n"
      joined p
    with_ "jest" [package "\"jest\": \"30.0.0\"", test "p", test "q"] apart
    with_ "no runner" [package "", test "p", test "q"] joined
    with_ "another runner" [package (vitest ++ ", \"mocha\": \"11.0.0\""), test "p", test "q"] joined
    with_ "a script with no isolation" [package vitest ", \"scripts\": { \"test\": \"vitest run --no-isolate\" }", test "p", test "q"] joined
    with_ "a script of bun" [package vitest ", \"scripts\": { \"test:bun\": \"bun test --timeout 5000\" }", test "p", test "q"] joined
    with_ "a script of bun for a folder" [package vitest ", \"scripts\": { \"test:bun\": \"bun test --timeout 5000 on-bun\" }", test "p", test "q",
      ("on-bun/r.test.ts", "import { add } from \"../list\";\nclass R { run(): void { only_r(); } }\nfunction only_r(): void {}\nexport function start_r(): void { add(new R()); }\n")] fun p => do
      apart p
      leads p ["p.test.start_p", "--to", "only_r"] true
    with_ "a test of bun" [package vitest, test "p", test "q" "// @ts-ignore\nimport \"bun:test\";"] fun p => do
      let r ← p.run ["ask", "p.test.start_p", "--to", "only_q", "--use", "grpc"]; r.silent "? no"
    with_ "a config from another file" [package vitest, ("vitest.config.ts", "import { options } from \"./shared\";\nexport default { test: options };\n"),
      ("shared.ts", "export const options = { poolOptions: { forks: { isolate: false } } };\n"), test "p", test "q"] joined
    with_ "a config that is not there" [package vitest, ("vitest.config.js", "import { options } from \"./nowhere.js\";\nexport default { test: options };\n"), test "p", test "q"] fun p => do
      let r ← p.run ["ask", "p.test.start_p", "--to", "only_q", "--use", "grpc"]; r.silent "? no"
    with_ "a test that imports a test" [package vitest, test "p" "import \"./q.test\";", test "q", test "r"] fun p => do
      joined p
      leads p ["p.test.start_p", "--to", "only_r"] false
    with_ "a test that waits for a test" [package vitest, test "p" "export const q = import(\"./q.test\");", test "q"] joined
    with_ "a module that a test does not name" [package vitest, test "p" "import { load } from \"./load\";\nload(\"./q\" + \".test\");",
      ("load.ts", "export const load = (name: string): Promise<unknown> => import(name);\n"), test "q"] fun p => do
      let r ← p.run ["ask", "p.test.start_p", "--to", "only_q", "--use", "grpc"]; r.silent "? no"
    -- The setup runs before each file, in the program of that file. So does the code that a test puts into `globalThis` or in the place of a module.
    with_ "a setup file" [package vitest, ("vitest.config.ts", "export default { test: { setupFiles: [\"./setup.ts\"] } };\n"),
      ("setup.ts", "import { add } from \"./list\";\nclass S { run(): void { only_s(); } }\nfunction only_s(): void {}\nadd(new S());\n"), test "p", test "q"] fun p => do
      leads p ["p.test.start_p", "--to", "only_s"] true
      leads p ["only_s", "--to", "p.test.start_p", "--back"] true
      apart p
    with_ "globalThis" [package vitest, ("hook.ts", "declare global { var hook: { run(): void } | undefined }\nexport function hooked(): void { globalThis.hook?.run(); }\n"),
      test "p" "import { hooked } from \"./hook\";\nexport function start(): void { globalThis.hook = new T_p(); hooked(); }", test "q"] fun p => do
      leads p ["p.test.start", "--to", "only_p"] true
      leads p ["hook.hooked", "--to", "only_p"] true
      leads p ["q.test.start_q", "--to", "only_p"] false
    with_ "a mock" [package vitest, ("vi.d.ts", "declare const vi: { mock(path: string, make: () => unknown): void };\n"), test "p" "vi.mock(\"./dep\", () => ({ dep: only_p }));",
      ("dep.ts", "export function dep(): void {}\n"), test "q"] fun p => do
      leads p ["p.test", "--to", "only_p"] true
      apart p
    with_ "a link that a person wrote" [package vitest, test "p", test "q",
      ("mitos.toml", "use = [\"grpc\"]\n\n[[link]]\nrel = \"uses\"\nfrom = \"p.test.start_p\"\nto = \"q.test.start_q\"\n")] joined

end CliTest.Suite
