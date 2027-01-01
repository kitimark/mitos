module

public import Coverage.Stale

public section

/-! # The projects that `Coverage/Stale.lean` changes

Each place is something that a reader has to ask the disk for. `target` is what the questions are about. -/

namespace Coverage.Stale

private def gone : String × Option String := ("gone", none)
private def is (name text : String) : String × Option String := (name, some text)

private def goCall (pkg name : String) : String := s!"package {pkg}\n\nimport \"x/f\"\n\nfunc {name}() \{ f.F() }\n"

def go : World where
  language := "go"
  env := #[("GOENV", some "@/../goenv"), ("GOFLAGS", none), ("GOWORK", none)]
  questions := [["uses", "f.F"], ["ask", "f.F", "--back"], ["ask", "a.A"]]
  places := [
    ("go.mod", [is "with lib" "module x\n\ngo 1.24\n\nrequire ex.test/lib v0.0.0\n\nreplace ex.test/lib => ../lib\n", is "lib in the project" "module x\n\ngo 1.24\n\nrequire ex.test/lib v0.0.0\n\nreplace ex.test/lib => ./own\n",
      is "without lib" "module x\n\ngo 1.24\n", is "broken" "module x\n\ngo 1.24\n\nrequire (\n", gone]),
    ("f/f.go", [is "F" "package f\n\nfunc F() {}\n\ntype I interface{ M() }\n", is "another parameter" "package f\n\nfunc F(n ...int) {}\n\ntype I interface{ M() }\n", is "no M" "package f\n\nfunc F() {}\n\ntype I interface{ N() }\n", gone]),
    ("a/a.go", [is "over lib" "package a\n\nimport (\n\t\"ex.test/lib\"\n\t\"x/f\"\n)\n\nfunc A() { lib.Run(f.F) }\n", is "calls F" (goCall "a" "A"), is "over I" "package a\n\nimport \"x/f\"\n\nfunc A() { B(nil) }\n\nfunc B(i f.I) { i.M() }\n",
      is "over d" "package a\n\nimport \"x/d\"\n\nfunc A() { d.D() }\n", is "over c" "package a\n\nimport \"x/c\"\n\nfunc A() { c.C() }\n", is "nothing" "package a\n\nfunc A() {}\n", is "broken" "package a\n\nfunc A() { missing() }\n"]),
    ("a/more.go", [gone, is "calls F" (goCall "a" "More"), is "with a tag" ("//go:build special\n\n" ++ goCall "a" "More"), is "not this system" ("//go:build windows\n\n" ++ goCall "a" "More"), is "another package" (goCall "b" "More")]),
    ("a/more_test.go", [gone, is "a test" "package a\n\nimport (\n\t\"testing\"\n\n\t\"x/f\"\n)\n\nfunc TestA(t *testing.T) { f.F() }\n"]),
    ("a/more_windows.go", [gone, is "calls F" (goCall "a" "Windows")]),
    ("c/c.go", [is "in assembly" "package c\n\nimport _ \"x/f\"\n\nfunc C()\n", is "calls F" (goCall "c" "C"), gone]),
    ("c/c.s", [is "calls F" "TEXT ·C(SB), 0, $0-0\n\tCALL x∕f·F(SB)\n\tRET\n", is "nothing" "TEXT ·C(SB), 0, $0-0\n\tRET\n", gone]),
    ("t/t.go", [is "has M" "package t\n\nimport \"x/f\"\n\ntype T struct{}\n\nfunc (T) M() { f.F() }\n\nvar _ f.I = T{}\n", is "has N" "package t\n\nimport \"x/f\"\n\ntype T struct{}\n\nfunc (T) N() { f.F() }\n", gone]),
    ("own/go.mod", [is "lib" "module ex.test/lib\n\ngo 1.24\n", gone]),
    ("own/l.go", [is "calls nothing" "package lib\n\nfunc Run(f func()) {}\n", is "calls it" "package lib\n\nfunc Run(f func()) { f() }\n", gone]),
    ("sub/go.mod", [gone, is "a module" "module sub\n\ngo 1.24\n\nrequire x v0.0.0\n\nreplace x => ../\n"]),
    ("sub/s.go", [is "calls F" (goCall "sub" "S"), gone]),
    ("go.work", [gone, is "both" "go 1.24\n\nuse (\n\t.\n\t./sub\n)\n", is "only this" "go 1.24\n\nuse .\n"]),
    ("vendor/modules.txt", [gone, is "lib" "# ex.test/lib v0.0.0 => ../lib\n## explicit; go 1.24\nex.test/lib\n# ex.test/lib => ../lib\n"]),
    ("vendor/ex.test/lib/l.go", [gone, is "calls nothing" "package lib\n\nfunc Run(f func()) {}\n", is "calls it" "package lib\n\nfunc Run(f func()) { f() }\n"]),
    (".gitignore", [gone, is "sub" "sub/\n", is "more" "more.go\n"]),
    ("d", [is "a link" "link:../far", gone, is "another link" "link:../far2"]),
    ("../far/d.go", [is "calls F" (goCall "d" "D"), is "nothing" "package d\n\nfunc D() {}\n"]),
    ("../far2/d.go", [is "nothing" "package d\n\nfunc D() {}\n", is "calls F" (goCall "d" "D")]),
    ("../lib/go.mod", [is "lib" "module ex.test/lib\n\ngo 1.24\n", gone]),
    ("../lib/l.go", [is "calls it" "package lib\n\nfunc Run(f func()) { f() }\n", is "calls nothing" "package lib\n\nfunc Run(f func()) {}\n", is "over a second file" "package lib\n\nfunc Run(f func()) { run(f) }\n", gone]),
    ("../lib/m.go", [gone, is "calls it" "package lib\n\nfunc run(f func()) { f() }\n"]),
    ("../go.work", [gone, is "this" "go 1.24\n\nuse ./app\n"]),
    ("../goenv", [is "empty" "", is "a tag" "GOFLAGS=-tags=special\n", is "another system" "GOOS=windows\n"])]

private def tsCall (from_ name : String) : String := s!"import \{ f } from \"{from_}\";\nexport function {name}() \{ f(); }\n"
private def give := "import { run } from \"lib\";\nimport { f } from \"./a\";\nexport const given = run({ f });\nexport function called() { given.f(); }\n"

def ts : World where
  language := "ts"
  questions := [["uses", "src/a.f"], ["ask", "src/a.f", "--back"], ["ask", "src/use.use"]]
  places := [
    ("package.json", [is "a module" "{ \"name\": \"app\", \"type\": \"module\", \"imports\": { \"#a\": \"./src/a.ts\" } }\n", is "no module" "{ \"name\": \"app\" }\n", is "#a is b" "{ \"name\": \"app\", \"type\": \"module\", \"imports\": { \"#a\": \"./src/b.ts\" } }\n", gone]),
    ("tsconfig.json", [is "with base" "{ \"extends\": \"./base.json\", \"include\": [\"src\"] }\n", is "only use" "{ \"extends\": \"./base.json\", \"files\": [\"src/use.ts\"] }\n",
      is "JavaScript too" "{ \"extends\": \"./base.json\", \"compilerOptions\": { \"allowJs\": true }, \"include\": [\"src\"] }\n", is "base outside" "{ \"extends\": \"../outer.json\", \"include\": [\"src\"] }\n", gone]),
    ("base.json", [is "to is a" "{ \"compilerOptions\": { \"strict\": true, \"module\": \"esnext\", \"moduleResolution\": \"bundler\", \"paths\": { \"to\": [\"./src/a\"] } } }\n",
      is "to is b" "{ \"compilerOptions\": { \"strict\": true, \"module\": \"esnext\", \"moduleResolution\": \"bundler\", \"paths\": { \"to\": [\"./src/b\"] } } }\n", gone]),
    ("../outer.json", [is "to is a" "{ \"compilerOptions\": { \"module\": \"esnext\", \"moduleResolution\": \"bundler\", \"paths\": { \"to\": [\"./app/src/a\"] } } }\n",
      is "to is b" "{ \"compilerOptions\": { \"module\": \"esnext\", \"moduleResolution\": \"bundler\", \"paths\": { \"to\": [\"./app/src/b\"] } } }\n", gone]),
    ("src/a.ts", [is "f" "export function f() {}\n", is "f as a constant" "export const f = () => {};\n", is "f from b" "export { f } from \"./b\";\n", gone]),
    ("src/b.ts", [is "f" "export function f() {}\n", is "f from a" "export { f } from \"./a\";\n", gone]),
    ("src/use.ts", [is "over to" (tsCall "to" "use"), is "over dir" (tsCall "./dir" "use"), is "over #a" (tsCall "#a" "use"), is "over pkg" (tsCall "pkg" "use"), is "over js" (tsCall "./js" "use"), is "over lib" (give.replace "called" "use"),
      is "over up" (tsCall "up" "use"), is "over the global one" "export function use() { shared(); }\n", is "broken" "export function use( {\n"]),
    ("src/near.ts", [is "over dir" (tsCall "./dir" "near"), is "over pkg" (tsCall "pkg" "near"), gone]),
    ("src/lib.ts", [is "over lib" give, gone]),
    ("src/dir.ts", [gone, is "f of b" "export { f } from \"./b\";\n"]),
    ("src/dir.tsx", [gone, is "f of b" "export { f } from \"./b\";\n"]),
    ("src/dir/index.ts", [is "f of a" "export { f } from \"../a\";\n", is "f of b" "export { f } from \"../b\";\n", gone]),
    ("src/js.js", [is "f of a" "export { f } from \"./a\";\n", is "its own" "export function f() {}\n", gone]),
    ("src/js.d.ts", [gone, is "a type" "export function f(): void;\n"]),
    ("src/global.d.ts", [gone, is "lib" "declare module \"lib\" { export function run<T>(x: T): T; }\n", is "shared" "declare function shared(): void;\n"]),
    ("src/shared.ts", [gone, is "sets it" "import { f } from \"./a\";\ndeclare global { function shared(): void }\nglobalThis.shared = f;\n"]),
    ("hidden/h.ts", [gone, is "calls f" (tsCall "../src/a" "h")]),
    (".gitignore", [is "packages" "node_modules/\nhidden/\n", is "near too" "node_modules/\nhidden/\nnear.ts\n", gone]),
    ("node_modules/lib/package.json", [is "types" "{ \"name\": \"lib\", \"types\": \"index.d.ts\", \"main\": \"index.js\" }\n", is "other types" "{ \"name\": \"lib\", \"types\": \"other.d.ts\", \"main\": \"index.js\" }\n", gone]),
    ("node_modules/lib/index.d.ts", [is "gives the same" "export function run<T>(x: T): T;\n", is "gives f" "export function run<T>(x: T): { f(): void };\n", gone]),
    ("node_modules/lib/other.d.ts", [is "gives f" "export function run<T>(x: T): { f(): void };\n", gone]),
    ("node_modules/lib/index.js", [is "gives it" "export function run(x) { return x; }\n", is "calls it" "export function run(x) { x.f(); return x; }\n", gone]),
    ("node_modules/@types/lib/index.d.ts", [gone, is "gives any" "export function run(x: any): any;\n"]),
    ("node_modules/pkg", [is "a link" "link:../packages/pkg", gone]),
    ("packages/pkg/package.json", [is "index" "{ \"name\": \"pkg\", \"type\": \"module\", \"exports\": \"./index.ts\" }\n", is "other" "{ \"name\": \"pkg\", \"type\": \"module\", \"exports\": \"./other.ts\" }\n", gone]),
    ("packages/pkg/index.ts", [is "f of a" "export { f } from \"../../src/a\";\n", is "its own" "export function f() {}\n", gone]),
    ("packages/pkg/other.ts", [is "its own" "export function f() {}\n", is "f of a" "export { f } from \"../../src/a\";\n", gone]),
    ("packages/pkg/tsconfig.json", [gone, is "a project" "{ \"compilerOptions\": { \"strict\": true, \"module\": \"esnext\", \"moduleResolution\": \"bundler\" } }\n"]),
    ("../node_modules/up/package.json", [is "up" "{ \"name\": \"up\", \"types\": \"index.d.ts\" }\n", gone]),
    ("../node_modules/up/index.d.ts", [is "f" "export function f(): void;\n", is "f with a parameter" "export function f(n: number): void;\n", gone])]

/-- A workspace with packages that import each other. `install` is the real one, and needs no network, since each package is here. -/
private def workspace (name : String) (install : List String) (dependsOn : String) (more : List (String × Texts)) : World where
  language := "ts"
  name := name
  acts := [("an install", install)]
  questions := [["uses", "lib/src/index.f"], ["ask", "lib/src/index.f", "--back"], ["ask", "app/src/use.use"]]
  places := more ++ [
    (".gitignore", [is "packages" "node_modules/\ndist/\n", is "not dist" "node_modules/\n"]),
    ("packages/lib/package.json", [is "its source" "{ \"name\": \"@t/lib\", \"version\": \"1.0.0\", \"type\": \"module\", \"exports\": { \".\": \"./src/index.ts\", \"./sub\": \"./src/other.ts\" } }\n",
      is "another file" "{ \"name\": \"@t/lib\", \"version\": \"1.0.0\", \"type\": \"module\", \"exports\": { \".\": \"./src/other.ts\", \"./sub\": \"./src/index.ts\" } }\n",
      is "what is built" "{ \"name\": \"@t/lib\", \"version\": \"1.0.0\", \"type\": \"module\", \"exports\": { \".\": { \"types\": \"./dist/index.d.ts\", \"default\": \"./dist/index.js\" } } }\n",
      is "another name" "{ \"name\": \"@t/other\", \"version\": \"1.0.0\", \"type\": \"module\", \"exports\": \"./src/index.ts\" }\n"]),
    ("packages/lib/src/index.ts", [is "f" "export function f() {}\n", is "f from other" "export { f } from \"./other\";\n"]),
    ("packages/lib/src/other.ts", [is "its own" "export function f() {}\n", is "f from index" "export { f } from \"./index\";\n", gone]),
    ("packages/lib/dist/index.d.ts", [gone, is "f" "export declare function f(): void;\n"]),
    ("packages/lib/dist/index.js", [gone, is "f" "export function f() {}\n"]),
    ("packages/app/package.json", [is "needs lib" (s!"\{ \"name\": \"@t/app\", \"version\": \"1.0.0\", \"dependencies\": \{ \"@t/lib\": \"{dependsOn}\" } }\n"), is "needs nothing" "{ \"name\": \"@t/app\", \"version\": \"1.0.0\" }\n"]),
    ("packages/app/src/use.ts", [is "over lib" (tsCall "@t/lib" "use"), is "over sub" (tsCall "@t/lib/sub" "use"), is "over other" (tsCall "@t/other" "use"), is "over mid" (tsCall "@t/mid" "use")]),
    ("packages/app/tsconfig.json", [gone, is "a project" "{ \"compilerOptions\": { \"strict\": true, \"module\": \"esnext\", \"moduleResolution\": \"bundler\" }, \"include\": [\"src\"] }\n",
      is "with a path" "{ \"compilerOptions\": { \"module\": \"esnext\", \"moduleResolution\": \"bundler\", \"paths\": { \"@t/lib\": [\"../lib/src/other.ts\"] } }, \"include\": [\"src\"] }\n"]),
    ("packages/mid/package.json", [gone, is "needs lib" (s!"\{ \"name\": \"@t/mid\", \"version\": \"1.0.0\", \"type\": \"module\", \"exports\": \"./index.ts\", \"dependencies\": \{ \"@t/lib\": \"{dependsOn}\" } }\n")]),
    ("packages/mid/index.ts", [is "f of lib" "export { f } from \"@t/lib\";\n", is "its own" "export function f() {}\n"])]

def pnpm : World := workspace "pnpm" ["pnpm", "install", "--offline", "--no-frozen-lockfile"] "workspace:*" [
  ("package.json", [is "private" "{ \"name\": \"root\", \"private\": true }\n"]),
  ("pnpm-workspace.yaml", [is "all" "packages:\n  - packages/*\n", is "without lib" "packages:\n  - packages/app\n  - packages/mid\n", gone]),
  (".npmrc", [gone, is "hoisted" "node-linker=hoisted\n"])]

def yarn : World := workspace "yarn" ["yarn", "install", "--offline", "--non-interactive"] "1.0.0" [
  ("package.json", [is "all" "{ \"name\": \"root\", \"private\": true, \"workspaces\": [\"packages/*\"] }\n", is "without lib" "{ \"name\": \"root\", \"private\": true, \"workspaces\": [\"packages/app\", \"packages/mid\"] }\n"])]

private def cCall (first name : String) : String := s!"{first}void {name}(void) \{ f(); }\n"
private def database (flags : String) (files : List String) : String :=
  s!"[{", ".intercalate (files.map fun f => s!"\{\"directory\": \".\", \"file\": \"{f}\", \"command\": \"clang {flags} -c {f}\"}")}]\n"
private def sources : List String := ["f.c", "a.c", "b.cpp", "main.c"]

def c : World where
  language := "c"
  env := #[("CFLAGS", none), ("CPATH", none)]
  questions := [["uses", "f"], ["ask", "f", "--back"], ["ask", "a"]]
  places := [
    ("compile_commands.json", [is "one" (database "-Iinc -Imore -I../ext" sources), is "more first" (database "-Imore -Iinc -I../ext" sources), is "with USE" (database "-DUSE -Iinc -Imore -I../ext" sources),
      is "without a.c" (database "-Iinc -Imore -I../ext" ["f.c", "b.cpp", "main.c"]), is "broken" "[{", gone]),
    ("build/compile_commands.json", [gone, is "with USE" (database "-DUSE -Iinc -Imore -I../ext" sources)]),
    ("compile_flags.txt", [gone, is "folders" "-Iinc\n-Imore\n-I../ext\n", is "with USE" "-DUSE\n-Iinc\n-Imore\n-I../ext\n"]),
    ("Makefile", [gone, is "over flags.mk" "include flags.mk\nall: f.o a.o main.o\n%.o: %.c\n\tclang $(F) -c $< -o $@\n", is "two files" "all: f.o a.o\n%.o: %.c\n\tclang -Iinc -Imore -I../ext -c $< -o $@\n"]),
    ("flags.mk", [is "folders" "F = -Iinc -Imore -I../ext\n", is "with USE" "F = -DUSE -Iinc -Imore -I../ext\n", gone]),
    ("CMakeLists.txt", [gone, is "a library" "cmake_minimum_required(VERSION 3.10)\nproject(x C CXX)\nadd_library(x f.c a.c b.cpp)\ntarget_include_directories(x PRIVATE inc more ../ext)\n"]),
    ("f.c", [is "f" "#include \"f.h\"\nvoid f(void) {}\nvoid g(void) {}\n", is "f calls g" "#include \"f.h\"\nvoid g(void) {}\nvoid f(void) { g(); }\n", is "only g" "#include \"f.h\"\nvoid g(void) {}\n", gone]),
    ("a.c", [is "over the macro" "#include \"f.h\"\n#include \"ext.h\"\n#include \"how.h\"\nvoid a(void) { HOW(); }\n", is "calls f" "#include \"f.h\"\nvoid a(void) { f(); }\n", is "over ext" "#include \"ext.h\"\nvoid a(void) { ext(); }\n",
      is "if USE" "#include \"f.h\"\nvoid a(void) {\n#ifdef USE\n  f();\n#endif\n}\n", is "if there is a header" "#include \"f.h\"\nvoid a(void) {\n#if __has_include(\"opt.h\")\n  f();\n#endif\n}\n", is "over a part" "#include \"f.h\"\n#include \"part.inc\"\n",
      is "broken" "#include \"f.h\"\nvoid a(void) { missing }\n", gone]),
    ("b.cpp", [is "a method" "extern \"C\" void f(void);\nstruct I { virtual void m() = 0; };\nstruct T : I { void m() override { f(); } };\nvoid b(I *i) { i->m(); }\nvoid c() { T t; b(&t); }\n", is "nothing" "void b() {}\n", gone]),
    ("main.c", [is "calls a" "void a(void);\nint main(void) { a(); return 0; }\n", is "calls f" "void f(void);\nint main(void) { f(); return 0; }\n", gone]),
    ("new.c", [gone, is "calls f" (cCall "void f(void);\n" "new")]),
    ("inc/f.h", [is "says it" "void f(void);\nvoid g(void);\n", is "f is g" "void f(void);\nvoid g(void);\n#define f g\n", is "f calls g there" "void g(void);\nstatic inline void f(void) { g(); }\n", gone]),
    ("inc/how.h", [is "f" "#define HOW f\n", is "g" "#define HOW g\n", gone]),
    ("more/how.h", [gone, is "g" "#define HOW g\n", is "f" "#define HOW f\n"]),
    ("how.h", [gone, is "g" "#define HOW g\n"]),
    ("inc/opt.h", [gone, is "empty" ""]),
    ("inc/part.inc", [is "calls f" "void a(void) { f(); }\n", is "calls g" "void a(void) { g(); }\n", gone]),
    ("inc/part.def", [gone, is "text" "x\n"]),
    (".gitignore", [gone, is "a.c" "a.c\n", is "new.c" "new.c\n"]),
    ("../ext/ext.h", [is "calls f" "void f(void);\nstatic inline void ext(void) { f(); }\n", is "nothing" "static inline void ext(void) {}\n", gone])]

def lean (toolchain : String) : World where
  language := "lean"
  acts := [("a build", ["lake", "build"]), ("a build of each file", ["sh", "-c", "for f in Toy/*.lean; do m=${f%.lean}; lake build $(echo $m | tr / .); done"]), ("the build", ["lake", "build"])]
  questions := [["uses", "two"], ["ask", "two", "--back"], ["ask", "four"]]
  places := [
    ("lean-toolchain", [is "this" toolchain]),
    ("lakefile.toml", [is "all" "name = \"toy\"\ndefaultTargets = [\"Toy\"]\n\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n\n[[lean_lib]]\nname = \"Toy\"\nglobs = [\"Toy.+\"]\n",
      is "only B" "name = \"toy\"\ndefaultTargets = [\"Toy\"]\n\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n\n[[lean_lib]]\nname = \"Toy\"\nglobs = [\"Toy.B\"]\n",
      is "dep in the project" "name = \"toy\"\ndefaultTargets = [\"Toy\"]\n\n[[require]]\nname = \"dep\"\npath = \"own\"\n\n[[lean_lib]]\nname = \"Toy\"\nglobs = [\"Toy.+\"]\n"]),
    (".gitignore", [is "builds" ".lake/\nlake-manifest.json\n", is "C too" ".lake/\nlake-manifest.json\nC.lean\n"]),
    ("Toy/A.lean", [is "two" "def two := 2\n", is "over dep" "import Dep\ndef two := Dep.one + 1\n", is "a theorem too" "def two := 2\ntheorem two_eq : two = 2 := rfl\n"]),
    ("Toy/B.lean", [is "four" "import Toy.A\ndef four := two + two\n", is "over simp" "import Toy.A\n@[simp] theorem t : two = 2 := rfl\ndef four := 4\nexample : two = 2 := by simp\n", is "nothing" "def four := 4\n", is "broken" "import Toy.A\ndef four : Nat := missing + two\n"]),
    ("Toy/C.lean", [gone, is "eight" "import Toy.B\ndef eight := two + four\n", is "an example" "import Toy.A\nexample : two = 2 := rfl\n"]),
    ("Toy/D.lean", [gone, is "two again" "import Toy.A\ndef six := two * 3\n"]),
    ("Other.lean", [gone, is "in no library" "import Toy.A\ndef other := two\n"]),
    ("own/lakefile.toml", [is "dep" "name = \"dep\"\n\n[[lean_lib]]\nname = \"Dep\"\n"]),
    ("own/Dep.lean", [is "one" "def Dep.one := 1\n", is "one over zero" "def Dep.zero := 0\ndef Dep.one := Dep.zero + 1\n"]),
    ("../dep/lakefile.toml", [is "dep" "name = \"dep\"\n\n[[lean_lib]]\nname = \"Dep\"\n"]),
    ("../dep/Dep.lean", [is "one" "def Dep.one := 1\n", is "one over zero" "def Dep.zero := 0\ndef Dep.one := Dep.zero + 1\n"])]

/-- `cli` is the folder with the toolchain that the reader for Lean was built with. -/
def worlds (cli : System.FilePath) : IO (List World) := return [go, ts, pnpm, yarn, c, lean (← IO.FS.readFile (cli / "lean-toolchain"))]

end Coverage.Stale
