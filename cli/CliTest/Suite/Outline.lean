module

public import CliTest.Kit
public import Cli.Report

public section

/-!
# `outline`, `at`, the forms of an answer and the languages

What another program reads is checked line by line. And what is only said, such as "a file changed", stands once.
-/

namespace CliTest.Suite

private def files := [("go.mod", "module x.dev/shop\n\ngo 1.24\n"),
  ("app/app.go", "package app\n\nimport \"fmt\"\n\n// Server serves. And more.\ntype Server struct {\n\taddr string\n\tn    int\n}\n\n// Get gets.\nfunc (s *Server) Get(\n\tid string,\n) string {\n\tif id == \"\" {\n\t\treturn load()\n\t}\n\treturn fmt.Sprint(s.addr, load())\n}\n\nfunc load() string { return \"\" }\n"),
  ("app/app_test.go", "package app\n\nfunc helper() { load() }\n"),
  ("web/page.ts", "/** Page shows. */\nexport class Page {\n  open(id: string): string { return draw(id); }\n}\nfunction draw(id: string) { return id; }\nexport const both = () => draw(\"a\") + draw(\"b\");\n"),
  ("docs/a.md", "# load\n")]

private def outs (r : Ran) : List String := (r.out.splitOn "\n").filter (· != "")

def outline_ : Suite where
  name := "Outline"
  run c := do
    let open' (asks : Cli.Book.Asks) (n : Nat) : Cli.Report := { asks, head := "", lacks := some { word := .canBe, opens := [⟨Cli.Book.place, (List.range n).map toString⟩] } }
    expectEq "few open places are read one by one" (open' .reaches 5).next []
    expect "and a long list with many of them about one name" (has (toString (open' .reaches 6).next) "<this> --to <other>" && has (toString (open' .reachedFrom 6).next) "<other> --to <this>")
    expectEq "and a question about one name is that already" (open' (.leads false) 6).next []
    let p ← c.project "outline" files
    p.case "what is in a file" do
      let r ← p.run ["outline", "app/app.go"]; r.code? 0
      expectEq "each declaration once" (outs r) ["app/app.go  21 lines, 1 without a name not shown (--all)", "  5-9 type Server struct (2 members)  // Server serves.",
        "  11-19 func (s *Server) Get(id string) string  // Get gets.", "  21 func load() string { return \"\" }"]
      let r ← p.run ["outline", "app/app.go", "-o", "name"]; r.code? 0; expectEq "names" (outs r) ["app.Server", "app.Server.Get", "app.load"]; expectEq "nothing else" r.err ""
      let r ← p.run ["outline", "app/app.go", "-o", "line"]; r.code? 0; expectEq "places" ((outs r).map fun l => ":".intercalate ((l.splitOn ":").take 2)) ["app/app.go:6", "app/app.go:12", "app/app.go:21"]
      -- Each name can be asked for.
      let all ← p.run ["show", "app.Server", "app.Server.Get", "app.load"]; all.code? 0 "shown"
    p.case "a folder leaves its tests out and says so" do
      let r ← p.run ["outline", "."]; r.code? 0; r.says ["app/app.go", "web/page.ts", "Tests, not shown", "app/app_test.go", "Not read: "]; r.silent "func helper"
      let r ← p.run ["outline", ".", "--lang", "go"]; r.code? 0; r.says ["app/app.go"]; r.silent "class Page"
      let r ← p.run ["outline", ".", "--max", "3"]; r.code? 0; r.says ["Not shown, for more than 3 lines"]
      let r ← p.run ["outline", "gone.go"]; r.code? 1; r.says ["there is no file gone.go"]
    p.case "a line has one declaration around it" do
      let r ← p.run ["at", "app/app.go:15", "app/app.go:16", "app/app.go:21", "web/page.ts:3", "app/app.go:1"]; r.code? 0
      expectEq "each once, with its lines" (outs r) ["app/app.go", "  11-19 Server.Get  @ 15 16", "  21 load  @ 21", "  in no declaration  @ 1", "web/page.ts", "  3 Page.open  @ 3"]
      let r ← exec p.dir "sh" #["-c", s!"git grep -n load | '{p.mitos}' at -o name"]
      r.code? 3 "a file that is no code"; r.says ["docs/a.md was not read, with the lines 1"]
      let out ← must p.dir "sh" #["-c", s!"git grep -n load -- '*.go' | '{p.mitos}' at -o name"]
      expectEq "names" ((out.splitOn "\n").filter (· != "")) ["app.Server.Get", "app.load", "app.helper"]
    p.case "the forms of `uses`" do
      let r ← p.run ["uses", "app.load", "-o", "name"]; r.code? 0; expectEq "each user once" (outs r).mergeSort ["app.Server.Get", "app.helper"]
      let r ← p.run ["uses", "app.load", "-o", "line"]; r.code? 0
      expectEq "each line once" (outs r).mergeSort ["app/app.go:16:\t\treturn load()", "app/app.go:18:\treturn fmt.Sprint(s.addr, load())", "app/app_test.go:3:func helper() { load() }"]
      let r ← p.run ["uses", "web/page.draw", "-o", "name"]; r.code? 3 "TypeScript never says that it knows all"; r.says ["uses can be missing"]
      let r ← p.run ["uses", "app.load", "gone.Name", "-o", "name"]; r.code? 1 "one of two"; r.says ["app.helper", "nothing is named gone.Name"]
    p.case "one language" do
      let r ← p.run ["uses", "draw", "--lang", "typescript"]; r.code? 0; r.says ["web/page.Page.open"]
      let r ← p.run ["uses", "draw", "--lang", "go"]; r.code? 1; r.says ["nothing is named draw", "The word draw is in 1 file that --lang leaves out, such as web/page.ts"]; r.silent "was not read"
      p.write "py/a.py" "loaad()\n"; let r ← p.run ["uses", "loaad"]; r.code? 1; r.says ["py/a.py has the word loaad, and was not read", "Named alike:\n  app.load  app/app.go:21"]
      for args in [["ask", ""], ["uses", " ", "--json"], ["ask", "app.load", "--to", ""], ["show", ""]] do
        let r ← p.run args; r.code? 1 s!"{args}"; r.says ["got an empty name"]; r.silent "has the word"
      let r ← p.run ["uses", "draw", "--lang", "ruby"]; r.code? 1; r.says ["--lang takes go, typescript, lean or c, not ruby"]
    p.case "a line of code is there once" do
      p.write "app/two.go" "package app\n\nfunc a() string { return load() }; func b() string { return load() }\n"
      let r ← p.run ["uses", "app.load"]; r.code? 0
      expectEq "two names, one text" ((outs r).filter (has · "func a() string")).length 1; r.says ["app.a  app/two.go:3", "app.b  app/two.go:3"]
    p.case "one answer has each place" do
      p.write "app/many_test.go" ("package app\n\n" ++ String.join ((List.range 12).map fun i => s!"func t{i + 10}() \{ load() }\n"))
      let r ← p.run ["uses", "app.load"]; r.code? 0; r.says ["… and 8 more in app/many_test.go:7,8,9,10,11,12,13,14"]
      p.write "app/store.go" "package app\n\ntype Store interface{ Put() }\n\ntype Disk struct{}\n\nfunc (Disk) Put() {}\n\nfunc fill(s Store) { s.Put() }\n"
      let r ← p.run ["uses", "Store.Put"]; r.code? 0; r.says ["app.fill", "The same signature: app.Disk.Put  app/store.go:7"]
    p.case "what nobody was found to come to" do
      p.write "app/dead.go" "package app\n\ntype kind struct{}\n\nfunc dead(k kind) { deader() }\n\nfunc deader() {}\n\ntype held struct{}\n\nfunc Keep(h held) {}\n"
      let r ← p.run ["unused", "app"]; r.code? 0
      r.says ["3 of ", "  app.kind  app/dead.go:3", "  app.dead  app/dead.go:5", "  app.deader  app/dead.go:7", "Not seen: a use by a name that only a run knows"]
      p.write "app/sort.go" "package app\n\nimport \"sort\"\n\ntype list []int\n\nfunc (l list) Len() int { return 0 }\n\nfunc (l list) Less(i, j int) bool { return false }\n\nfunc (l list) Swap(i, j int) {}\n\nfunc Sorted() { sort.Sort(list{}) }\n\ntype alone int\n\nfunc (alone) Size() {}\n\ntype shower interface{ show() }\n\ntype row struct{}\n\nfunc (row) show() {}\n\nfunc Row() shower { return row{} }\n"
      let s ← p.run ["unused", "app"]; s.code? 0 "methods"; s.says ["4 of ", "1 more name goes with these", "  app.alone  app/sort.go:15", "1 more name that only an interface or a value can come to", "  app.row.show  app/sort.go:23"]; s.silent "app.alone.Size"
      -- `sort` calls them, so who gives it the list uses them.
      for n in ["Len", "Less", "Swap"] do s.silent s!"app.list.{n}"
      p.remove "app/sort.go"; p.write "many/m.go" ("package many\n\n" ++ String.join ((List.range 45).map fun i => s!"func f{i}() \{}\n"))
      let s ← p.run ["unused", "."]; s.says ["  45 in many: f0 m.go:3, f1 m.go:4, f2 m.go:5, …", "Each name: --all, or ask about one folder."]; p.remove "many/m.go"
      for n in ["app.held", "app.load", "app.Keep", "helper"] do r.silent s!"  {n}"
      let r ← p.run ["unused", "app", "--from", "app.load"]; r.code? 0 "from one name"; r.says ["  app.Keep  app/dead.go:11"]; r.silent "  app.load "
      let r ← p.run ["unused", "web"]; r.code? 0 "TypeScript"; r.says ["3 of 4 names", "  web/page.both  web/page.ts:6", "  web/page.draw  web/page.ts:5"]
      -- Who imports one of them uses it, and all that it uses.
      p.write "web/main.ts" "import { both } from \"./page\";\nboth();\n"
      let r ← p.run ["unused", "web"]; r.code? 0 "with a start"; r.says ["1 of ", "  web/page.Page  "]; r.silent "  web/page.draw "
      let r ← p.run ["unused", "gone"]; r.code? 1
    p.case "who comes to a variable is who uses it" do
      p.write "app/err.go" "package app\n\nimport \"errors\"\n\nvar ErrGone = errors.New(\"gone\")\n\nfunc find() error { return ErrGone }\n"
      let r ← p.run ["ask", "ErrGone", "--back"]; r.code? 0; r.says ["ErrGone is no function, so nothing runs it", "app.find  app/err.go:7"]
      let r ← p.run ["ask", "ErrNone", "--back"]; r.code? 1
    p.case "a function that a library keeps is one thing" do
      p.write "app/keep.go" "package app\n\nimport \"reflect\"\n\nfunc target() {}\n\nfunc Start() {\n\tv := reflect.New(reflect.TypeOf(target)).Elem()\n\tv.Set(reflect.ValueOf(target))\n\tv.Interface().(func())()\n}\n"
      let r ← p.run ["ask", "target", "--back"]; r.code? 0; r.says ["code app.target (app/keep.go:5)"]; r.silent "2 things"; r.silent "code what a library got"
      let r ← p.run ["ask", "app.Start", "--to", "target"]; r.code? 0; r.says ["? yes"]
    p.case "code that only a test imports is no test" do
      p.write "web/late.ts" "import { Page } from \"./page\";\nexport const late = (p: Page) => p.open(\"a\");\n"; p.write "web/late.test.ts" "import { late } from \"./late\";\nimport { Page } from \"./page\";\nlate(new Page());\nnew Page().open(\"b\");\n"
      let r ← p.run ["uses", "Page.open"]; r.code? 0; r.says ["  written\n    web/late.late  web/late.ts:2", "  in tests\n    web/late.test  web/late.test.ts:4"]
    p.case "a route of a server that nobody reads" do
      p.write "package.json" "{\"name\": \"shop\", \"type\": \"module\"}\n"; p.write "node_modules/elysia/package.json" "{\"name\": \"elysia\", \"version\": \"4.0.0\", \"types\": \"index.d.ts\"}\n"
      p.write "node_modules/elysia/index.d.ts" "export declare class Elysia { get(path: string, f: (c: unknown) => unknown): this }\n"; p.write ".gitignore" "node_modules/\n"
      p.write "web/serve.ts" "import { Elysia } from \"elysia\";\nconst show = (c: unknown) => c;\nconst app = new Elysia();\napp.get(\"/stream\", show);\nexport default app;\n"
      for asked in ["GET /stream", "operation:GET /stream"] do
        let r ← p.run ["ask", asked]; r.code? 0; r.says ["missing: can be, for this reason", "DEAD END, no code that was read serves it", "web/serve.ts:3 has elysia, and what it serves is not read"]
    p.case "JSON has the place of each name, and the large parts only on request" do
      let r ← p.run ["ask", "app.Server.Get", "--json"]; r.says ["\"at\": \"app/app.go:21\"", "\"left_out\"", "hops: "]; r.silent "\"hops\":"
      let r ← p.run ["ask", "app.Server.Get", "--json", "--all"]; r.says ["\"hops\":"]; r.silent "left_out"
    let inner := "export function make(n: number) {\n  /** Checks it. */\n  function check(x: number) { return help(x); }\n  const help = (x: number) => x + 1;\n  class Box { open() { return check(1); } }\n" ++
      String.join (List.replicate 401 "  n++;\n") ++ "  function late() { function deep() { return n; } return deep(); }\n  return { late, Box };\n}\nexport const short = () => { function one() {} one(); };\n"
    let many_ := "package lib\n\nfunc target() {}\n" ++ String.join ((List.range 205).map fun i => s!"func f{i}() \{ target() }\n")
    let n ← c.project "inner" [("go.mod", "module x.test/shop\n\ngo 1.24\n"), ("web/a.ts", inner), ("web/b.ts", "export function check() {}\n"), ("web/tsconfig.json", "{ \"compilerOptions\": { \"strict\": true } }\n"),
      ("lib/many.go", many_), ("lib/keep.go", "package lib\n\nfunc Keep() {\n\tgiven := func() { target() }\n\tgiven()\n}\n")]
    n.case "a function inside of a function" do
      let r ← n.run ["show", "late", "help", "given", "Box"]; r.code? 0
      r.says ["web/a.make.late@407:3  web/a.ts:407", "web/a.make.help@4:16  web/a.ts:4\n4\t  const help", "lib.Keep.given@4:11  lib/keep.go:4", "web/a.make.Box@5:3  web/a.ts:5"]; r.silent "nothing is named"
      let r ← n.run ["show", "deep"]; r.code? 0; r.says ["web/a.make.deep@407:21"]
      let r ← n.run ["show", "check"]; r.code? 0 "one that stands for itself is meant first"; r.says ["web/b.check  web/b.ts:1", "Inside of a function too:\n  web/a.make.check@3:3  web/a.ts:2"]
      let r ← n.run ["show", "make.check"]; r.code? 0; r.says ["web/a.make.check@3:3  web/a.ts:2-3\n2\t  /** Checks it. */"]; r.silent "web/b.check"
      let r ← n.run ["show", "web/a.ts:3"]; r.says ["web/a.make.check@3:3"]; r.silent "n++"
      let r ← n.run ["show", "web/a.ts:410"]; r.code? 0 "of a short one all is shown"; r.says ["web/a.short"]; r.silent "web/a.short.one"
    n.case "outline opens a function" do
      let r ← n.run ["outline", "web/a.ts"]; r.code? 0; r.says ["  1-409 export function make(n: number) (4 functions inside)", "  410 export const short"]; r.silent "check"
      let r ← n.run ["outline", "web/a.ts:make"]; r.code? 0
      r.says ["web/a.make  web/a.ts:1-409  4 functions right inside of it\n  2-3 function check(x: number) { return help(x); }  // Checks it.\n  4 const help", "class Box", "  407 function late()"]; r.silent "function deep() {\n"
      let r ← n.run ["outline", "web/a.ts:make", "-o", "name"]; expectEq "the names" (r.out.splitOn "\n") ["web/a.make.check@3:3", "web/a.make.help@4:16", "web/a.make.Box@5:3", "web/a.make.late@407:3", ""]
      let r ← n.run ["outline", "web/a.ts:make", "--max", "2"]; r.says ["… and ", "more: mitos outline web/a.ts:"]
      let r ← n.run ["outline", "web/a.ts:6-409"]; r.code? 0; r.says ["1 function right inside of it in these lines\n  407 function late()"]
      let r ← n.run ["outline", "web/a.ts:gone"]; r.code? 1; r.says ["web/a.ts declares no gone"]
    n.case "lines without a file, of one file" do
      let r ← n.runGiven "3:  function check(x\n4-  const help\n407:  function late\n" ["at", "web/a.ts"]; r.code? 0
      r.says ["web/a.ts\n  2-3 make.check@3:3  @ 3\n  407 make.late@407:3"]; r.silent "no `file:line`"
    n.case "a very long answer says which questions are shorter" do
      let r ← n.run ["ask", "lib.target", "--back"]; r.code? 0
      r.says ["next: shorter: one step: `mitos ask lib.target --back --direct`; one name: `mitos ask lib.", " --to lib.target`; one folder: `mitos ask lib.target --back --in lib`"]
      let r ← n.run ["ask", "lib.Keep"]; r.code? 0; r.silent "shorter:"
    -- A library of C++ in a folder of its own, since not each machine has the one of its Clang.
    let lib ← c.project "cxx-lib" [("vector.h", "namespace std { template <class T> struct vector { void push_back(T x) { last = x; } unsigned long size() { return 1; } T last; }; }\n")]
    let k ← c.project "cxx" [("k/a.cpp", s!"#include \"{lib.dir}/vector.h\"\nstatic int near_(int x) \{ return x; }\nint start(std::vector<int> &v) \{ v.push_back(near_(1)); return (int)v.size(); }\n")]
    k.case "what has no file is a number, and stands in no folder" do
      let r ← k.run ["ask", "start", "--in", "k"]; r.code? 0; r.says ["what does it reach in k: 1 name\n", "k.near_", "names more have no file in this repository, such as std."]; r.silent "  std."
      let r ← k.run ["ask", "start"]; r.code? 0; r.says ["  std.vector.push_back"]; r.silent "no file in this repository"
    let s ← c.project "sides" [("go.mod", "module x.test/shop\n\ngo 1.24\n"), ("main.go", "package main\n\nimport \"net/http\"\n\nfunc list(w http.ResponseWriter, r *http.Request) { load() }\n\nfunc load() {}\n\nfunc main() { http.HandleFunc(\"GET /api/list\", list) }\n"),
      ("web/app.ts", "export function show() { return fetch(\"/api/list\"); }\n"), ("web/tsconfig.json", "{ \"compilerOptions\": { \"strict\": true } }\n")]
    s.case "the pages beside a server that take too long open only what goes over HTTP" do
      let r ← s.runWith #[("MITOS_OTHER_SIDE_MS", some "0")] ["ask", "shop.load", "--back"]; r.code? 0 "without the pages"
      r.says ["shop.list", "over HTTP", "the walk through ts failed: it did not end in time", "--lang typescript"]; r.silent "app.show"; r.silent "nobody read"; r.silent "repair what the reader misses"
      expect "the part without HTTP is as whole as before" (has r.out "missing: none") r.show
      let r ← s.run ["ask", "shop.load", "--back"]; r.code? 0 "and then with them"; r.says ["app.show  web/app.ts:1"]; r.silent "did not end in time"
    -- Each side alone says "none", and the other one has a use.
    let q ← c.project "cgo" [("go.mod", "module x.test/app\n\ngo 1.25\n"), ("run.c", "extern void Save(void);\nint twice(int x) { return 2 * x; }\nint once(int x) { return x; }\nvoid run(void) { Save(); }\n"),
      ("main.go", "package main\n\n// void run(void);\n// int twice(int);\nimport \"C\"\n\n//export Save\nfunc Save() {}\n\nfunc twice() int { return int(C.twice(2)) }\n\nfunc main() { C.run(); twice() }\n")]
    q.case "Go and C name each other by a symbol" do
      let r ← q.run ["uses", "app.Save"]; r.code? 0; r.says ["missing: can be", "run.c has the word Save, and no reader says anything of it", "run.c:4  void run(void) { Save(); }"]
      let r ← q.run ["uses", "app.twice"]; r.code? 0 "no export"; r.says ["app.main", "missing: none"]
      let r ← q.run ["uses", "twice", "--lang", "c"]; r.code? 0 "of C"; r.says ["missing: can be", "main.go:10  func twice() int { return int(C.twice(2)) }"]
      let r ← q.run ["uses", "once", "--lang", "c"]; r.code? 0 "nobody"; r.says ["nobody", "missing: none"]
      -- C that stands in the comment before `import "C"`, with a function that only Go calls.
      q.write "own.go" "package main\n\n/*\n#cgo CFLAGS: -DN=1\n#cgo nocallback half\nextern void Save(void);\nvoid keep(void) { Save(); }\nstatic int half(int x) {\n  return x / 2;\n}\n*/\nimport \"C\"\n\nfunc own() int { C.keep(); return int(C.half(2)) }\n"
      let r ← q.run ["ask", "app.own", "--to", "app.Save", "--use", "grpc"]; r.code? 0 "through a comment"; r.says ["yes, in", "own.go:7"]
      let r ← q.run ["uses", "half", "--lang", "c"]; r.code? 0 "a static one"; r.says ["own.go:14"]
    let g ← c.project "onlyGo" [("go.mod", "module x.test/app\n\ngo 1.25\n"), ("a.go", "package main\n\n/*\nvoid run(void);\n*/\nimport \"C\"\n\n//export Save\nfunc Save() {}\n\nfunc start() { C.run() }\n\nfunc main() { start() }\n"),
      ("c.go", "package main\n\n/*\nextern void Save(void);\nvoid run(void) { Save(); }\n*/\nimport \"C\"\n")]
    g.case "C in a Go file, and no file of C" do
      let r ← g.run ["ask", "app.start", "--to", "app.Save"]; r.says ["not known", "c.go has C in it (import \"C\"), and it is not read since the project has no file of C"]
    -- C names a function of Go only by a symbol that Go gives it.
    let h ← c.project "brokenC" [("go.mod", "module x.test/app\n\ngo 1.25\n"), ("main.go", "package main\n\n// int twice(int);\nimport \"C\"\n\n//export Save\nfunc Save() {}\n\nfunc hidden() {}\n\nfunc other() {}\n\nfunc main() { hidden(); other(); C.twice(1) }\n"),
      ("c/lost.c", "#include \"made.h\"\nvoid lost(void) { ANY(); }\n"), ("c/twice.c", "int twice(int x) { return 2 * x; }\n")]
    h.case "C that does not compile opens only what it can name in Go" do
      for q in [["uses", "app.hidden"], ["ask", "app.hidden", "--back", "--direct"]] do let r ← h.run q; r.code? 0; r.says ["missing: none"]; r.silent "does not compile"
      for n in ["app.Save", "twice"] do let r ← h.run ["ask", n, "--back", "--direct"]; r.says ["missing: can be", "c/lost.c:1 it does not compile"]
      -- A name for the linker gets to a symbol that C has no word for.
      h.write "c/asm.c" "#include \"made.h\"\nextern void f(void) __asm__(\"main.hidden\");\nvoid run(void) { f(); }\n"
      let r ← h.run ["ask", "app.hidden", "--back", "--direct"]; r.says ["missing: can be", "c/asm.c:1 it has __asm__ and does not compile"]; r.silent "c/lost.c"
      let r ← h.run ["ask", "app.other", "--back", "--direct"]; r.code? 0; r.says ["missing: none"]
    h.case "Go that does not compile can name each function of C" do
      h.write "bad/bad.go" "package bad\n\nfunc broken() { missing() }\n"
      let r ← h.run ["ask", "twice", "--back", "--direct"]; r.says ["missing: can be", "bad does not compile"]
    let o ← c.project "overloads" [("a.h", "struct T {\n  int check(int a, int b);\n  int check(int a) { return a; }\n  bool eager = false;\n  T();\n};\n"),
      ("a.cpp", "#include \"a.h\"\nint T::check(int a, int b) { return check(a) + b; }\nT::T() {}\nint main() { T t; return t.check(1, 2); }\n")]
    o.case "two methods of C++ with one name" do
      let r ← o.run ["ask", "T.check", "--back"]; r.code? 0; r.says ["2 things are named T.check. Here is each.", "T.check@a.cpp:2", "T.check@a.h:3", "main  a.cpp:4"]; r.silent "a stored function"
      let r ← o.run ["uses", "T.eager"]; r.code? 0; r.says ["a.h:4   bool eager = false;"]; r.silent "a.cpp:4"
    -- As in a fresh clone: the build makes a header, and nobody has run it. Two such files in one folder are a case of its own.
    let b ← c.project "unbuilt" [("lib.c", "#include \"made.h\"\nstatic int secret(int x) { return x; }\nint step(int x) { return secret(x); }\n"), ("other.c", "#include \"made.h\"\nint two(void) { return 2; }\n"),
      ("main.c", "#include <unistd.h>\n#include <sys/syscall.h>\nint step(int);\nstruct h { void (*cb)(void); };\nstatic void timer(void) {}\nstatic struct h t = { timer };\nvoid info(void) { syscall(SYS_sysinfo, &t); }\n" ++
        "long shut(int fd) { return syscall(SYS_close, fd); }\nint main(void) { info(); shut(3); return step(1); }\n")]
    b.case "C before its build" do
      let r ← b.run ["ask", "main", "--to", "secret"]; r.code? 0; r.says ["yes, in 2 steps", "lib.c:3"]
      let r ← b.run ["uses", "step"]; r.code? 0; r.says ["main.c:9", "lib.c:1 it does not compile: 1:10: fatal error: 'made.h' file not found. If the build of the project makes this file, build it once"]
      let r ← b.run ["ask", "two", "--to", "secret"]; r.says ["not known"]
      -- Each system call is a function of its own.
      let r ← b.run ["ask", "shut", "--to", "timer"]; r.says ["no, unless"]
      -- The address of `t` goes to the system, and `t` has the function. Nobody can read whether it runs that.
      let r ← b.run ["ask", "info", "--to", "timer"]; r.says ["yes, only if a library runs what it was given, in 1 step"]
      -- Only this file can set `mine`, and it does not. What a library gets the address of is open. `realloc` behind a pointer keeps nothing.
      b.write "null.c" "#include <stdlib.h>\nextern void fill(void *);\nstatic void (*mine)(void);\nstatic void (*theirs)(void);\nstatic void *(*more)(void *, size_t) = realloc;\nvoid used(void) {}\nvoid give(void *p) { fill((void *)used); fill(&theirs); more(&theirs, 8); }\nvoid one(void) { if (mine) mine(); }\nvoid two(void) { if (theirs) theirs(); }\nvoid three(void *p) { more(p, 8); }\n"
      let r ← b.run ["ask", "one", "--to", "used", "--json"]; r.says ["\"leads\": \"no\""]
      let r ← b.run ["ask", "one", "--direct"]; r.says ["missing: none by name; what is called as a value at null.c:8 is not looked at"]
      let r ← b.run ["ask", "used", "--direct"]; r.silent "called as a value"
      let r ← b.run ["ask", "two", "--to", "used", "--json"]; r.silent "\"leads\": \"no\""
      let r ← b.run ["ask", "three", "--to", "used", "--json"]; r.says ["\"leads\": \"no\""]
    -- As in redis: make writes a file that it includes, also if it only has to say what it would do.
    let w ← c.project "selfmade" [("Makefile", "all: main.o\nmain.o: main.c\n\tcc -c main.c\nMakefile.dep:\n\trm -f Makefile.dep; date +%N > Makefile.was; printf '\\043 %s\\n' \"$$(cat Makefile.was)\" > Makefile.dep\n-include Makefile.dep\n"),
      ("Makefile.dep", "# mine\n"), ("main.c", "void step(void) {}\nint main(void) { step(); return 0; }\n")]
    w.case "a question does not change the files of make" do
      let r ← w.run ["ask", "main", "--to", "step"]; r.code? 0; r.says ["yes"]
      let r ← w.run ["uses", "step"]; r.code? 0; r.says ["missing: none"]
      expectEq "the file is as it was" (← IO.FS.readFile (w.dir / "Makefile.dep")) "# mine\n"
    let lean := [("lean-toolchain", ← IO.FS.readFile (c.cli / "lean-toolchain")), (".gitignore", ".lake/\nlake-manifest.json\n"), ("lakefile.toml", "name = \"toy\"\ndefaultTargets = [\"T\"]\n[[lean_lib]]\nname = \"T\"\n"),
      ("T.lean", "import T.A\nimport T.B\nimport T.C\nimport T.D\n"), ("T/A.lean", "def two : Nat := 2\n"), ("T/B.lean", "import T.A\ntheorem is : two = 2 := rfl\n"), ("T/C.lean", "def A.said := 1\nnamespace A\ndef near := said\nend A\ndef far (said : Nat) :=\n  said +\n  A.said + said\n"), ("T/D.lean", "def third := 1\n")]
    let l ← c.project "stale" lean
    l.case "a variable with the same word is no use" do
      discard <| must l.dir "lake" #["build"]
      let r ← l.run ["uses", "A.said"]; r.code? 0; r.says ["A.near  T/C.lean:3   def near := said", "far  T/C.lean:7   A.said + said"]; r.silent "and 6"; r.silent "T/C.lean:5"
      let r ← l.run ["uses", "A.said", "-o", "line"]; expectEq "two lines" (outs r).length 2
    l.case "what no chosen start comes to, by its kind" do
      l.append "T/A.lean" "def sample := 3\n#guard sample == 3\ndef alone := 4\n"
      discard <| must l.dir "lake" #["build"]
      let r ← l.run ["unused", "T", "--lang", "lean", "--from", "fa*"]; r.code? 0
      r.says ["1 name, 1 line: theorems\n  is  T/B.lean:2", "1 name, 1 line: only an example, a `#guard` or a command uses them\n  sample  T/A.lean:2", "the rest", "  alone  T/A.lean:4"]; r.silent "  A.said "
      r.silent "doc comment"
      -- A theorem with a comment is a promise, so it is used and so is all that it needs. A word in the comment of a `def` says nothing.
      l.append "T/A.lean" "def base := 5\ntheorem helper : base = 5 := rfl\n/-- It is five. -/\ntheorem promise : base = 5 := helper\n/-- No theorem or instance. -/\ndef noted := 6\n"
      discard <| must l.dir "lake" #["build"]
      let r ← l.run ["unused", "T", "--lang", "lean", "--from", "fa*"]; r.code? 0
      r.says ["1 theorem with a doc comment counts as used. --all names them", "  noted  T/A.lean:9", "1 name, 1 line: theorems\n  is  "]; for n in ["promise", "helper", "base"] do r.silent s!"  {n}  "
      let r ← l.run ["unused", "T", "--lang", "lean", "--from", "fa*", "--all"]; r.says ["counts as used:\n  promise  T/A.lean:7"]
      let r ← l.run ["unused", "T", "--lang", "lean", "--from", "fa*", "--json"]; r.says ["\"promises\": [{\"name\": \"promise\""]
      let r ← l.run ["unused", "T", "--lang", "lean"]; r.says ["  noted  "]
      let r ← l.run ["unused", "T", "--lang", "lean", "--from", "nobody*"]; r.code? 1; r.says ["no name fits nobody*"]
      let r ← l.run ["unused", "T", "--lang", "lean"]; r.silent "theorems"
    l.case "files that changed and do not have the word are one reason" do
      discard <| must l.dir "lake" #["build"]
      for f in ["C", "D"] do l.append s!"T/{f}.lean" "def more := 2\n"
      let r ← l.run ["uses", "two"]; r.code? 0
      r.says ["missing: can be, for this reason", "files is not built as the source is now, and none of them has the word two. There only a macro", "is  T/B.lean:2"]; r.silent "T/C.lean"
      l.append "T/D.lean" "def four := two + two\n"
      let r ← l.run ["uses", "two"]; r.code? 0; r.says ["missing: can be, for 2 reasons", "? T/D.lean changed since it was built", "T/D.lean:3  def four := two + two"]
      let r ← l.run ["uses", "two", "--json"]; r.says ["\"open_by\"", "\"rule\": \"not-built\"", "\"by\": \"lean: "]

end CliTest.Suite
