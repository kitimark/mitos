module

public import CliTest.Suite.Grpc

public section

/-! The first commands in a Go project, on a computer without Lean. -/

namespace CliTest.Suite

/-- Run with only these programs on `PATH`. -/
private def Project.only (p : Project) (c : Context) (tools : List String) (args : List String) : IO Ran := do
  let bin := c.tmp / s!"bin-{"-".intercalate tools}"
  unless ← bin.pathExists do
    IO.FS.createDirAll bin
    for t in tools do
      let at_ := (← must c.tmp "sh" #["-c", s!"command -v {t}"]).trimAscii.copy
      discard <| must c.tmp "ln" #["-s", at_, (bin / t).toString]
  let r ← exec p.dir "env" (#[s!"PATH={bin}", p.mitos.toString] ++ args)
  return { r with command := s!"mitos {" ".intercalate args}, with only {tools}" }

private def doctor (c : Context) (p : Project) : CheckM Unit := do
  p.case "doctor in a Go project needs no Lean" do
    let r ← Project.only p c ["git", "go"] ["doctor"]
    r.says ["go version go", "3 Go modules", "gRPC operation", "All of the Go code could be read"]
    for part in ["`lean`", "Lake", "Lean file"] do r.silent part
  p.case "doctor names Go code that cannot be read" do
    p.append "status/internal/handler/status.go" "\nvar broken int = \"text\"\n"
    let r ← Project.only p c ["git", "go"] ["doctor"]
    r.says ["could not be read", "status/internal/handler does not compile"]; r.silent "All of the Go code"
  p.case "doctor names a tool that is missing, and what it stops" do
    let r ← Project.only p c ["git"] ["doctor"]; r.code? 1 "no Go"
    r.says ["`go` does not run here, so `mitos ask` about Go cannot answer", "https://go.dev/dl"]; r.silent "`lean`"
    p.write "lean-toolchain" "x\n"; p.write "lakefile.toml" "name = \"a\"\n"
    let r ← Project.only p c ["git"] ["doctor"]; r.code? 1 "no Lean in a project with both"
    r.says ["`lean` does not run here, so `mitos checks` and `mitos ask` about Lean cannot answer", "Install Lean"]
    -- Nothing says that somebody asks about the Go code.
    r.silent "`go`"
    p.write "mitos.toml" "use = [\"grpc\"]\n"
    let r ← Project.only p c ["git"] ["doctor"]; r.code? 1 "both are missing"; r.says ["`go` does not run", "`lean` does not run"]

/-- The lines that say something to `mitos`. -/
private def rows (p : Project) : IO (List String) := return ((← p.read "mitos.toml").splitOn "\n").filter fun l => l != "" && !l.startsWith "#"

private def setup (c : Context) (p : Project) : CheckM Unit := do
  p.case "after setup in a Go project a question needs no --use" do
    -- A script of CI that checks nothing, as in etcd.
    p.write "scripts/flaky.sh" "echo 1\n"
    p.write ".github/workflows/ci.yml" "jobs:\n  t:\n    steps:\n      - run: ./scripts/flaky.sh\n"
    let r ← Project.only p c ["git", "go"] ["setup"]; r.code? 0; r.says ["written  mitos.toml", "All of the Go code could be read"]
    let toml ← p.read "mitos.toml"
    expect "it turns gRPC on" ((← rows p).contains "use = [\"grpc\"]") toml
    expect "it has no list that looks useful" (!(← rows p).contains "[[check]]" && !has toml "flaky") toml
    expect "it says why" (has toml "`mitos checks` does not follow the build of Go") toml
    for part in ["Lake", "Lean", "lake"] do expect s!"no word of {part}" (!has toml part) toml
    let r ← Project.only p c ["git", "go"] ["ask", "Status/Check", "--back"]; r.code? 0 "a question"
    r.says ["missing: none", "checkout/cmd/checkout.main"]
    let r ← Project.only p c ["git", "go"] ["doctor"]; r.code? 0 "doctor"
    r.says ["mitos.toml lists no check"]
    -- The row of the comment works as it stands.
    let _ :: row := ((toml.splitOn "\n").dropWhile (· != "#   [[check]]")).take 4 | throw (.userError s!"no example in {toml}")
    p.write "mitos.toml" ((toml.replace "draft = true\n" "").replace "ignore = []" "ignore = [\"scripts/flaky.sh\"]" ++
      "[[check]]\n" ++ "\n".intercalate (row.map fun l => (l.drop 4).copy) ++ "\n")
    let j ← p.answer 0 ["checks", "status/internal/handler/status.go"]
    expectEq "the check of the comment" (← (← items j "checks").mapM (text · "run")) ["go test ./..."]
  p.case "setup sees which languages and protocols are there" do
    let using_ (files : List (String × String)) : IO String := do
      for f in (← p.git #["ls-files"]).splitOn "\n" do if f != "" && (← (p.dir / f).pathExists) then p.remove f
      for f in ["mitos.toml", "go.mod", "lean-toolchain", "lakefile.toml"] do if ← (p.dir / f).pathExists then p.remove f
      for (f, t) in files do p.write f t
      discard <| p.run ["setup"]
      return ((← rows p).find? (·.startsWith "use")).getD "none"
    let lean := [("lean-toolchain", ← IO.FS.readFile (c.cli / "lean-toolchain")), ("lakefile.toml", "name = \"a\"\n")]
    let mod (line : String) := ("go.mod", s!"module x\n\nrequire (\n\t{line}\n)\n")
    let asked (use : String) : IO (Ran × String) := do
      p.write "go.mod" "module x\n"; if ← (p.dir / "mitos.toml").pathExists then p.remove "mitos.toml"
      let r ← p.run ["setup", "--use", use]
      if ← (p.dir / "mitos.toml").pathExists then return (r, ((← rows p).find? (·.startsWith "use")).getD "none")
      return (r, "no file")
    let (r, use) ← asked "go"; r.code? 0 "setup --use go"; expectEq "setup --use go" use "use = [\"grpc\"]"
    let (r, use) ← asked "typescript"; r.code? 0 "setup --use typescript"; expectEq "setup --use typescript" use "use = [\"grpc\"]"
    let (r, use) ← asked "rust"; r.code? 1 "setup --use rust"; r.says ["Mitos has `grpc` for Go"]; expectEq "nothing is written" use "no file"
    p.write "mitos.toml" "use = [\"go\"]\n"
    let r ← p.run ["setup", "--use", "lean"]; r.says ["kept     mitos.toml", "It has no \"lean\" in `use`"]; r.silent "no \"grpc\""
    expectEq "Go without gRPC" (← using_ [("go.mod", "module x\n")]) "use = [\"grpc\"]"
    expectEq "Lean" (← using_ lean) "use = [\"lean\"]"
    expect "Lean has its list" ((← rows p).contains "[[check]]")
    expectEq "Lean with a small Go program" (← using_ (mod "google.golang.org/grpc v1.0.0 // indirect" :: lean)) "use = [\"lean\"]"
    expectEq "Lean with Go and gRPC" (← using_ (mod "google.golang.org/grpc v1.0.0" :: lean)) "use = [\"lean\", \"grpc\"]"
    expect "it says which build is not followed" (has (← p.read "mitos.toml") "follows Lake and not the build of Go")
    expectEq "neither" (← using_ [("a.txt", "")]) "none"
    expect "and says so" (has (← p.read "mitos.toml") "Mitos reads Go, Lean, TypeScript and JavaScript, and none of them is here")

/-- A question before anybody wrote a `mitos.toml`. -/
private def unsaid (c : Context) : CheckM Unit := do
  let go := [("go.mod", "module x.test/app\n\ngo 1.25\n"), ("main.go", "package main\n\nfunc main() { save() }\n\nfunc save() {}\n")]
  let lean := [("lean-toolchain", ← IO.FS.readFile (c.cli / "lean-toolchain")), (".gitignore", ".lake/\nlake-manifest.json\n"),
    ("lakefile.toml", "name = \"toy\"\ndefaultTargets = [\"A\"]\n[[lean_lib]]\nname = \"A\"\n"), ("A.lean", "def two : Nat := 2\n")]
  let below (d : String) (fs : List (String × String)) := fs.map fun (f, t) => (s!"{d}/{f}", t)
  let line := "no mitos.toml says what to read"
  let p ← c.project "both" (go ++ below "proofs" lean ++ [("docs/find.js", "function find(x) { return hit(x); }\nfunction hit(x) { return x; }\n")])
  let q (tools args : List String) := Project.only p c tools args
  p.case "each language that is here, also if the tool of another one is missing" do
    let r ← q ["git", "go"] ["uses", "save"]; r.code? 0
    -- Go alone declares the name, and no code of another language can use it. So nobody has to hear of a reader that did not start.
    r.says ["1 user", "missing: none", "app.main  main.go:3"]
    -- That it builds a reader is said the first time on a machine, whichever suite comes first.
    expectEq "and nothing is said" ((r.err.splitOn "\n").filter fun l => l != "" && !l.startsWith "mitos: building the reader") []
    for f in ["docs", "proofs"] do
      let r ← q ["git", "go"] ["uses", "save", "--in", f]; r.code? 0; r.says [s!"app.save (main.go:5), who uses it in {f}: nobody", "missing: none"]
    -- A walk has no such limit, so there the line is as it was.
    let r ← q ["git", "go"] ["ask", "save", "--back"]; r.code? 0
    r.says [s!"{line}, so this took Go, TypeScript or JavaScript, Lean (`use = [\"grpc\", \"lean\"]`). Not read: TypeScript or JavaScript (its reader failed, see `mitos doctor`), Lean (its reader failed, see `mitos doctor`).\n"]
    r.silent "Here too"
    -- The line is on stderr, so the answer is the same as with `--use`, also for a program.
    for more in [[], ["--json"]] do
      let s ← q ["git", "go"] (["uses", "save", "--use", "go", "--use", "lean"] ++ more)
      s.silent line; expectEq s!"the same answer {more}" ((← q ["git", "go"] (["uses", "save"] ++ more)).out) s.out
    let r ← q ["git", "go"] ["uses", "hit"]; r.code? 1 "no Node"; r.says ["it is not known if anything is named hit", "this needs `node`"]
    let r ← q ["git", "go"] ["uses", "two"]; r.code? 1 "no Lean"; r.says ["it is not known if anything is named two", "this needs `lean`"]
  p.case "what is written wins" do
    p.write "mitos.toml" "skip = []\n"; (← q ["git", "go"] ["ask", "save", "--back"]).says [line, "app.main  main.go:3"]
    p.write "mitos.toml" "use = [\"lean\"]\n"
    let r ← q ["git", "go"] ["ask", "save", "--back"]; r.code? 1; r.silent line
    -- Only Go declares it, so Go is read all the same.
    let r ← q ["git", "go"] ["uses", "save"]; r.code? 0 "the language that has the name"; r.silent line; r.says ["app.main  main.go:3", "missing: none"]
    -- A link of the project's own needs a wire, and the languages that are here bring it.
    p.write "mitos.toml" "[[link]]\nrel = \"uses\"\nfrom = \"app.save\"\nto = \"app.main\"\n"
    let r ← q ["git", "go"] ["uses", "main"]; r.code? 0; r.says ["app.save  mitos.toml:3"]
    p.append "mitos.toml" "[[rule]]\nsays = \"s\"\nfrom = \"app.main\"\nmust = [\"app.save\"]\n"
    let r ← q ["git", "go"] ["rules"]; r.code? 0 "rules"; r.says [line, "[holds] s"]
  let p ← c.project "small" (lean ++ (List.range 20).map (fun i => (s!"B{i}.lean", "\n")) ++ below "tool" go)
  p.case "a small helper program waits until somebody asks for it" do
    discard <| must p.dir "lake" #["build"]
    let r ← p.run ["uses", "two"]; r.code? 0 "the large one"; r.says ["who uses it: nobody", "missing: none"]; r.silent "not in this answer"
    let r ← p.run ["ask", "two", "--back"]; r.code? 0 "a walk"; r.says ["so this took Lean (`use = [\"lean\"]`). Here too and not read: Go (--use grpc)."]; r.silent "The word"
    -- Who names its folder or file asks for it, also next to another one.
    for f in [["tool"], ["tool/main.go"], ["A.lean", "tool"]] do
      let r ← p.run (["ask", "two", "--back"] ++ f.flatMap (["--in", ·])); r.code? 0 s!"{f}"; r.says ["so this took Go, Lean"]; r.silent "not read"
    let r ← p.run ["ask", "two", "--back", "--in", "A.lean"]; r.code? 0 "another file"; r.says ["took Lean (", "not read: Go"]
    -- A function of Go that has the word is no use of it, and who asks may mean that.
    p.write "tool/word.go" "package main\n\nfunc word() { var two = 2; println(two) }\n"
    let r ← p.run ["uses", "two"]; r.code? 0 "the word"; r.says ["who uses it: nobody", "not in this answer: Go has the word two too, in tool/word.go (--lang go)"]
    p.write "tool/word.go" "package main\n\n// two\nfunc word() {}\n"; (← p.run ["uses", "two"]).silent "not in this answer"
    p.remove "tool/word.go"
    -- Go has the name too, in a file that is not in Git yet.
    p.write "tool/more.go" "package main\n\nfunc two() {}\n\nfunc more() { two() }\n"
    let r ← p.run ["ask", "two", "--back"]; r.code? 0 "a walk reads Lean"; r.says ["Here too and not read: Go (--use grpc). The word two is there too, in tool/more.go."]
    let r ← p.run ["uses", "two"]; r.code? 0 "both"; r.says ["2 things are named two. Here is each.", "two (A.lean:1), who uses it: nobody", "tool.two (tool/more.go:3), who uses it: 1 user", "tool.more"]
    let r ← p.run ["uses", "two", "--json"]; r.code? 0 "both as JSON"; r.says ["\"asked\": \"declaration:two\"", "\"asked\": \"code:tool.two\""]
    -- In this folder only the one of Go can be used, and the other one is named.
    let r ← p.run ["uses", "two", "--in", "tool"]; r.code? 0 "two things"; r.says ["tool.two (tool/more.go:3), who uses it in tool: 1 user", "tool.more", "not in this answer: Lean declares two too, in A.lean (--lang lean)"]
    let r ← p.run ["uses", "two", "--lang", "lean"]; r.code? 0 "one on request"; r.says ["two (A.lean:1), who uses it: nobody"]; r.silent "tool.two"
    let r ← p.run ["uses", "declaration:two", "--in", "tool"]; r.code? 0 "the one in Lean"; r.says ["nobody"]
    let r ← p.run ["uses", "tool.two"]; r.code? 0 "the one in Go"; r.says ["tool.more"]
    p.remove "tool/more.go"
    let q := Project.only p c ["git", "go"]
    let r ← q ["uses", "nothing.at.all"]; r.code? 1; r.says ["so this took Go, Lean"]
    let r ← q ["uses", "save"]; r.code? 0; r.says ["missing: none", "tool.main"]; r.silent "not read"
    let r ← q ["ask", "tool.main", "--to", "tool.s*"]; r.code? 0; r.says ["? yes"]
  let p ← c.project "unread" (go ++ [("web/w.ts", "export function w() { return v(); }\nfunction v() { return 1; }\n"), ("web/package.json", "{}\n"), ("py/a.py", "def p():\n  return save()\n"), ("py/b.py", "x = 1\n"),
    ("mixed/m.go", "package mixed\n\nfunc M() {}\n"), ("mixed/m.py", "save()\n"), ("lib/Z.lean", "def z : Nat := 1\n"), ("doc/save.md", "save\n")])
  p.case "TypeScript without a tsconfig.json is read" do
    let r ← p.run ["uses", "w.v"]; r.code? 0; r.says ["missing: none", "web/w.w  web/w.ts:1"]; r.silent "mitos:"
    let r ← p.run ["ask", "w.v", "--back"]; r.code? 0; r.says ["web/w.w", "TypeScript's type checker", "no code of Go, since this comes to no operation"]; r.silent "Python"
    let r ← p.run ["uses", "save", "--in", "web"]; r.code? 0; r.says ["nobody", "missing: none"]
  p.case "code that no reader reads is no plain none" do
    let why (f : String) := s!"{f}, and no reader says anything of it: Python (mitos has no reader for it)"
    for (args, want) in [(["--in", "py"], [why "py has code", why "py/a.py has the word save", "py/a.py:2"]), (["--in", "py/b.py"], [why "py/b.py has code"]), (["--in", "mixed"], [why "mixed/m.py has the word save"]),
        (["--in", "main.go", "--in", "py"], ["app.main", why "py has code"])] do
      let r ← p.run (["uses", "save"] ++ args); r.code? 0; r.says ("missing: can be" :: want); r.silent "missing: none"
      let r ← p.run (["ask", "save", "--back"] ++ args); r.code? 0 "ask"; r.silent "missing: none"
    -- For one step a folder in Lean has no use of a function of Go. A walk can come there.
    let r ← p.run ["uses", "save", "--in", "lib"]; r.code? 0 "another language"; r.says ["nobody", "missing: none"]
    let r ← p.run ["ask", "save", "--back", "--in", "lib"]; r.code? 0 "a walk"; r.says ["missing: can be", "lib has code, and no reader says anything of it: Lean (no lean-toolchain)"]
    let j ← p.answer 3 ["uses", "save", "--in", "py"]; openFor j (why "py has code")
    -- What is no code hides nothing, and neither does such code elsewhere.
    let r ← p.run ["uses", "save", "--in", ".", "--all"]; r.says ["app.main", why "py/a.py has the word save"]; r.silent "the repository has code"
    for args in [[], ["--in", "doc"]] do
      let r ← p.run (["uses", "save"] ++ args); r.code? 0; r.says ["missing: none"]; r.silent "Python"
  p.case "each file that nobody read counts, whatever it is and whatever is next to it" do
    p.write "both/w.go" "package both\n\n// save\n"; p.write "both/s.py" "save()\n"
    for f in ["a.jl", "b.pl", "X.PY", "n.ipynb"] do p.write s!"odd/{f}" "save()\n"
    p.write "tools/bin/run" "#!/usr/bin/env python3\nsave()\n"; p.write "odd/a \"b\".py" "save()\n"
    for (f, names) in [("both", ["both/s.py"]), ("odd", ["odd/a.jl", "odd/b.pl", "odd/X.PY", "odd/n.ipynb", "odd/a \"b\".py"]), ("tools", ["tools/bin/run"])] do
      let r ← p.run ["uses", "save", "--in", f, "--all"]; r.code? 0; r.says ("missing: can be" :: names.map (s!"? {·} has the word save, and no reader says anything of it")); r.silent "? both/w.go"
    -- A program never sees stderr.
    let j ← p.answer 0 ["uses", "save"]
    let files ← (← items j "files_not_read").mapM (text · "file")
    for f in ["both/s.py", "odd/X.PY", "tools/bin/run", "py/a.py"] do expect s!"JSON has {f}" (files.contains f) s!"{files}"
    expectEq "and the languages" (← (← items j "not_read").mapM fun x => return (← text x "language", ← text x "why")) [("Lean", "no lean-toolchain"), ("TypeScript or JavaScript", "it does not declare the name (--lang typescript)")]
    let r ← p.run ["uses", "py*"]; r.code? 1; r.says ["A pattern stands for names that were read. It does not look in: ", "Python (mitos has no reader for it)"]
  p.case "a file with the word hides nothing if the question left it out on purpose, or goes forward" do
    p.write "mixed/m_test.go" "package mixed\n\nimport \"testing\"\n\nfunc TestM(t *testing.T) { M() }\n"
    p.write "mixed/other.go" "//go:build other\n\npackage mixed\n\nfunc Other() { N() }\n"; p.write "mixed/n.go" "package mixed\n\nfunc N() { M() }\n"
    p.write "only/only_test.go" "package only\n\n// M\n"
    for args in [["ask", "mixed.M", "--back"], ["ask", "mixed.M"], ["ask", "mixed.N"], ["uses", "mixed.M"]] do
      let r ← p.run (args ++ ["--in", "mixed"]); r.code? 0; r.says ["missing: none"]
    (← p.run ["ask", "mixed.M", "--back", "--in", "only"]).says ["missing: none", "without tests"]
    -- Any other file that has the word still counts, for who uses it.
    for args in [["ask", "mixed.N", "--back"], ["uses", "mixed.N"]] do
      let r ← p.run (args ++ ["--in", "mixed"]); r.code? 0; r.says ["missing: can be", "mixed/other.go has the word N, and no reader says anything of it"]
    -- And forward, a folder of which nobody read a file.
    let r ← p.run ["ask", "mixed.N", "--in", "py"]; r.code? 0; r.says ["missing: can be", "py has code, and no reader says anything of it: Python"]
  p.case "a translation of Qt is no TypeScript" do
    p.write "de.ts" "<?xml version=\"1.0\"?>\n<!DOCTYPE TS><TS><source>save</source></TS>\n"
    let r ← p.run ["uses", "save"]; r.code? 0; r.says ["missing: none"]; r.silent "de.ts"
  p.case "Lean that is not built" do
    p.write "lean-toolchain" (← IO.FS.readFile (c.cli / "lean-toolchain")); p.write "lakefile.toml" "name = \"p\"\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\n"
    p.write "P/A.lean" "def save := 1\ndef user := save\n"
    for f in ["P", "P/A.lean"] do
      let r ← p.run ["uses", "save", "--in", f]; r.code? 0; r.says ["missing: can be", "P/A.lean has the word save, and no reader says anything of it: it is not built", "P/A.lean:2"]
    let r ← p.run ["uses", "save"]; r.code? 0; r.says ["app.main"]
    for out in [r.out, r.err] do expect "in the answer and on stderr" (has out "The word is in files that were not read, and not in this answer: P/A.lean, it is not built") r.show
    let r ← p.run ["uses", "user"]; r.code? 1; r.says ["it is not known if anything is named user", "P/A.lean is not built, and has the word user"]
  p.case "a reader that was asked for and has no tool is always said" do
    for args in [["--use", "lean", "--use", "go"], []] do
      p.write "lean-toolchain" "x\n"; if args.isEmpty then p.write "mitos.toml" "use = [\"lean\", \"grpc\"]\n"
      -- `uses` starts only the reader of Go. A walk needs both.
      let r ← Project.only p c ["git", "go"] (["uses", "save"] ++ args); r.code? 0; r.says ["missing: none"]; r.silent "its reader failed"
      let r ← Project.only p c ["git", "go"] (["ask", "save", "--back"] ++ args); r.code? 0
      expect "in the answer" (has r.out "Not read, and not in this answer: " && has r.out "Lean (its reader failed, see `mitos doctor`)") r.show; expect "on stderr" (has r.err "Not read: " && has r.err "Lean (its reader failed") r.show
      let r ← Project.only p c ["git", "go"] (["uses", "save", "--json"] ++ args); r.says ["\"language\": \"Lean\""]
    p.write "mitos.toml" "use = [\"grpc\"]\n"
    let r ← p.run ["uses", "p", "--in", "py"]; r.code? 1; r.says ["it is not known if anything is named p", "py/a.py has the word p"]
  p.case "a folder of a language that mitos.toml does not name" do
    p.write "lean-toolchain" (← IO.FS.readFile (c.cli / "lean-toolchain")); p.write ".gitignore" ".lake/\nlake-manifest.json\n"
    p.write "lakefile.toml" "name = \"toy\"\ndefaultTargets = [\"A\"]\n[[lean_lib]]\nname = \"A\"\n"
    p.write "A.lean" "def save : Nat := 2\n"; p.write "mitos.toml" "use = [\"lean\"]\n"; discard <| must p.dir "lake" #["build"]
    let r ← p.run ["uses", "save"]; r.code? 0; r.says ["save (A.lean:1)", "missing: none"]
    -- The folder has Go and no Lean, so the name of Go is meant. The other one is named.
    for args in [["--in", "mixed"], ["--in", "main.go"], ["--in", "main.go", "--use", "grpc"]] do
      let r ← p.run (["uses", "save"] ++ args); r.code? 0
      r.says ["app.save (main.go:5)", "not in this answer: Lean declares save too, in A.lean (--lang lean)"] 
    (← p.run ["uses", "save", "--in", "mixed"]).says ["missing: can be", "mixed/m.py has the word save, and no reader says anything of it: Python (mitos has no reader for it)"]
    let r ← p.run ["uses", "app.save", "--in", "main.go", "--use", "grpc"]; r.code? 0; r.says ["app.main", "missing: none"]
    let r ← p.run ["uses", "save", "--use", "grpc"]; r.code? 0 "both are read, and nobody said which"; r.says ["2 things are named save. Here is each.", "save (A.lean:1)", "app.save (main.go:5)"]
    let r ← p.run ["ask", "app.main"]; r.code? 0 "a name of a language that mitos.toml does not name"; r.says ["app.save"]
    let r ← p.run ["uses", "gone"]; r.code? 1; r.silent "Go is here"
  p.case "a name that stands only in such code" do
    let r ← p.run ["uses", "p"]; r.code? 1; r.says ["it is not known if anything is named p", "py/a.py has the word p, and was not read: Python (mitos has no reader for it)"]; r.silent "nothing is named"
    let r ← p.run ["uses", "z"]; r.code? 1; r.says ["it is not known if anything is named z", "lib/Z.lean has the word z, and was not read: Lean (no lean-toolchain)"]
    let r ← p.run ["uses", "gone"]; r.code? 1; r.says ["nothing is named gone"]; r.silent "?"
  let p ← c.project "none" [("a.py", "x = 1\n")]
  p.case "nothing that can be read" do
    let r ← p.run ["uses", "x"]; r.code? 1; r.says ["there is nothing here that mitos reads. Not read: Python (mitos has no reader for it)."]; r.silent line

/-- What a person or an agent types first. It needs no project. -/
private def help (c : Context) : CheckM Unit := do
  let run (args : List String) := do
    let r ← exec c.tmp (c.cli / ".lake/build/bin/mitos").toString args.toArray
    return { r with command := s!"mitos {" ".intercalate args}" }
  let names := ["show", "outline", "at", "uses", "ask", "impact", "unused", "checks", "run", "rules", "setup", "doctor", "trial"]
  let all ← run ["--help"]; all.code? 0
  for n in names do group s!"{n} --help" do
    let r ← run [n, "--help"]; r.code? 0
    r.says [s!"  mitos {n}"]
    expect "it is a part of the whole help" ((r.out.trimAscii.copy.splitOn "\n\n").all (has all.out ·)) r.show
    for m in names do if m != n then r.silent s!"  mitos {m}"
    expectEq "-h, also after other words" ((← run [n, "x", "-h"]).out) r.out
  group "one line for a slip of the pen" do
    for (args, want) in [(["user", "x"], "unknown command user. Did you mean uses?"), (["callers", "x"], "There are show, outline, at, uses,"), (["uses", "x", "--dierct"], "unknown option --dierct. `mitos uses` has --signature"),
        (["ask", "x", "--bakc"], "Did you mean --back?"), (["checks", "--jsn"], "Did you mean --json?"), (["checks", "--base"], "--base needs a value"), (["doctor", "--all"], "`mitos doctor` has none"),
        (["trial", "check", "x", "--rnu"], "Did you mean --run?")] do
      let r ← run args; r.code? 1 s!"{args}"; r.says [want]
      expect s!"{args} gets one line" (r.out == "" && (r.err.splitOn "\n").length == 2) r.show

def first : Suite where
  name := "First"
  run c := do
    let p ← c.shop
    doctor c p
    setup c p
    unsaid c
    help c

end CliTest.Suite
