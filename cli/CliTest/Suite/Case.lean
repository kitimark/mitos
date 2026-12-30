module

public import CliTest.Kit
public import Cli.Case.Run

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
        expect s!"{e.fileName} has a question and a truth" (stepsOf ((fs.find? (·.path == "case")).elim [] (·.lines))).isOk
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
    group "names of the standard packages of Go" do
      expectEq "a method" (goNames ["net/http"] "pkg net/http, method (*Client) Do(*Request) error\npkg net, func Dial") ["net", "http", "Client", "Do", "Request"]
      expectEq "for one system" (goNames ["net/http"] "pkg net/http (linux-386), const StatusOK = 200") ["net", "http", "StatusOK"]
    let p ← c.project "trial" [("a/go.mod", "module a\n\ngo 1.21\n"), ("a/b.go", "package main\n\nfunc h() {}\n"),
      ("a/a.go", "package main\n\nimport \"os/exec\"\n\nfunc main() { g() }\n\nfunc g() { f(exec.Command(\"a\")) }\n\nfunc f(x any) { panic(1) }\n"),
      ("a/case", "ask: mitos uses f --use grpc\nsays: a.g  a.go:7\nlacks: 5 main\ntruth: go run .\nshows: main.g\nexit: 1\n")]
    p.case "nothing runs without --run" do
      let r ← p.run ["trial", "check", "a"]; r.code? 3
      r.says ["NOTHING WAS RUN", "  go run ."]; r.silent "READY"; r.silent "panic: 1\n"
    p.case "a script, and settings of Git from outside" do
      p.write "a/t.sh" "#!/bin/sh\nexit 1\n"; p.edit "a/case" "truth: go run .\nshows: main.g" "truth: ./t.sh"
      let o ← IO.Process.output { cmd := p.mitos.toString, args := #["trial", "check", "a", "--run"], cwd := some p.dir, env := #[("GIT_WORK_TREE", some "/x")] }
      expect "it is run as a program, in a repository of its own" (o.exitCode == 0) (o.stdout ++ o.stderr)
    p.case "signs that move the cursor" do
      p.write "report.txt" "== \x1b[2Jx.go\nf\n== case\nask: mitos rules\n"
      let r ← p.run ["trial", "check", "report.txt"]; r.code? 1; r.silent "\x1b"
    p.case "a link to a folder is not followed" do
      discard <| must p.dir "ln" #["-s", ".", "a/x"]
      let r ← p.run ["trial", "check", "a"]; r.code? 1; r.says ["x is a link"]
    p.case "a case that is ready" do
      let r ← p.run ["trial", "check", "a", "--run"]; r.code? 0
      r.says ["$ mitos uses f --use grpc", "[so it is] it prints: a.g  a.go:7", "[so it is] it does not print: 5 main", "[so it is] it ends with 1", "READY", "Nothing was sent"]
      let text := (((r.out.splitOn "the text to share:\n\n").getD 1 "").splitOn "\nNothing was sent").headD ""
      expect "the text has each file" (["== a.go", "== b.go", "== case", "== go.mod"].all (has text ·)) text
      p.write "report.txt" text
      let r ← p.run ["trial", "check", "report.txt"]; r.code? 3 "a text of somebody else"
      r.says ["== a.go", "  mitos uses f --use grpc\n  go run .", "NOTHING WAS RUN"]; r.silent "$ go run ."; r.silent "panic: 1\n"; r.silent "READY"
      let r ← p.run ["trial", "check", "report.txt", "--run"]; r.code? 0 "from the text alone"; r.says ["READY"]; r.silent "the text to share"
      expectEq "the user's folder stays" (← p.git #["status", "--short"]) "?? report.txt\n"
    p.case "what the case says is not so" do
      p.edit "a/case" "says: a.g  a.go:7" "says: a.g  a.go:8"
      let r ← p.run ["trial", "check", "a", "--run"]; r.code? 1; r.says ["[NOT SO] it prints: a.g  a.go:8", "NOT READY"]; r.silent "the text to share"
    p.case "the truth is not so" do
      p.edit "a/case" "exit: 1" "exit: 0"
      let r ← p.run ["trial", "check", "a", "--run"]; r.code? 1; r.says ["[NOT SO] it ends with 0", "NOT READY"]; r.silent "the text to share"
    p.case "a private word" do
      p.edit "a/b.go" "func h()" "func h() {}\nfunc billing()"
      let r ← p.run ["trial", "check", "a", "--run"]; r.code? 1
      r.says ["[refused] b.go:4 has the word billing", "nothing was run"]; r.silent "$ mitos"; r.silent "the text to share"
    p.case "a name of a package that is not imported" do
      p.edit "a/a.go" "\"os/exec\"" "\"os\""
      let r ← p.run ["trial", "check", "a", "--run"]; r.code? 1; r.says ["a.go:7 has the word exec"]
    p.case "a link to a file outside" do
      discard <| must p.dir "ln" #["-s", "/etc/hosts", "a/x"]
      let r ← p.run ["trial", "check", "a", "--run"]; r.code? 1; r.says ["x is a link"]
    p.case "no question" do
      p.remove "a/case"
      let r ← p.run ["trial", "check", "a", "--run"]; r.code? 1; r.says ["it has no file `case`"]

end CliTest.Suite
