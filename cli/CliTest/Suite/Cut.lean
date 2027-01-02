module

public import CliTest.Kit
import Cli.RuleBook

public section

/-! A part of a project with too many values: what was found stays, each answer says that it is not all, and the other parts do not notice. -/

namespace CliTest.Suite

/-- So many steps that no other group is solved with it (`Ir.Rows.apart`). -/
private def large : String :=
  "type Node = { run: () => void; next?: Node };\nconst leaf = () => show();\nfunction show() {}\nexport function never() {}\nexport function start() { f0({ run: leaf }); }\n" ++
    String.join ((List.range 400).map fun i => s!"function f{i}(n: Node) \{ const m: Node = \{ run: leaf }; m.next = n; n.next = m; m.run(); n.next?.run(); {if i == 399 then "" else s!"f{i + 1}(m);"} }\n")

def cut_ : Suite where
  name := "Cut"
  run c := do
    let p ← c.project "parts" [("go.mod", "module x.test/shop\n\ngo 1.24\n"),
      ("app/app.go", "package app\n\ntype Saver interface{ Save() }\ntype Disk struct{}\n\nfunc (Disk) Save() { write() }\n\nfunc write() {}\n\nfunc Run(s Saver) { s.Save() }\n\nfunc Start() { Run(Disk{}) }\n\nfunc Lonely() {}\n"),
      ("tsconfig.json", "{ \"compilerOptions\": { \"strict\": true }, \"include\": [\"web\", \"other\"] }\n"), ("web/big.ts", large), ("other/small.ts", "export function one() { return two(); }\nfunction two() { return 2; }\nexport function lost() {}\n")]
    let says := Cli.Book.tooMany
    let few := #[("MITOS_FACTS", some "2000")]
    p.case "without a limit that is met, each part has its whole answer" do
      let r ← p.run ["ask", "big.show", "--back"]; r.code? 0; r.says ["402 names", "web/big.leaf", "web/big.f0"]; r.silent says
      let r ← p.run ["ask", "big.start", "--to", "big.never"]; r.code? 0; r.says ["? no"]
    p.case "the part that is too large says what was found, and that it is not all" do
      let r ← p.runWith few ["ask", "big.start"]; r.code? 0; r.says ["missing: can be: " ++ says ++ " (stopped after 2000), so only what was found until then is shown", "web/big.f0", "next: `mitos ask web/big.start --direct` needs no values", "MITOS_FACTS"]; r.silent "shorter:"
      let r ← p.runWith few ["ask", "big.show", "--back"]; r.code? 0; r.says ["missing: can be: " ++ says, "next: `mitos uses web/big.show` needs no values"]; r.silent "missing: none"; r.silent "\n  fits"
      let r ← p.runWith few ["ask", "big.show", "--back", "--all"]; r.code? 0; r.says [says, "web/big.leaf"]; r.silent "missing: none"
      let r ← p.runWith few ["ask", "big.start", "--to", "big.never"]; r.code? 0; r.says ["? not known", says]; r.silent "? no,"
      let r ← p.runWith few ["ask", "big.start", "--to", "big.f1"]; r.code? 0; r.says ["? yes"]
    p.case "in JSON that is one reason, and not one for each name" do
      let r ← p.runWith few ["ask", "big.start", "--json"]; r.code? 0
      let j ← IO.ofExcept (Lean.Json.parse r.out)
      let why ← IO.ofExcept (j.getObjValAs? (Array String) "open_because")
      expectEq "once" (why.toList.filter fun w => (w.splitOn says).length > 1).length 1
      expectEq "no answer is complete" (j.getObjValAs? Bool "complete").toOption (some false)
    p.case "the other parts do not notice" do
      for args in [["ask", "small.two", "--back"], ["ask", "small.one"], ["ask", "small.one", "--to", "small.lost"], ["ask", "app.write", "--back"], ["ask", "app.Start", "--to", "app.Lonely"]] do
        let r ← p.runWith few args; r.code? 0; r.silent says
        expectEq s!"{args}" r.out (← p.run args).out
    p.case "who names what needs no values" do
      for args in [["uses", "big.show"], ["unused", "."]] do
        let r ← p.runWith few args; r.code? 0; r.silent says
        expectEq s!"{args}" r.out (← p.run args).out
    p.case "what a change can reach is not all either" do
      p.edit "web/big.ts" "function show() {}" "function show() { return; }"
      let r ← p.runWith few ["impact", "--all"]; r.code? 0; r.says ["NOT KNOWN, for 2 reasons", "can still fail:\n  ? " ++ says]
      let r ← p.run ["impact", "--all"]; r.code? 0; r.silent says
    p.case "one program of Go that is too large" do
      let few := #[("MITOS_FACTS", some "12")]
      let r ← p.runWith few ["ask", "app.Start", "--lang", "go"]; r.code? 0; r.says [says, "app.Run"]
      let r ← p.runWith few ["ask", "app.Start", "--to", "app.Lonely", "--lang", "go"]; r.code? 0; r.says ["not known", says]

end CliTest.Suite
