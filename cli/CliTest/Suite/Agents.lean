module

public import CliTest.Kit

public section

/-! The commands that an agent types while it works: what is in a file, what is around a line, a whole declaration, and who uses a name as lines for another program.
One small project has all three languages. None of it needs a build, and `uses` starts only the reader of the language that it is asked for. -/

namespace CliTest.Suite

private def files : List (String × String) := [(".gitignore", ".lake/\n"),
  ("go.mod", "module x.test/s\n\ngo 1.24\n"),
  ("shop/shop.go", "package shop\n\n// Order is what somebody buys.\ntype Order struct{ Total int }\n\n// Pay takes the money.\nfunc (o Order) Pay() int { return price(o) }\n\nfunc price(o Order) int { return o.Total }\n"),
  ("tsconfig.json", "{\"compilerOptions\":{\"strict\":true}}"),
  ("web/page.ts", "/** Draws it. */\nexport function draw(n: number): string {\n  return price(n)\n}\n\nfunction price(n: number): string { return `${n}` }\n"),
  ("lakefile.toml", "name = \"calc\"\ndefaultTargets = [\"Calc\"]\n[[lean_lib]]\nname = \"Calc\"\n"),
  ("Calc.lean", "/-- Twice. -/\ndef twice (n : Nat) : Nat := n + n\n\ntheorem twice_zero : twice 0 = 0 := rfl\n")]

def agents : Suite where
  name := "Agents"
  run c := do
    let p ← c.project "agents" (("lean-toolchain", ← IO.FS.readFile (c.cli / "lean-toolchain")) :: files)
    -- What other programs read has to be exactly this.
    let prints (args : List String) (code : UInt32) (lines : List String) : CheckM Unit := do
      let r ← p.run args; r.code? code
      expectEq (" ".intercalate args) (r.out.splitOn "\n") (lines ++ [""])
    p.case "what is in files of three languages" do
      let r ← p.run ["outline", "shop", "web", "Calc.lean"]; r.code? 0
      r.says ["3-4 type Order struct{ Total int } (1 member)  // Order is what somebody buys.", "6-7 func (o Order) Pay() int { return price(o) }  // Pay takes the money.",
        "1-4 export function draw(n: number): string  // Draws it.", "1-2 def twice (n : Nat) : Nat := n + n  // Twice.", "4 theorem twice_zero : twice 0 = 0 := rfl"]
      prints ["outline", "Calc.lean", "-o", "name"] 0 ["twice", "twice_zero"]
      prints ["outline", "web/page.ts", "-o", "line"] 0 ["web/page.ts:2:export function draw(n: number): string", "web/page.ts:6:function price(n: number): string { return `${n}` }"]
    p.case "a name in an outline can be asked for" do
      p.write "lib/README.md" "How.\n"
      p.write "lib/in/Net.lean" "def top := 1\n\nnamespace A.B\n\nstructure Net where\n  size : Nat\n\nprivate def Net.take (n : Net) : Nat := n.size\n\ninstance : Inhabited Net := ⟨⟨0⟩⟩\n\nnamespace C\ndef ext := 2\nend C\nend A.B\n\ndef last := 3\n\ndef A.text := 4\n"
      prints ["outline", "lib/in/Net.lean"] 0 ["How it works: lib/README.md", "lib/in/Net.lean  19 lines, 1 without a name not shown (--all)", "  1 def top := 1", "namespace A.B", "  5-6 structure Net", "  8 private def Net.take (n : Net) : Nat := n.size",
        "namespace A.B.C", "  13 def ext := 2", "no namespace", "  17 def last := 3", "  19 def A.text := 4"]
      let r ← p.run ["show", "A.Net.take"]; r.code? 0 "a part is left out"; r.says ["nothing is named A.Net.take. One name has all its parts: A.B.Net.take", "8\tprivate def Net.take"]
      let r ← p.run ["show", "A.ext"]; r.code? 0 "one that looks like it is not meant"; r.says ["all its parts: A.B.C.ext", "13\tdef ext"]; r.silent "A.text"
      p.write "lib/in/Two.lean" "def A.X.ext := 5\n"
      let r ← p.run ["show", "A.ext"]; r.code? 0 "two of them"; r.says ["2 names have all its parts: ", "def ext := 2", "def A.X.ext := 5"]
      p.remove "lib/in/Net.lean"; p.remove "lib/in/Two.lean"; p.remove "lib/README.md"
    p.case "what is around a line" do
      (← p.run ["at", "shop/shop.go:7", "web/page.ts:3", "Calc.lean:4"]).says ["shop/shop.go\n  6-7 Order.Pay  @ 7", "web/page.ts\n  1-4 draw  @ 3", "Calc.lean\n  4 twice_zero  @ 4"]
      prints ["at", "shop/shop.go:9", "-o", "name"] 0 ["shop.price"]
    p.case "a whole declaration, and one of two languages" do
      let r ← p.run ["show", "price"]; r.code? 0; r.says ["2 things are named price. Here is each.", "9\tfunc price(o Order) int", "6\tfunction price(n: number)", "shop.price  shop/shop.go:9", "web/page.price  web/page.ts:6"]
      let r ← p.run ["show", "price", "--lang", "go"]; r.code? 0; r.says ["9\tfunc price(o Order) int { return o.Total }"]; r.silent "web/page"
      -- What does not fit is never cut without a word.
      (← p.run ["show", "Order.Pay", "--max", "1"]).says ["Not shown", "--max 2 shows all", "shop/shop.go:6-7  2 lines"]
    p.case "who uses it, as lines for another program" do
      prints ["uses", "price", "--lang", "go", "-o", "name"] 0 ["shop.Order.Pay"]
      prints ["uses", "price", "--lang", "go", "-o", "line"] 0 ["shop/shop.go:7:func (o Order) Pay() int { return price(o) }"]
      -- Something can be missing in TypeScript, and the exit code says so to who reads only the lines.
      prints ["uses", "price", "--lang", "typescript", "-o", "line"] 3 ["web/page.ts:3:  return price(n)"]

end CliTest.Suite
