module

public import CliTest.Kit
meta import CliTest.Kit
import Cli.LeanText
import Cli.DeclaredIn

public section

/-!
# `mitos show`

A source here says itself what is right: `«name` stands before the first line of a declaration and `»` behind its last one. Both are taken out, and then
`mitos show name` has to give exactly the lines between them.
-/

namespace CliTest.Suite

/-- A declaration that a source marks. -/
private structure Mark where
  name : String
  first : Nat
  last : Nat

/-- The text without the marks, and what they say. A line `// [name` starts a declaration and a line `// ]` ends the last one that is open. -/
private def marked (text : String) (sign : String := "//") : String × List Mark := Id.run do
  let mut (out, opened, all) := (#[], ([] : List (String × Nat)), #[])
  for l in text.splitOn "\n" do
    let t := l.trimAscii.copy
    if t.startsWith s!"{sign} [" then opened := ((t.drop (sign.length + 2)).copy, out.size + 1) :: opened
    else if t == s!"{sign} ]" then
      if let (n, first) :: rest := opened then (all, opened) := (all.push ⟨n, first, out.size⟩, rest)
    else out := out.push l
  return ("\n".intercalate out.toList, all.toList)

/-- What `show` has to print for these lines. -/
private def shown (text : String) (first last : Nat) : String :=
  "\n".intercalate (((((text.splitOn "\n").drop (first - 1)).take (last + 1 - first)).zipIdx first).map fun (l, i) => s!"{i}\t{l}")

/-- Each marked declaration is shown by its name and by its first and its last line, whole and with nothing else. -/
private def whole (p : Project) (file text : String) (marks : List Mark) : CheckM Unit := do
  expect "the source has marks" (!marks.isEmpty)
  for m in marks do
    let want := shown text m.first m.last
    let ok (r : Ran) := r.code == 0 && (r.out.splitOn "\n").length == m.last - m.first + 3 && has r.out s!"  {file}:{m.first}" && r.out.trimAsciiEnd.copy.endsWith want.trimAsciiEnd.copy
    let r ← p.run ["show", m.name]
    expect s!"{m.name} is lines {m.first} to {m.last}" (ok r) r.show

/-- The part of a name behind the file. -/
private def ownName (n : String) : String := ".".intercalate (((n.splitOn "/").getLastD "").splitOn "." |>.drop 1)

/-- One sign too many or too few in each line of a source, one at a time. Each declaration that is not marked as unsure has its own lines, whatever is
damaged. No line is added or taken away, so these stay the same. -/
private def eachLineDamaged (c : Context) (name file text : String) (marks : List Mark) : CheckM Unit := do
  let ways : List (String × (String → String)) := [("a `(` at the end", (· ++ "(")), ("a `{` at the end", (· ++ "{")), ("a quote at the end", (· ++ "\"")),
    ("a `)` at the start", (")" ++ ·)), ("a `]` after the space", fun l => (l.takeWhile (· == ' ')).copy ++ "]" ++ (l.dropWhile (· == ' ')).copy)]
  let ls := text.splitOn "\n"
  let mut all : List (String × String) := []
  for (l, i) in ls.zipIdx do
    if l.trimAscii.isEmpty then continue
    for ((what, change), k) in ways.zipIdx do
      -- Where a text starts or ends, one quote more makes another text and no error.
      if what == "a quote at the end" && (l.splitOn "\"").length % 2 == 0 then continue
      let path := s!"v{i}x{k}/{file}"
      let at_ := c.tmp / name / path
      if let some d := at_.parent then IO.FS.createDirAll d
      IO.FS.writeFile at_ ("\n".intercalate (ls.set i (change l)))
      all := (path, s!"line {i + 1}, {what}: {l}") :: all
  let read ← Cli.declsOf (← IO.FS.realPath (c.tmp / name)).toString (all.map (·.1))
  expectEq "each file is read" read.unread []
  let of_ := read.decls.foldl (init := (∅ : Std.HashMap String (List Cli.Decl))) fun m d => m.insert d.file (d :: m.getD d.file [])
  let mut (sure, wrong) := (0, [])
  for (path, what) in all do
    for d in of_.getD path [] do
      if d.kind == .named && d.broken.isNone then
        if let some m := marks.find? (fun m => m.name == d.name || m.name == ownName d.name) then
          sure := sure + 1
          unless d.first == m.first && d.last == m.last do wrong := s!"{what}: {d.name} is {d.first}-{d.last}, and not {m.first}-{m.last}" :: wrong
  expect "most stay sure" (sure > all.length) s!"{sure} in {all.length} files"
  expectEq "each sure one has its lines" (wrong.take 5) []

/-! ### Go -/

private def goText := "// Package a is a part.
package a

import \"fmt\"

// [Kind
// Kind counts.
type Kind int
// ]

// [Blue
const (
	Red Kind = iota
	Blue
)
// ]

const (
	// [Size
	// Size is one of its own.
	Size = 3
	// ]
	Name = \"n\"
)

// [Server
/*
Server has a comment of the other form.
*/
type Server struct {
	// [Server.addr
	// addr is where it is.
	addr string // here
	// ]
	*Base
}
// ]

// Not a comment of what follows.

// [Server.Get
// Get gets.
//
//go:noinline
func (s *Server) Get(
	id string,
) string {
	text := `
func Wrong() {
}
`
	return fmt.Sprint(s.addr, text, func() int { return 1 }())
}
// ]

type Base struct{}

// [Map.Put
func (m Map[K, V]) Put(k K, v V) { m[k] = v }
// ]

type Map[K comparable, V any] map[K]V

// [Getter
type Getter interface {
	// [Getter.Get
	Get(id string) string
	// ]
}
// ]

// [after
//line other.go:900
func after() {}
// ]
"

private def go (c : Context) : CheckM Unit := do
  let (text, marks) := marked goText
  let p ← c.project "go" [("go.mod", "module x.dev/shop\n\ngo 1.24\n"), ("a/a.go", text), ("a/a_test.go", "package a\n\nfunc (s *Server) Get2() {}\n\nfunc Size2() {}\n"),
    ("b/b.go", "package b\n\n// Server is another one.\ntype Server struct{}\n\nfunc (Server) Put() {}\n"), ("root.go", "package shop\n\nfunc Run() {}\n")]
  p.case "each form of Go is shown whole" do whole p "a/a.go" text (marks.map fun m => { m with name := s!"a.{m.name}" })
  p.case "the forms of a name that `uses` takes" do
    for n in ["a.Server.Get", "a/a.go:Server.Get", "(*Server).Get", "Server.Get()", "x.dev/shop/a.Server.Get", "Server#Get", "./a/a.go:Server.Get"] do
      let r ← p.run ["show", n]; r.code? 0 n; r.says ["a.Server.Get  a/a.go:"]
    let r ← p.run ["show", "shop.Run"]; r.code? 0; r.says ["shop.Run  root.go:3\n3\tfunc Run() {}"]
    let r ← p.run ["show", "a.go:Server.Get"] "a"; r.code? 0 "from a folder"
  p.case "a line means the smallest declaration around it" do
    let some get := marks.find? (·.name == "Server.Get") | throw (.userError "no mark")
    for l in [get.first, get.first + 9, get.last] do
      let r ← p.run ["show", s!"a/a.go:{l}"]; r.code? 0; r.says [s!"a.Server.Get  a/a.go:{get.first}-{get.last}\n"]
    let some addr := marks.find? (·.name == "Server.addr") | throw (.userError "no mark")
    let r ← p.run ["show", s!"a.go:{addr.last}:5"]; r.code? 0 "in a field"; r.says ["a.Server  a/a.go:"]
    let r ← p.run ["show", "a/a.go:1"]; r.code? 0 "outside of a declaration"; r.says ["a/a.go:1-11\n1\t// Package a is a part."]
    let r ← p.run ["show", "a/a.go:1-4"]; r.code? 0 "the import, and the lines before it"; r.says ["a/a.go:1-2\n1\t// Package a is a part.\n2\tpackage a\n\nimport", "4\timport \"fmt\""]; r.silent "type Kind"
    let r ← p.run ["show", "a/a.go:999"]; r.code? 1; r.says ["and no line 999"]
  p.case "two with one name are both shown, and several names are answered in one call" do
    let r ← p.run ["show", "Server"]; r.code? 0; r.says ["2 things are named Server. Here is each.", "a.Server  a/a.go:", "b.Server  b/b.go:3-4"]
    let r ← p.run ["show", "b.Server", "NoSuch", "Kind"]; r.code? 1
    r.says ["// Server is another one.", "nothing is named NoSuch", "type Kind int"]
  p.case "what is in another answer is not shown again" do
    let r ← p.run ["show", "Server.Get", "Server.Get", "a/a.go:Server.Get", "Blue", "Red"]; r.code? 0
    expectEq "each once" ((r.out.splitOn "\n").filter (has · "  a/a.go:")).length 2
  p.case "a test is named only if nothing else fits" do
    p.write "a/more_test.go" "package a\n\nfunc (b *Base) after() {}\n"
    let r ← p.run ["show", "after"]; r.code? 0; r.says ["a.after"]
    let r ← p.run ["show", "Server.Get2"]; r.code? 0; r.says ["a/a_test.go:3"]
  p.case "a long one is cut, and says so" do
    p.write "c/c.go" ("package c\n\nfunc Long() {\n" ++ String.join (List.replicate 500 "\tprintln()\n") ++ "}\n")
    let r ← p.run ["show", "Long"]; r.code? 0; r.says ["402\t\tprintln()\n… 102 more lines: mitos show c/c.go:403-504"]; r.silent "403\t"
    let r ← p.run ["show", "c/c.go:403-504"]; r.code? 0 "the rest"
    r.says ["func Long()\n… 400 lines before these: mitos show c/c.go:3-402\n403\t\tprintln()", "504\t}"]; r.silent "402\t"; r.silent "more lines"
    let r ← p.run ["show", "c/c.go:450"]; r.code? 0 "around a line"; r.says ["func Long()", "450\t", "504\t}"]; r.silent "300\t"
    let r ← p.run ["show", "Long", "--max", "20"]; r.says ["22\t", "… 482 more lines: mitos show c/c.go:23-504"]; r.silent "23\t"
    p.write "c/w.go" ("package c\n\nvar Wide = \"" ++ String.join (List.replicate 30000 "x") ++ "\"\n\nfunc Wider() {\n\tprintln(Wide)\n\tprintln(\"" ++ String.join (List.replicate 30000 "y") ++ "\")\n}\n")
    let r ← p.run ["show", "Wide", "Wider"]; r.code? 0; expect "it is short" (r.out.length < 3000) s!"{r.out.length}"
    r.says ["more signs in this line (--all)\n\nc.Wider", "6\t\tprintln(Wide)\n7\t", "8\t}"]
    expect "the whole line on request" ((← p.run ["show", "Wide", "--all"]).out.length > 30000)
    let r ← p.run ["show", "Long", "--all"]; r.code? 0; r.says ["504\t}"]; r.silent "more lines"
  p.case "one call is enough" do
    p.write "h/h.go" ("package h\n\n" ++ String.join ((List.range 9).map fun i => s!"type T{i} struct\{}\n\nfunc (T{i}) Many() \{\n{String.join (List.replicate 28 "\tprintln()\n")}}\n\n"))
    let r ← p.run ["show", "Many"]; r.code? 0; r.says ["9 declarations are named Many. Here are 4, and the others are named at the end.", "h.T3.Many  h/h.go:", "Also named Many:\n  h.T4.Many  h/h.go:"]
    let r ← p.run ["show", "Sizee"]; r.code? 0 "one letter away"; r.says ["nothing is named Sizee. This is the nearest name, a.Size:", "Size = 3"]
    let r ← p.run ["show", "Gettter.Get"]; r.code? 0 "in the type"; r.says ["Getter"]
    let r ← p.run ["show", "root.go"]; r.code? 0 "a short file"; r.says ["root.go:1-3\n1\tpackage shop", "3\tfunc Run() {}"]
    let r ← p.run ["show", "h/h.go", "--max", "50"]; r.code? 1 "a long file"; r.says ["h/h.go has 299 lines", "mitos outline h/h.go"]
    let r ← p.run ["show", "go.mod:3"]; r.code? 0 "no code"; r.says ["3\tgo 1.24"]
    let r ← p.run ["show", "b.Server  b/b.go:3-4"]; r.code? 0 "a line of an answer"; r.says ["b.Server  b/b.go:3-4"]
  p.case "the text of now is read, also in a new file" do
    p.edit "root.go" "func Run() {}" "// Run runs.\nfunc Run() { println(1) }"
    p.write "n/n.go" "package n\n\nfunc Fresh() {}\n"
    let r ← p.run ["show", "Run", "Fresh"]; r.code? 0; r.says ["root.go:3-4", "println(1)", "n.Fresh  n/n.go:3"]
  p.case "an error in one declaration changes no other one, and is told" do
    let ruin (what old new : String) : CheckM Unit := do
      p.write "a/a.go" text; p.edit "a/a.go" old new
      let now ← p.read "a/a.go"
      let r ← p.run ["show", "a.Server.Get", "Map.Put"]
      r.code? 0 what
      -- The method that is broken goes up to the next one, and the answer says that this is a guess.
      r.says ["? a/a.go has a syntax error in line ", "func (s *Server) Get(", "func (m Map[K, V]) Put(k K, v V) { m[k] = v }"]
      expectEq s!"{what}: one of them is a guess" ((r.out.splitOn "\n").filter (·.startsWith "? ")).length 1
      expect s!"{what}: a line of the file" ((now.splitOn "\n").any (has · "Put(k K")) now
    ruin "without its end" "func() int { return 1 }())\n}" "func() int { return 1 }())\n"
    ruin "without its start" ") string {" ") string"
    ruin "with a bracket too many" "text := `" "if true {\n\ttext := `"
    p.write "a/a.go" (text ++ "\nvar (\n\tLost = 1\n\tLast = \n)\n")
    let r ← p.run ["show", "Lost"]; r.code? 1; r.says ["nothing is named Lost", "a/a.go has a syntax error in line", "Lost can be in it"]
  group "one damaged line at a time" (eachLineDamaged c "go-each" "a.go" (text.replace "/*\nServer has a comment of the other form.\n*/" "// Server has one.\n// And more.\n//") marks)
  p.case "what is in a comment or in a text is not shown, also next to an error" do
    p.write "f/f.go" "package f\n\n/*\nfunc Save(x int) error {\n\treturn oldSave(x)\n}\n\nfunc Load() {}\n*/\n\nfunc Save(x int, sync bool) error {\n\treturn nil\n}\n\nfunc typing() { x. }\n"
    let r ← p.run ["show", "f.Save"]; r.code? 0; r.says ["f.Save  f/f.go:11-13\n11\t"]; r.silent "oldSave"
    let r ← p.run ["show", "f.Load"]; r.code? 1; r.says ["nothing is named f.Load", "f/f.go has a syntax error in line 15"]
  p.case "a type wins over the field that has its name" do
    p.write "e/e.go" "package e\n\ntype common struct{ a int }\n\ntype page struct {\n\tcommon\n\tb int\n}\n"
    let r ← p.run ["show", "common"]; r.code? 0; r.says ["e.common  e/e.go:3"]
    let r ← p.run ["show", "page.common"]; r.code? 0; r.says ["This is what it can be a part of:", "e.page  e/e.go:5-8"]
  p.case "a file that Git takes for a binary one, one with a tab in its name, and a submodule" do
    p.write ".gitattributes" "*.pb.go -diff\n"
    p.write "a/x.pb.go" "package a\n\nfunc Generated() {}\n"
    p.write "a/odd\tname.go" "package a\n\nfunc Odd() {}\n"
    let inner ← c.project "inner" [("lib/l.go", "package lib\n\nfunc Inner() {}\n")]
    discard <| p.git #["-c", "protocol.file.allow=always", "submodule", "--quiet", "add", inner.dir.toString, "sub"]
    let r ← p.run ["show", "Generated", "Odd", "Inner", "l.go:3"]; r.code? 0
    r.says ["a.Generated  a/x.pb.go:3", "a.Odd  a/odd\tname.go:3", "sub/lib.Inner  sub/lib/l.go:3"]
    let r ← p.run ["show", "Nowhere"]; r.code? 1; r.says ["No file of Go"]
  p.case "without Go the answer says what was not read" do
    let r ← p.runWith #[("PATH", some "/nowhere")] ["show", "Run"]; r.code? 1 "no git"
    let bin := c.tmp / "only-git"
    IO.FS.createDirAll bin
    discard <| must c.tmp "ln" #["-s", (← must c.tmp "sh" #["-c", "command -v git"]).trimAscii.copy, (bin / "git").toString]
    let r ← p.runWith #[("PATH", some bin.toString)] ["show", "Run"]; r.code? 1; r.says ["1 file of Go was not read", "needs `go`"]

/-! ### TypeScript and JavaScript -/

private def tsText := "#!/usr/bin/env node
import { log } from './log';

// [limits
/** All limits. */
export const limits = {
  // [limits.short
  short: 1,
  // ]
  // [limits.check
  /** Checks one. */
  check(n: number) {
    return n < 3;
  },
  // ]
} as const;
// ]

// [parse
// The signatures belong to it.
export function parse(a: string): string;
export function parse(a: number): number;
export function parse(a: unknown): unknown {
  return `
function wrong() {
}
${a}`;
}
// ]

// [Page
@log
export default class Page<T> extends Base {
  // [Page.size
  size = 3;
  // ]

  // [Page.constructor
  constructor(private readonly name: string) {
    super();
  }
  // ]

  // [Page.submit
  /**
   * Sends it.
   */
  @log
  async submit(): Promise<void> {
    await send(this.#key());
  }
  // ]

  // [Page.#key
  #key = () => {
    return 1;
  };
  // ]
}
// ]

// [Shape
export interface Shape {
  // [Shape.area
  area(): number;
  // ]
}
// ]

// [Id
type Id = string | number;
// ]

// [Color
enum Color {
  Red,
}
// ]

// [Button
export const Button = ({ text }: { text: string }) => {
  return text;
};
// ]

const one = 1, two = 2;
"

private def ts (c : Context) : CheckM Unit := do
  let (text, marks) := marked tsText
  let p ← c.project "ts" [("web/a.ts", text), ("web/b.tsx", "export const View = () => (\n  <p>\n    hi\n  </p>\n);\n"),
    ("web/c.js", "function f() {\n  return 1;\n}\nexports.run = function () {\n  return f();\n};\n"),
    ("web/a.test.ts", "describe('page', () => {\n  // Why.\n  it('submits', () => {\n    parse('');\n    done();\n  });\n\n  it('stops', () => {});\n});\n")]
  p.case "each form of TypeScript is shown whole" do whole p "web/a.ts" text (marks.map fun m => { m with name := s!"a.{m.name}" })
  p.case "TSX and JavaScript" do
    let r ← p.run ["show", "View", "c.f", "c.run"]; r.code? 0
    r.says ["web/b.View  web/b.tsx:1-5", "web/c.f  web/c.js:1-3", "web/c.run  web/c.js:4-6"]
  p.case "a line in a test means the test" do
    let r ← p.run ["show", "web/a.test.ts:5"]; r.code? 0; r.says ["it('submits', () => {  web/a.test.ts:2-6\n2\t  // Why."]; r.silent "stops"
  p.case "an error in one declaration changes no other one, and is told" do
    let guesses (r : Ran) := ((r.out.splitOn "\n").filter (·.startsWith "? ")).length
    for (what, old, new) in [("without its end", "${a}`;\n}", "${a}`;\n"), ("without its start", "(a: unknown): unknown {", "(a: unknown): unknown")] do
      p.write "web/a.ts" text; p.edit "web/a.ts" old new
      let r ← p.run ["show", "a.parse", "Page.submit", "Button"]; r.code? 0 what
      r.says ["? web/a.ts has a syntax error in line ", "async submit()", "export const Button"]; expectEq s!"{what}: one is a guess" (guesses r) 1
    p.write "web/a.ts" text; p.edit "web/a.ts" "#key());\n  }" "#key());\n"
    let r ← p.run ["show", "Page.submit", "Page.#key", "a.parse"]; r.code? 0 "a method without its end"
    r.says ["* Sends it.", "#key = () => {", "export function parse(a: unknown)"]; expectEq "one method is a guess" (guesses r) 1
  group "one damaged line at a time" (eachLineDamaged c "ts-each" "a.ts" text marks)
  p.case "what is in a comment is not shown, also next to an error" do
    p.write "web/k.ts" "/*\nexport function gone() {}\n*/\n\nexport class K {\n  /* old\n  get() { return 1; }\n  drop() {}\n  */\n\n  get() {\n    return 2;\n  }\n\n  bad() { x. }\n}\n"
    let r ← p.run ["show", "K.get"]; r.code? 0; r.says ["web/k.K.get  web/k.ts:11-13\n11\t"]
    let r ← p.run ["show", "k.gone", "K.drop"]; r.silent "web/k.gone"; r.silent "web/k.K.drop"; r.says ["nothing is named k.gone"]
  p.case "a member of a broken class takes in no other one" do
    p.write "web/m.js" "class A {\n  static { boot(); }\n  one() { return 1; }\n  \"two\"() { return 2; }\n   shifted() { return 3; }\n  last() { x. }\n\n}\n"
    let r ← p.run ["show", "A.one", "A.last"]; r.code? 0; r.says ["web/m.A.one  web/m.js:3\n3\t", "web/m.A.last  web/m.js:6\n?"]
    let r ← p.run ["show", "web/m.js:3"]; r.says ["web/m.A.one  web/m.js:3\n"]
    let r ← p.run ["show", "A.two"]; r.code? 0; r.says ["web/m.A.two  web/m.js:4-5\n? "]
    let r ← p.run ["show", "A.static"]; r.silent "web/m.A.static"
  p.case "the signatures stay with their function, also next to an error" do
    p.write "web/o.ts" "export class O {\n  put(a: string): void;\n  /** The other one. */\n  put(\n    a: number,\n  ): void;\n  put(a: unknown): void {\n    log(a);\n  }\n\n  bad() { x. }\n}\n"
    let r ← p.run ["show", "O.put"]; r.code? 0; r.says ["web/o.O.put  web/o.ts:2-9\n2\t"]

  p.case "signatures without a semicolon and with a comment between them stay together too" do
    p.write "web/s.ts" "export function eq(a: string): string\n/** Another one. */\nexport function eq(a: number): number\n\n// And this.\n\nexport function eq(\n  a: unknown,\n): unknown {\n  return a\n}\n\nexport function bad() { x. }\n"
    let r ← p.run ["show", "eq"]; r.code? 0; r.says ["web/s.eq  web/s.ts:1-11\n1\t"]
    p.edit "web/s.ts" "): unknown {" "): unknown {{"
    let r ← p.run ["show", "eq"]; r.code? 0; r.says ["web/s.eq  web/s.ts:1-11\n? "]

/-! ### Lean -/

private def leanText := "module

public import Lean

/-!
# A part
def wrong := 1
-/

namespace A.B

-- [A.B.two
/-- Two. It has `/- a comment -/` in it. -/
@[simp, inline]
private def two : Nat :=
  2
-- ]

-- [A.B.text
def text := \"
def wrong := 1
theorem wrong2 : \\\"True\\\"
\" ++ s!\"{\"a\" ++ \"b\"}\" ++ toString '\"' ++ r#\"a \" b\"#
-- ]

-- [A.B.two_eq
set_option maxHeartbeats 1000 in
/-- With what stands before it. -/
theorem two_eq : two = 2 := by
  rfl
-- ]

section C

-- [A.B.Tree
inductive Tree where
| leaf
| node (l r : Tree)
deriving Repr
-- ]

variable (n : Nat)

mutual
  -- [A.B.even
  def even : Nat → Bool
    | 0 => true
    | n + 1 => odd n
  -- ]
  -- [A.B.odd
  def odd : Nat → Bool
    | 0 => false
    | n + 1 => even n
  -- ]
end

end C

-- [A.B.run
def run (n : Nat) : Nat := go n
where
  go : Nat → Nat
    | 0 => 0
    | n + 1 => go n
termination_by n
-- ]

end A.B

-- [Top
structure _root_.Top where
  x : Nat
-- ]

namespace A

-- [A.named
instance (priority := low) named : Inhabited Top := ⟨⟨1⟩⟩
-- ]

instance : ToString Top where
  toString _ := \"\"

-- [A.mac
syntax (name := mac) \"mac\" : term
-- ]

macro_rules
  | `(mac) => `(1)

#guard mac == 1

end A
"

/-- What Lean kept: each module, name, first and last line of what has a place. -/
private def keptRanges := "import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot) [args[0]!]
  let mods := (args.drop 1).toArray.map fun a => { module := a.toName, importAll := true : Import }
  let env ← importModules mods {} (level := .private)
  for m in env.header.moduleNames, i in [0:env.header.moduleNames.size] do
    if m.getRoot == `Cli || m.getRoot == `Mitos then
      for (n, r) in declRangeExt.getModuleEntries (level := .server) env i do
        IO.println s!\"{m}\\t{privateToUserName n}\\t{r.range.pos.line}\\t{r.range.endPos.line}\"
"

private def lean (c : Context) : CheckM Unit := do
  let (text, marks) := marked leanText "--"
  let p ← c.project "lean" [("A.lean", text)]
  p.case "each form of Lean is shown whole" do whole p "A.lean" text marks
  p.case "what has no place of its own is shown with its owner" do
    let r ← p.run ["show", "run.go"]; r.code? 0; r.says ["nothing is declared as run.go. This is what it can be a part of:", "A.B.run  A.lean:"]
    let r ← p.run ["show", "Top.mk"]; r.code? 0; r.says ["Top  A.lean:"]
    let r ← p.run ["show", "Tree.nope"]; r.code? 1; r.says ["nothing is named Tree.nope"]
  p.case "a line in a command without a name" do
    let at_ (part : String) : IO Nat := return ((((← p.read "A.lean").splitOn "\n").findIdx (has · part)) + 1)
    let r ← p.run ["show", s!"A.lean:{← at_ "toString _"}"]; r.code? 0; r.says ["instance : ToString Top where  A.lean:"]
    let r ← p.run ["show", s!"A.lean:{← at_ "`(mac) =>"}"]; r.code? 0; r.says ["macro_rules  A.lean:"]
  p.case "an error in one declaration changes no other one, and is told" do
    for (what, new) in [("a bracket", "  2 + (3"), ("a quote", "  2 + `(a"), ("a text", "  2 ++ \"abc"), ("a comment", "  2 /- abc")] do
      p.write "A.lean" text; p.edit "A.lean" "Nat :=\n  2\n" s!"Nat :=\n{new}\n"
      let r ← p.run ["show", "B.two", "Tree", "A.named"]; r.code? 0 what
      let want := marks.filter fun m => ["A.B.two", "A.B.Tree", "A.named"].contains m.name
      -- Where a text without an end stops is a guess, and the answer says so.
      let want := want.filter fun m => what != "a text" || m.name != "A.B.two"
      for m in want do expect s!"{what}: {m.name}" (has r.out s!"{m.name}  A.lean:{m.first}" && (has r.out s!"A.lean:{m.first}-{m.last}\n" || m.first == m.last)) r.show
      if what == "a text" || what == "a comment" || what == "a quote" then r.says ["? A.lean has a syntax error in line "] else r.silent "? A.lean"
  group "one damaged line at a time" (eachLineDamaged c "lean-each" "A.lean" text marks)
  p.case "a damaged start is not taken for a part of the one before it in silence" do
    for (what, start) in [("an attribute without its `@[`", "@simp]\ntheorem b"), ("one without its `[`", "@simp] theorem b"), ("one without its `]`", "@[simp theorem b"), ("a word without its first letter", "heorem b")] do
      p.write "B.lean" s!"theorem a : True :=\n  trivial\n\n{start} : 1 = 1 :=\n  rfl\n\ntheorem c : True :=\n  trivial\n"
      let r ← p.run ["show", "a", "c"]; r.code? 0 what
      let first := if has start "\n" then 8 else 7
      r.says [s!"c  B.lean:{first}-{first + 1}\n{first}\t"]
      expect s!"{what}: it is told, or a ends where it ends" (has r.out "a  B.lean:1-2\n1\t" || has r.out "\n? B.lean has a syntax error in line 4") r.show
      let r ← p.run ["show", "b"]
      expect s!"{what}: b is not found, or marked" (r.code == 1 || has r.out "\n? B.lean") r.show
  p.case "a correct file is no broken one, whatever stands at the margin" do
    p.write "B.lean" "/-- one -/\n@[to_additive\n/-- other\ntheorem of words -/]\ntheorem t : True := trivial\n\n/-- two -/\n@[to_additive /-- one\ntwo -/]\ntheorem u : True :=\n  trivial\n\n/-- three -/\ndef pow := 1\n@[inherit_doc] scoped[PF] infixr:82 \" ^^ \" => pow\n\n#adaptation_note\n/-- note -/\n/-- four -/\ntheorem v : f [1]\n(x) := by\nexact g\n"
    let r ← p.run ["show", "t", "u", "pow", "v"]; r.code? 0
    r.says ["t  B.lean:1-5\n1\t", "u  B.lean:7-11\n7\t", "pow  B.lean:13-15\n13\t", "v  B.lean:19-22\n19\t"]
  p.case "a comment right above a declaration belongs to it" do
    p.write "B.lean" "def a := 1\n\n/- Why.\n\nMore. -/\n-- And this.\ndef b := 2\n\n/-\ndef old := 3\n-/\n\ndef c := 4\n"
    let r ← p.run ["show", "b", "c"]; r.code? 0; r.says ["b  B.lean:3-7", "c  B.lean:13\n13\t"]
    let r ← p.run ["show", "old"]; r.code? 1; r.says ["nothing is named old"]
  p.case "a text in a text is no error" do
    p.write "T.lean" "def one (x : String) := s!\"{if x == \"}\" then \"a\" else s!\"{x}{'\"'}\"} b\"\ndef two := \"module\ndef three := 1\ndef four := 2\"\ndef five := 1\n"
    let r ← p.run ["show", "one", "two", "five"]; r.code? 0; r.says ["one  T.lean:1\n", "two  T.lean:2-4\n", "five  T.lean:5\n"]; r.silent "? "
    p.write "T.lean" "def one := \"a\ndef two := \"b\"\ndef three := 1\n"
    let r ← p.run ["show", "two"]; r.says ["? T.lean has a syntax error in line 1"]
  group "the ranges are those that Lean kept, for each module of this package" do
    let mods := (← (c.cli / "Cli").walkDir).toList.filterMap fun f => (f.toString.dropPrefix? (c.cli.toString ++ "/")).bind fun f => (f.copy.dropSuffix? ".lean").map (·.copy)
    -- Two proofs have a name that a module of the program has too, and one import cannot have both.
    let mods := mods.filter fun m => !m.startsWith "Cli/Proofs/" && m != "Cli/Claims"
    IO.FS.writeFile (c.tmp / "Kept.lean") keptRanges
    let args := #["--run", (c.tmp / "Kept.lean").toString, (c.cli / ".lake/build/lib/lean").toString] ++ (mods.map (·.replace "/" ".")).toArray
    let kept := (Cli.lines (← must c.cli "lean" args)).map (·.splitOn "\t")
    let mut (count, wrong) := (0, [])
    let files := kept.foldl (init := (∅ : Std.HashMap String (List (Nat × Nat)))) fun m l => match l with
      | [m', _, a, b] => m.insert m' ((a.toNat!, b.toNat!) :: m.getD m' [])
      | _ => m
    for (m, all) in files.toList do
      let file := m.replace "." "/" ++ ".lean"
      let text ← IO.FS.readFile (c.cli / file)
      let ds := (Cli.LeanText.decls file text).toList
      let ls := (text.splitOn "\n").toArray
      -- What Lean made for another one, such as a field, is in the range of that one.
      for (a, b) in all.eraseDups.filter fun (a, b) => !all.any fun (x, y) => x ≤ a && b ≤ y && (x, y) != (a, b) do
        count := count + 1
        -- `open A in` is a command around it, and a comment that is not for the declaration is none, so Lean does not count these.
        let before (d : Cli.Decl) := (List.range (a - d.first)).all fun k => let l := ls.getD (d.first - 1 + k) ""; l.endsWith " in" || l.startsWith "--"
        unless ds.any fun d => d.first ≤ a && d.last == b && before d do wrong := s!"{file}:{a}-{b}" :: wrong
    expect "there are many" (count > 1000) s!"{count}"
    expectEq "each is found" wrong []

private def cText := r#"#include <vector>
// [LIMIT
#define LIMIT(x) \
  ((x) + 1)
// ]
namespace n {
// [n.Color
/* A color. */
enum class Color { RED, GREEN };
// ]
// [n.Shape
// A shape.
struct Shape {
  int side = 1;
// [n.Shape.area
  virtual int area() const { return side * side; }
// ]
// [n.Shape.operator==
  bool operator==(const Shape &s) const {
    return side == s.side;
  }
// ]
};
// ]
// [n.Shape.more
template <class T>
T Shape::more(T x) {
  if (x) { return "}"; }
  return x;
}
// ]
}  // namespace n
// [pair
typedef struct {
  int a, b;
} pair;
// ]
// [table
static const pair table[] = {
  {1, 2},
};
// ]
// [start
int start()
{
  return LIMIT(table[0].a);
}
// ]
"#

private def c_ (c : Context) : CheckM Unit := do
  let (text, marks) := marked cText
  let p ← c.project "show-c" [("a.cpp", text)]
  p.case "each form of C and C++ is shown whole" do whole p "a.cpp" text marks

def show_ : Suite where
  name := "Show"
  run c := do
    go c
    ts c
    lean c
    c_ c

end CliTest.Suite
