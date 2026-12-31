module

public import CliTest.Kit
meta import CliTest.Kit
import Cli.LeanText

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
    let r ← p.run ["show", "a/a.go:1"]; r.code? 1; r.says ["no declaration has line 1 of a/a.go. The next one is import"]
    let r ← p.run ["show", "a/a.go:999"]; r.code? 1; r.says ["and no line 999"]
  p.case "two with one name are listed, and several names are answered in one call" do
    let r ← p.run ["show", "Server"]; r.code? 1; r.says ["2 declarations are named Server. Which one?", "a.Server  a/a.go:", "b.Server  b/b.go:3-4"]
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
    let r ← p.run ["show", "Long"]; r.code? 0; r.says ["402\tprintln()".replace "\t" "\t\t", "… 102 more lines, up to line 504. --all shows them"]; r.silent "403\t"
    let r ← p.run ["show", "Long", "--all"]; r.code? 0; r.says ["504\t}"]; r.silent "more lines"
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
      if what == "a text" || what == "a comment" then r.says ["? A.lean has a syntax error in line "] else r.silent "? A.lean"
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
        -- `open A in` is a command around it, which Lean does not count.
        let before (d : Cli.Decl) := (List.range (a - d.first)).all fun k => [" in", " in "].any fun e => has (ls.getD (d.first - 1 + k) "" ++ " ") e
        unless ds.any fun d => d.first ≤ a && d.last == b && before d do wrong := s!"{file}:{a}-{b}" :: wrong
    expect "there are many" (count > 1000) s!"{count}"
    expectEq "each is found" wrong []

def show_ : Suite where
  name := "Show"
  run c := do
    go c
    ts c
    lean c

end CliTest.Suite
