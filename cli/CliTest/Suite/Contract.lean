module

public import CliTest.Suite.Grpc
public import Cli.Reader

public section

/-!
What every reader has to pass, on a small project of its language. `readers/README.md` says what a reader owes, and this
asks `mitos` for it. A new reader adds one `Sample` and no new check.
-/

namespace CliTest

/-- One edit of a sample, the question to ask after it, and what the answer has to show. -/
structure Turn where
  edit : Project → IO Unit := fun _ => pure ()
  ask : List String
  /-- A name to reach, or a part of the reason why the answer is open. -/
  want : String

/-- A small project of one language. -/
structure Sample where
  /-- The name in `Cli.readers`. -/
  reader : String
  /-- One reader can have more than one language. -/
  name : String := reader
  files : List (String × String)
  /-- What the language needs before it can be read, such as a build. It runs again after an edit that has to be read. -/
  prepare : Project → IO Unit := fun _ => pure ()
  /-- One function uses another. -/
  use : Turn
  /-- From an interface to what implements it. -/
  implementation : Turn
  /-- A name that only a run of the program would tell. -/
  computed : Turn
  /-- The core sees by itself that the name is not known, since a parameter has a part of it. Then no reader can hide that. -/
  coreKnows : Bool := false
  /-- A member with a computed name of a value that only code outside can give. Each member is known, and the value need not be. -/
  outside : Option Turn := none
  /-- A file that does not compile, and nothing built before it. -/
  broken : Turn
  /-- An edit that adds a use, after the first run. -/
  later : Turn

private def Project.finds (p : Project) (t : Turn) : CheckM Unit := do reaches (← p.answer 0 ("ask" :: t.ask)) t.want

private def Project.opens (p : Project) (t : Turn) : CheckM Unit := do
  discard <| p.answer 0 ("ask" :: t.ask)
  t.edit p
  openFor (← p.answer 3 ("ask" :: t.ask)) t.want

/-- One case, on a project that can be read. The case before it can have left a build of its own. -/
private def Sample.case (s : Sample) (p : Project) (name : String) (act : CheckM Unit) : CheckM Unit :=
  p.case name do s.prepare p; act

/-- What the reader owes about what it cannot read. -/
def Sample.holes (s : Sample) (p : Project) : CheckM Unit := do
  s.case p "a name that is computed" do p.opens s.computed
  s.case p "a file that does not compile" do p.opens s.broken

/-- All that the reader owes. -/
def Sample.contract (s : Sample) (p : Project) : CheckM Unit := do
  s.case p "a use" do p.finds s.use
  s.case p "an implementation" do p.finds s.implementation
  if let some t := s.outside then
    s.case p "a value that only code outside gives" do t.edit p; (← p.run ("ask" :: t.ask)).says [t.want]
  s.holes p
  s.case p "an edit after the first run" do
    noReach (← p.answer 0 ("ask" :: s.later.ask)) s.later.want
    s.later.edit p
    -- Where a build is needed first, the answer is open until then. It is never the old one.
    let r ← p.run ("ask" :: s.later.ask ++ ["--json"])
    let j ← IO.ofExcept (Lean.Json.parse r.out)
    let all ← reached j
    expect "the first answer is gone" (!(← flag j "complete") || all.contains s.later.want) r.show
    s.prepare p
    p.finds s.later

/-- `mitos` with a cache of its own, so it is known which reader is in it. -/
private def Context.apart (c : Context) (p : Project) (name : String) (first : String := "") : IO Project := do
  let mitos := c.tmp / s!"mitos-{name}"
  -- Go keeps its own builds under the same variable, and they can stay where they are.
  IO.FS.writeFile mitos s!"#!/bin/sh\n{first}export GOCACHE=\"$(go env GOCACHE)\"\nXDG_CACHE_HOME='{c.tmp / name}' exec '{p.mitos}' \"$@\"\n"
  discard <| must c.tmp "chmod" #["+x", mitos.toString]
  return { p with mitos }

/-- The same project, asked through a reader that leaves out what it does not know (`CliTest/Speak.lean`). `honest` has the cache of the real one. -/
private def Context.muted (c : Context) (s : Sample) (p : Project) (honest : String) : IO Project := do
  let name := s!"{s.name}-muted"
  for e in ← (c.tmp / honest / "mitos").readDir do
    let fake := c.tmp / name / "mitos" / e.fileName / "reader"
    IO.FS.createDirAll (c.tmp / name / "mitos" / e.fileName)
    IO.FS.writeFile fake s!"#!/bin/sh\n[ \"$1\" = --version ] && exec '{e.path}/reader' --version\nexec '{← IO.appPath}' --reader hides '{e.path}/reader' \"$@\"\n"
    discard <| must c.tmp "chmod" #["+x", fake.toString]
  -- It does not take what the honest reader left.
  c.apart p name "rm -rf .mitos\n"

/-! ### The samples -/

private def goShape := "package shape

type Shape interface{ Area() int }

type Square struct{ Side int }

func (s Square) Area() int { return s.Side * s.Side }

func Price() int { return 2 }

func Total(s Shape) int { return s.Area() * Price() }
"

/-- It has a stand-in for the library of gRPC, so nothing is downloaded. -/
def goSample : Sample where
  reader := "go"
  files := [("mitos.toml", "use = [\"grpc\"]\n"),
    ("go.mod", "module example.test/toy\n\ngo 1.24\n\nrequire google.golang.org/grpc v0.0.0\n\nreplace google.golang.org/grpc => ./grpc\n"),
    ("grpc/go.mod", "module google.golang.org/grpc\n\ngo 1.24\n"),
    ("grpc/grpc.go", "package grpc\n\ntype ClientConn struct{}\n\nfunc (c *ClientConn) Invoke(ctx any, method string, in, out any) error { return nil }\n"),
    ("shape/shape.go", goShape),
    ("client/client.go", "package client\n\nimport \"google.golang.org/grpc\"\n\nfunc Send(c *grpc.ClientConn, name string) error { return c.Invoke(nil, \"/toy.v1.Toy/Get\", nil, nil) }\n")]
  use := { ask := ["shape.Price", "--back"], want := "code:shape.Total" }
  implementation := { ask := ["shape.Shape.Area"], want := "code:shape.Square.Area" }
  computed := { ask := ["client.Send"], want := "sends, and it is not known for which operation"
                edit := (·.edit "client/client.go" "\"/toy.v1.Toy/Get\"" "\"/toy.v1.Toy/\"+name") }
  coreKnows := true
  broken := { ask := ["shape.Price", "--back"], want := "does not compile"
              edit := (·.append "shape/shape.go" "\nfunc Broken() int { return missing }\n") }
  later := { ask := ["shape.Price", "--back"], want := "code:shape.Later"
             edit := (·.append "shape/shape.go" "\nfunc Later() int { return Price() }\n") }

private def leanShape := "class Shape (α : Type) where
  area : α → Nat

structure Square where
  side : Nat

instance : Shape Square := ⟨fun s => s.side * s.side⟩

def price : Nat := 2

def total : Nat := price * 3
"

def leanSample (toolchain : String) : Sample where
  reader := "lean"
  files := [("mitos.toml", "use = [\"lean\"]\n"), (".gitignore", ".lake/\nlake-manifest.json\n"), ("lean-toolchain", toolchain),
    ("lakefile.toml", "name = \"toy\"\ndefaultTargets = [\"Toy\"]\n[[lean_lib]]\nname = \"Toy\"\nglobs = [\"Toy.+\"]\n"),
    ("Toy/Shape.lean", leanShape), ("Toy/Late.lean", "import Toy.Shape\nimport Lean\n")]
  prepare p := discard <| must p.dir "lake" #["build"]
  use := { ask := ["price", "--back"], want := "declaration:total" }
  implementation := { ask := ["Shape", "--back"], want := "declaration:instShapeSquare" }
  -- The command asks for a name that it makes from a text, so the build says nothing of it.
  computed := { ask := ["price", "--back"], want := "Toy/Late.lean has the word price in an example or a command"
                edit := fun p => do
                  p.append "Toy/Late.lean" "\n#eval show Lean.Elab.Command.CommandElabM Unit from do\n  let c ← Lean.getConstInfo (.mkSimple \"price\")\n  Lean.logInfo m!\"{c.name}\"\n"
                  discard <| must p.dir "lake" #["build"] }
  broken := { ask := ["price", "--back"], want := "Toy/New.lean is not built"
              edit := fun p => do
                p.write "Toy/New.lean" "import Toy.Shape\n\ndef broken : Nat := price + missing\n"
                if (← exec p.dir "lake" #["build"]).code == 0 then throw (.userError "the broken file compiles") }
  later := { ask := ["price", "--back"], want := "declaration:later", edit := (·.append "Toy/Shape.lean" "\ndef later : Nat := price\n") }

private def tsShape := "export interface Shape { area(): number }

export class Square implements Shape {
  constructor(private side: number) {}
  area() { return this.side * this.side; }
}

export function price() { return 2; }

export const total = (s: Shape) => s.area() * price();

export function named(s: Square, name: string) { return s.area(); }
"

/-- It imports nothing, so it needs no packages. -/
def tsSample : Sample where
  reader := "ts"
  files := [("mitos.toml", "use = [\"grpc\"]\n"), ("web/tsconfig.json", "{ \"compilerOptions\": { \"strict\": true, \"target\": \"es2022\" } }\n"),
    ("web/shape.ts", tsShape)]
  use := { ask := ["shape.price", "--back"], want := "code:web/shape.total" }
  implementation := { ask := ["Shape.area"], want := "code:web/shape.Square.area" }
  computed := { ask := ["shape.named"], want := "loads a module by a name that is not known"
                edit := (·.edit "web/shape.ts" "{ return s.area(); }" "{ return import(name).then((m) => m.run(s)); }") }
  outside := some { ask := ["shape.named"], want := "code outside of the project gives a function something else"
                    edit := (·.edit "web/shape.ts" "{ return s.area(); }" "{ return s[name](); }") }
  broken := { ask := ["shape.price", "--back"], want := "does not compile"
              edit := (·.append "web/shape.ts" "\nexport function broken( { return 1; }\n") }
  later := { ask := ["shape.price", "--back"], want := "code:web/shape.later"
             edit := (·.append "web/shape.ts" "\nexport function later() { return price(); }\n") }

private def jsShape := "'use strict'

function Shape() {}
Shape.prototype.area = function () { return 0; };

function Square(side) { this.side = side; }
inherits(Square, Shape);
Square.prototype.area = function () { return this.side * this.side; };

function inherits(sub, base) { sub.prototype = Object.create(base.prototype); }

const price = () => 2;

exports.total = (n) => n * price();
exports.named = function (s, name) { return s; };
exports.measure = (s) => s.area();
exports.one = () => exports.measure(new Square(1));
module.exports.Square = Square;
exports.price = price;
"

/-- JavaScript as it was written before there were classes and modules, without a tsconfig.json. -/
def jsSample : Sample where
  reader := "ts"
  name := "js"
  files := [("mitos.toml", "use = [\"grpc\"]\n"), ("package.json", "{ \"name\": \"toy\" }\n"), ("lib/shape.js", jsShape)]
  use := { ask := ["shape.price", "--back"], want := "code:lib/shape.total" }
  implementation := { ask := ["shape.measure"], want := "code:lib/shape.Square.area" }
  computed := { ask := ["shape.named"], want := "loads a module by a name that is not known"
                edit := (·.edit "lib/shape.js" "{ return s; }" "{ return require(name)(s); }") }
  outside := some { ask := ["shape.named"], want := "code outside of the project gives a function something else"
                    edit := (·.edit "lib/shape.js" "{ return s; }" "{ return s[name](); }") }
  broken := { ask := ["shape.price", "--back"], want := "does not compile"
              edit := (·.append "lib/shape.js" "\nfunction broken( { return 1; }\n") }
  later := { ask := ["shape.price", "--back"], want := "code:lib/later.later"
             edit := (·.write "lib/later.js" "const { price } = require('./shape');\nmodule.exports = { later() { return price(); } };\n") }

private def cShape := "struct Shape { virtual int area() = 0; };
struct Square : Shape {
  int side = 1;
  int area() override { return side * side; }
};
int price() { return 2; }
int total(Shape *s) { return s->area() * price(); }
int square() { Square s; return total(&s); }
"

def cSample : Sample where
  reader := "c"
  files := [("mitos.toml", "use = [\"grpc\"]\n"), ("shape.cpp", cShape),
    ("main.cpp", "int price();\nint main() { return price(); }\nint named(const char *name) { return price(); }\n")]
  use := { ask := ["price", "--back"], want := "code:total" }
  implementation := { ask := ["Shape.area"], want := "code:Square.area" }
  computed := { ask := ["named"], want := "calls something that is not known", edit := (·.edit "main.cpp" "return price(); }\nint named(const char *name) { return price(); }" "return price(); }\nint named(const char *name) { return ((int (*)())(long)name[0])(); }") }
  broken := { ask := ["price", "--back"], want := "does not compile", edit := (·.append "shape.cpp" "\nint broken() { return missing; }\n") }
  later := { ask := ["price", "--back"], want := "code:later", edit := (·.append "shape.cpp" "\nint later() { return price(); }\n") }

def samples (c : Context) : IO (List Sample) := return [goSample, cSample, leanSample (← IO.FS.readFile (c.cli / "lean-toolchain")), tsSample, jsSample]

namespace Suite

def contract : Suite where
  name := "Contract"
  run c := do
    let all ← samples c
    expectEq "each reader has a sample" (all.map (·.reader)).eraseDups (Cli.readers.map (·.name))
    -- Each language works in a project of its own, so they run side by side.
    let tasks ← all.mapM fun s => IO.asTask (prio := .dedicated) <| (·.2) <$> (group s.name do
      let plain ← c.project s.name s.files
      let p ← c.apart plain s!"{s.name}-cache"
      s.contract p
      -- The same checks have to fail for a reader that says nothing of its holes.
      let (_, bad) ← (c.muted s plain s!"{s.name}-cache" >>= fun p => s.holes p : CheckM Unit).run #[]
      let missed := (bad.filter fun x => !x.ok && has x.name "open because").map (·.name)
      expectEq "a reader that hides a hole fails" missed <|
        (if s.coreKnows then #[] else #[s!"a name that is computed: open because {s.computed.want}"]) ++ #[s!"a file that does not compile: open because {s.broken.want}"] : CheckM Unit).run #[]
    for t in tasks do
      let more ← IO.ofExcept t.get
      modify (· ++ more)

end CliTest.Suite
