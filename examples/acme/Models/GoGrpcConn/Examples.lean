module

public import Mitos.Core

@[expose] public section

namespace Models.GoGrpcConn

/-- A name and the text of the file before it. -/
abbrev Place : Type := String × String

def Place.field (name : String) (p : Place) : Mitos.Field := ⟨name, .after p.1 p.2, p.2⟩

/-- The golden fact of a constructor that takes a connection. -/
def held (dial conn key constructor use : Place) : Mitos.GoldenFact where
  obs := ⟨"grpc.connection",
    [dial.field "dial", conn.field "conn", key.field "key", constructor.field "constructor",
      use.field "use"]⟩
  ident := none
  scope := .runtime

/-- The golden fact of a raw call on a connection. -/
def heldRaw (dial conn key use : Place) : Mitos.GoldenFact where
  obs := ⟨"grpc.connection",
    [dial.field "dial", conn.field "conn", key.field "key", use.field "use"]⟩
  ident := none
  scope := .runtime

/-- The golden fact of a constructor for whose argument no connection is read. -/
def missed (constructor use : Place) : Mitos.GoldenFact where
  obs := ⟨"grpc.connection-gap", [constructor.field "constructor", use.field "use"]⟩
  ident := none
  scope := .runtime
  gap := true

/-- The golden fact of such a raw call. -/
def missedRaw (use : Place) : Mitos.GoldenFact where
  obs := ⟨"grpc.connection-gap", [use.field "use"]⟩
  ident := none
  scope := .runtime
  gap := true

/-- The golden fact of `package main`. -/
def inProgram (package : Place) : Mitos.GoldenFact where
  obs := ⟨"go.main", [package.field "package"]⟩
  ident := none
  scope := .runtime

/-- Two connections in one function. Each use has the key of its own variable. -/
def twoConnections : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"NORTH\"))\n\tb, err := grpc.Dial(os.Getenv(\"SOUTH\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\ta.Invoke(ctx, m, in, out)\n\tb.NewStream(ctx, d, m)\n}\n"
  facts :=
    [ held ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.", "NewClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\t", "a")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"", "NORTH")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"NORTH\"))\n\tb, err := grpc.Dial(os.Getenv(\"SOUTH\"))\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"NORTH\"))\n\tb, err := grpc.Dial(os.Getenv(\"SOUTH\"))\n\tq.NewAClient(", "a"),
      held ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"NORTH\"))\n\tb, err := grpc.", "Dial")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"NORTH\"))\n\t", "b")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"NORTH\"))\n\tb, err := grpc.Dial(os.Getenv(\"", "SOUTH")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"NORTH\"))\n\tb, err := grpc.Dial(os.Getenv(\"SOUTH\"))\n\tq.NewAClient(a)\n\tq.", "NewBClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"NORTH\"))\n\tb, err := grpc.Dial(os.Getenv(\"SOUTH\"))\n\tq.NewAClient(a)\n\tq.NewBClient(", "b"),
      heldRaw ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.", "NewClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\t", "a")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"", "NORTH")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"NORTH\"))\n\tb, err := grpc.Dial(os.Getenv(\"SOUTH\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\t", "a"),
      heldRaw ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"NORTH\"))\n\tb, err := grpc.", "Dial")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"NORTH\"))\n\t", "b")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"NORTH\"))\n\tb, err := grpc.Dial(os.Getenv(\"", "SOUTH")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"NORTH\"))\n\tb, err := grpc.Dial(os.Getenv(\"SOUTH\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\ta.Invoke(ctx, m, in, out)\n\t", "b") ]

/-- Connections that the function gets from somewhere else. The first token stands for an argument that is no
name, and a raw call with no name before its dot says nothing. -/
def otherConnections : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tq.NewAClient(s.conn)\n\tq.NewBClient(dial(x))\n\tq.NewCClient(conn)\n\ts.cc.Invoke(ctx, m, in, out)\n\tcc.NewStream(ctx, d, m)\n\tdial(x).Invoke(ctx, m, in, out)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tq.NewAClient(", "s"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tq.NewAClient(s.conn)\n\tq.", "NewBClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tq.NewAClient(s.conn)\n\tq.NewBClient(", "dial"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tq.NewAClient(s.conn)\n\tq.NewBClient(dial(x))\n\tq.", "NewCClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tq.NewAClient(s.conn)\n\tq.NewBClient(dial(x))\n\tq.NewCClient(", "conn"),
      missedRaw ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tq.NewAClient(s.conn)\n\tq.NewBClient(dial(x))\n\tq.NewCClient(conn)\n\ts.", "cc"),
      missedRaw ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tq.NewAClient(s.conn)\n\tq.NewBClient(dial(x))\n\tq.NewCClient(conn)\n\ts.cc.Invoke(ctx, m, in, out)\n\t", "cc") ]

/-- The file is part of a program. -/
def program : Mitos.GoldenFile where
  file := "package main\n\nfunc main() {}\n"
  facts :=
    [ inProgram ("package ", "main") ]

def programInComment : Mitos.GoldenFile where
  file := "// package main\npackage p\n\nvar main = 1\n"
  facts := []

/-- A file that does not import grpc says nothing of a connection, whatever its strings hold. -/
def noImport : Mitos.GoldenFile where
  file := "package p\n\nimport \"os\"\n\nvar s = \"google.golang.org/grpc\"\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(conn)\n\tconn.Invoke(ctx, m, in, out)\n}\n"
  facts := []

/-- The target of `DialContext` is its second argument. -/
def withContext : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.DialContext(g(x, y), os.Getenv(\"K\"))\n\tb, err := grpc.DialContext(os.Getenv(\"L\"), t)\n\tc, err := grpc.DialContext(os.Getenv(\"M\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(c)\n}\n"
  facts :=
    [ held ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.", "DialContext")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\t", "a")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.DialContext(g(x, y), os.Getenv(\"", "K")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.DialContext(g(x, y), os.Getenv(\"K\"))\n\tb, err := grpc.DialContext(os.Getenv(\"L\"), t)\n\tc, err := grpc.DialContext(os.Getenv(\"M\"))\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.DialContext(g(x, y), os.Getenv(\"K\"))\n\tb, err := grpc.DialContext(os.Getenv(\"L\"), t)\n\tc, err := grpc.DialContext(os.Getenv(\"M\"))\n\tq.NewAClient(", "a"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.DialContext(g(x, y), os.Getenv(\"K\"))\n\tb, err := grpc.DialContext(os.Getenv(\"L\"), t)\n\tc, err := grpc.DialContext(os.Getenv(\"M\"))\n\tq.NewAClient(a)\n\tq.", "NewBClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.DialContext(g(x, y), os.Getenv(\"K\"))\n\tb, err := grpc.DialContext(os.Getenv(\"L\"), t)\n\tc, err := grpc.DialContext(os.Getenv(\"M\"))\n\tq.NewAClient(a)\n\tq.NewBClient(", "b"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.DialContext(g(x, y), os.Getenv(\"K\"))\n\tb, err := grpc.DialContext(os.Getenv(\"L\"), t)\n\tc, err := grpc.DialContext(os.Getenv(\"M\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.", "NewCClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.DialContext(g(x, y), os.Getenv(\"K\"))\n\tb, err := grpc.DialContext(os.Getenv(\"L\"), t)\n\tc, err := grpc.DialContext(os.Getenv(\"M\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(", "c") ]

/-- The import gives both packages another name. -/
def importNames : Mitos.GoldenFile where
  file := "package p\n\nimport rpc \"google.golang.org/grpc\"\nimport env \"os\"\n\nfunc f() {\n\ta, err := rpc.NewClient(env.Getenv(\"K\"))\n\tb, err := grpc.NewClient(env.Getenv(\"K\"))\n\tc, err := rpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(c)\n}\n"
  facts :=
    [ held ("package p\n\nimport rpc \"google.golang.org/grpc\"\nimport env \"os\"\n\nfunc f() {\n\ta, err := rpc.", "NewClient")
        ("package p\n\nimport rpc \"google.golang.org/grpc\"\nimport env \"os\"\n\nfunc f() {\n\t", "a")
        ("package p\n\nimport rpc \"google.golang.org/grpc\"\nimport env \"os\"\n\nfunc f() {\n\ta, err := rpc.NewClient(env.Getenv(\"", "K")
        ("package p\n\nimport rpc \"google.golang.org/grpc\"\nimport env \"os\"\n\nfunc f() {\n\ta, err := rpc.NewClient(env.Getenv(\"K\"))\n\tb, err := grpc.NewClient(env.Getenv(\"K\"))\n\tc, err := rpc.NewClient(os.Getenv(\"K\"))\n\tq.", "NewAClient")
        ("package p\n\nimport rpc \"google.golang.org/grpc\"\nimport env \"os\"\n\nfunc f() {\n\ta, err := rpc.NewClient(env.Getenv(\"K\"))\n\tb, err := grpc.NewClient(env.Getenv(\"K\"))\n\tc, err := rpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(", "a"),
      missed ("package p\n\nimport rpc \"google.golang.org/grpc\"\nimport env \"os\"\n\nfunc f() {\n\ta, err := rpc.NewClient(env.Getenv(\"K\"))\n\tb, err := grpc.NewClient(env.Getenv(\"K\"))\n\tc, err := rpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tq.", "NewBClient")
        ("package p\n\nimport rpc \"google.golang.org/grpc\"\nimport env \"os\"\n\nfunc f() {\n\ta, err := rpc.NewClient(env.Getenv(\"K\"))\n\tb, err := grpc.NewClient(env.Getenv(\"K\"))\n\tc, err := rpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tq.NewBClient(", "b"),
      missed ("package p\n\nimport rpc \"google.golang.org/grpc\"\nimport env \"os\"\n\nfunc f() {\n\ta, err := rpc.NewClient(env.Getenv(\"K\"))\n\tb, err := grpc.NewClient(env.Getenv(\"K\"))\n\tc, err := rpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.", "NewCClient")
        ("package p\n\nimport rpc \"google.golang.org/grpc\"\nimport env \"os\"\n\nfunc f() {\n\ta, err := rpc.NewClient(env.Getenv(\"K\"))\n\tb, err := grpc.NewClient(env.Getenv(\"K\"))\n\tc, err := rpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(", "c") ]

def singleImports : Mitos.GoldenFile where
  file := "package p\n\nimport \"google.golang.org/grpc\"\nimport \"os\"\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(conn)\n}\n"
  facts :=
    [ held ("package p\n\nimport \"google.golang.org/grpc\"\nimport \"os\"\n\nfunc f() {\n\tconn, err := grpc.", "NewClient")
        ("package p\n\nimport \"google.golang.org/grpc\"\nimport \"os\"\n\nfunc f() {\n\t", "conn")
        ("package p\n\nimport \"google.golang.org/grpc\"\nimport \"os\"\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"", "K")
        ("package p\n\nimport \"google.golang.org/grpc\"\nimport \"os\"\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.", "NewAClient")
        ("package p\n\nimport \"google.golang.org/grpc\"\nimport \"os\"\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(", "conn") ]

def groupedNames : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\trpc \"google.golang.org/grpc\"\n\t`os`\n)\n\nfunc f() {\n\tconn, err := rpc.NewClient(os.Getenv(`K`))\n\tq.NewAClient(conn)\n}\n"
  facts :=
    [ held ("package p\n\nimport (\n\trpc \"google.golang.org/grpc\"\n\t`os`\n)\n\nfunc f() {\n\tconn, err := rpc.", "NewClient")
        ("package p\n\nimport (\n\trpc \"google.golang.org/grpc\"\n\t`os`\n)\n\nfunc f() {\n\t", "conn")
        ("package p\n\nimport (\n\trpc \"google.golang.org/grpc\"\n\t`os`\n)\n\nfunc f() {\n\tconn, err := rpc.NewClient(os.Getenv(`", "K")
        ("package p\n\nimport (\n\trpc \"google.golang.org/grpc\"\n\t`os`\n)\n\nfunc f() {\n\tconn, err := rpc.NewClient(os.Getenv(`K`))\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\trpc \"google.golang.org/grpc\"\n\t`os`\n)\n\nfunc f() {\n\tconn, err := rpc.NewClient(os.Getenv(`K`))\n\tq.NewAClient(", "conn") ]

/-- Other packages have the names `grpc` and `os` here. -/
def namesTaken : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\tgrpc \"x/grpc\"\n\tos \"x/os\"\n\trpc \"google.golang.org/grpc\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"))\n\tb, err := rpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\tgrpc \"x/grpc\"\n\tos \"x/os\"\n\trpc \"google.golang.org/grpc\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"))\n\tb, err := rpc.NewClient(os.Getenv(\"K\"))\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\tgrpc \"x/grpc\"\n\tos \"x/os\"\n\trpc \"google.golang.org/grpc\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"))\n\tb, err := rpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(", "a"),
      missed ("package p\n\nimport (\n\tgrpc \"x/grpc\"\n\tos \"x/os\"\n\trpc \"google.golang.org/grpc\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"))\n\tb, err := rpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tq.", "NewBClient")
        ("package p\n\nimport (\n\tgrpc \"x/grpc\"\n\tos \"x/os\"\n\trpc \"google.golang.org/grpc\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"))\n\tb, err := rpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tq.NewBClient(", "b") ]

/-- `import . "path"` gives no name to call it by. -/
def dotImport : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t. \"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := NewClient(os.Getenv(\"K\"))\n\tb, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t. \"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := NewClient(os.Getenv(\"K\"))\n\tb, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t. \"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := NewClient(os.Getenv(\"K\"))\n\tb, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(", "a"),
      missed ("package p\n\nimport (\n\t. \"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := NewClient(os.Getenv(\"K\"))\n\tb, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tq.", "NewBClient")
        ("package p\n\nimport (\n\t. \"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := NewClient(os.Getenv(\"K\"))\n\tb, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tq.NewBClient(", "b") ]

/-- A parameter has the name of the package. -/
def shadowedGrpc : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f(grpc T) {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(conn)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f(grpc T) {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f(grpc T) {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(", "conn") ]

def shadowedOs : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f(os T) {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(conn)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f(os T) {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f(os T) {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(", "conn") ]

/-- `grpc` and `os` are fields of something else. -/
def fieldsOfTheName : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := s.grpc.NewClient(os.Getenv(\"K\"))\n\tb, err := grpc.NewClient(s.os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := s.grpc.NewClient(os.Getenv(\"K\"))\n\tb, err := grpc.NewClient(s.os.Getenv(\"K\"))\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := s.grpc.NewClient(os.Getenv(\"K\"))\n\tb, err := grpc.NewClient(s.os.Getenv(\"K\"))\n\tq.NewAClient(", "a"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := s.grpc.NewClient(os.Getenv(\"K\"))\n\tb, err := grpc.NewClient(s.os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tq.", "NewBClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := s.grpc.NewClient(os.Getenv(\"K\"))\n\tb, err := grpc.NewClient(s.os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tq.NewBClient(", "b") ]

/-- The one option that is read, once and twice, also with a comma after the last argument. -/
def withCredentials : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(g(x, y)))\n\tb, err := grpc.NewClient(\n\t\tos.Getenv(\"L\"),\n\t\tgrpc.WithTransportCredentials(x),\n\t\tgrpc.WithTransportCredentials(y),\n\t)\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n}\n"
  facts :=
    [ held ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.", "NewClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\t", "a")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"", "K")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(g(x, y)))\n\tb, err := grpc.NewClient(\n\t\tos.Getenv(\"L\"),\n\t\tgrpc.WithTransportCredentials(x),\n\t\tgrpc.WithTransportCredentials(y),\n\t)\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(g(x, y)))\n\tb, err := grpc.NewClient(\n\t\tos.Getenv(\"L\"),\n\t\tgrpc.WithTransportCredentials(x),\n\t\tgrpc.WithTransportCredentials(y),\n\t)\n\tq.NewAClient(", "a"),
      held ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(g(x, y)))\n\tb, err := grpc.", "NewClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(g(x, y)))\n\t", "b")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(g(x, y)))\n\tb, err := grpc.NewClient(\n\t\tos.Getenv(\"", "L")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(g(x, y)))\n\tb, err := grpc.NewClient(\n\t\tos.Getenv(\"L\"),\n\t\tgrpc.WithTransportCredentials(x),\n\t\tgrpc.WithTransportCredentials(y),\n\t)\n\tq.NewAClient(a)\n\tq.", "NewBClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(g(x, y)))\n\tb, err := grpc.NewClient(\n\t\tos.Getenv(\"L\"),\n\t\tgrpc.WithTransportCredentials(x),\n\t\tgrpc.WithTransportCredentials(y),\n\t)\n\tq.NewAClient(a)\n\tq.NewBClient(", "b") ]

/-- A dialer can lead to another address, wherever it stands. -/
def withDialer : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithContextDialer(d))\n\tb, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x), grpc.WithContextDialer(d))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithContextDialer(d))\n\tb, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x), grpc.WithContextDialer(d))\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithContextDialer(d))\n\tb, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x), grpc.WithContextDialer(d))\n\tq.NewAClient(", "a"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithContextDialer(d))\n\tb, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x), grpc.WithContextDialer(d))\n\tq.NewAClient(a)\n\tq.", "NewBClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithContextDialer(d))\n\tb, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x), grpc.WithContextDialer(d))\n\tq.NewAClient(a)\n\tq.NewBClient(", "b") ]

/-- Options that the file does not show here. -/
def unknownOptions : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), opts...)\n\tb, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x)...)\n\tc, err := grpc.NewClient(os.Getenv(\"K\"), q.WithTransportCredentials(x))\n\td, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x).With(y))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(c)\n\tq.NewDClient(d)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), opts...)\n\tb, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x)...)\n\tc, err := grpc.NewClient(os.Getenv(\"K\"), q.WithTransportCredentials(x))\n\td, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x).With(y))\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), opts...)\n\tb, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x)...)\n\tc, err := grpc.NewClient(os.Getenv(\"K\"), q.WithTransportCredentials(x))\n\td, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x).With(y))\n\tq.NewAClient(", "a"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), opts...)\n\tb, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x)...)\n\tc, err := grpc.NewClient(os.Getenv(\"K\"), q.WithTransportCredentials(x))\n\td, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x).With(y))\n\tq.NewAClient(a)\n\tq.", "NewBClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), opts...)\n\tb, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x)...)\n\tc, err := grpc.NewClient(os.Getenv(\"K\"), q.WithTransportCredentials(x))\n\td, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x).With(y))\n\tq.NewAClient(a)\n\tq.NewBClient(", "b"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), opts...)\n\tb, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x)...)\n\tc, err := grpc.NewClient(os.Getenv(\"K\"), q.WithTransportCredentials(x))\n\td, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x).With(y))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.", "NewCClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), opts...)\n\tb, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x)...)\n\tc, err := grpc.NewClient(os.Getenv(\"K\"), q.WithTransportCredentials(x))\n\td, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x).With(y))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(", "c"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), opts...)\n\tb, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x)...)\n\tc, err := grpc.NewClient(os.Getenv(\"K\"), q.WithTransportCredentials(x))\n\td, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x).With(y))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(c)\n\tq.", "NewDClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"), opts...)\n\tb, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x)...)\n\tc, err := grpc.NewClient(os.Getenv(\"K\"), q.WithTransportCredentials(x))\n\td, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(x).With(y))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(c)\n\tq.NewDClient(", "d") ]

/-- The target is not one variable of the environment, or not only that. -/
def otherTargets : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(addr)\n\tb, err := grpc.NewClient(\"north:80\")\n\tc, err := grpc.NewClient(os.Getenv(\"K\") + port)\n\td, err := grpc.NewClient(g(os.Getenv(\"K\")))\n\te, err := grpc.NewClient()\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(c)\n\tq.NewDClient(d)\n\tq.NewEClient(e)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(addr)\n\tb, err := grpc.NewClient(\"north:80\")\n\tc, err := grpc.NewClient(os.Getenv(\"K\") + port)\n\td, err := grpc.NewClient(g(os.Getenv(\"K\")))\n\te, err := grpc.NewClient()\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(addr)\n\tb, err := grpc.NewClient(\"north:80\")\n\tc, err := grpc.NewClient(os.Getenv(\"K\") + port)\n\td, err := grpc.NewClient(g(os.Getenv(\"K\")))\n\te, err := grpc.NewClient()\n\tq.NewAClient(", "a"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(addr)\n\tb, err := grpc.NewClient(\"north:80\")\n\tc, err := grpc.NewClient(os.Getenv(\"K\") + port)\n\td, err := grpc.NewClient(g(os.Getenv(\"K\")))\n\te, err := grpc.NewClient()\n\tq.NewAClient(a)\n\tq.", "NewBClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(addr)\n\tb, err := grpc.NewClient(\"north:80\")\n\tc, err := grpc.NewClient(os.Getenv(\"K\") + port)\n\td, err := grpc.NewClient(g(os.Getenv(\"K\")))\n\te, err := grpc.NewClient()\n\tq.NewAClient(a)\n\tq.NewBClient(", "b"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(addr)\n\tb, err := grpc.NewClient(\"north:80\")\n\tc, err := grpc.NewClient(os.Getenv(\"K\") + port)\n\td, err := grpc.NewClient(g(os.Getenv(\"K\")))\n\te, err := grpc.NewClient()\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.", "NewCClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(addr)\n\tb, err := grpc.NewClient(\"north:80\")\n\tc, err := grpc.NewClient(os.Getenv(\"K\") + port)\n\td, err := grpc.NewClient(g(os.Getenv(\"K\")))\n\te, err := grpc.NewClient()\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(", "c"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(addr)\n\tb, err := grpc.NewClient(\"north:80\")\n\tc, err := grpc.NewClient(os.Getenv(\"K\") + port)\n\td, err := grpc.NewClient(g(os.Getenv(\"K\")))\n\te, err := grpc.NewClient()\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(c)\n\tq.", "NewDClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(addr)\n\tb, err := grpc.NewClient(\"north:80\")\n\tc, err := grpc.NewClient(os.Getenv(\"K\") + port)\n\td, err := grpc.NewClient(g(os.Getenv(\"K\")))\n\te, err := grpc.NewClient()\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(c)\n\tq.NewDClient(", "d"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(addr)\n\tb, err := grpc.NewClient(\"north:80\")\n\tc, err := grpc.NewClient(os.Getenv(\"K\") + port)\n\td, err := grpc.NewClient(g(os.Getenv(\"K\")))\n\te, err := grpc.NewClient()\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(c)\n\tq.NewDClient(d)\n\tq.", "NewEClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(addr)\n\tb, err := grpc.NewClient(\"north:80\")\n\tc, err := grpc.NewClient(os.Getenv(\"K\") + port)\n\td, err := grpc.NewClient(g(os.Getenv(\"K\")))\n\te, err := grpc.NewClient()\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(c)\n\tq.NewDClient(d)\n\tq.NewEClient(", "e") ]

/-- The file does not hold the key as it is, or it is empty, or `os` is asked for something else. -/
def otherKeys : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(key))\n\tb, err := grpc.NewClient(os.Getenv(\"\\x41\"))\n\tc, err := grpc.NewClient(os.Getenv(\"\"))\n\td, err := grpc.NewClient(os.ExpandEnv(\"K\"))\n\te, err := grpc.NewClient(os.Getenv(\"K\" + \"L\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(c)\n\tq.NewDClient(d)\n\tq.NewEClient(e)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(key))\n\tb, err := grpc.NewClient(os.Getenv(\"\\x41\"))\n\tc, err := grpc.NewClient(os.Getenv(\"\"))\n\td, err := grpc.NewClient(os.ExpandEnv(\"K\"))\n\te, err := grpc.NewClient(os.Getenv(\"K\" + \"L\"))\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(key))\n\tb, err := grpc.NewClient(os.Getenv(\"\\x41\"))\n\tc, err := grpc.NewClient(os.Getenv(\"\"))\n\td, err := grpc.NewClient(os.ExpandEnv(\"K\"))\n\te, err := grpc.NewClient(os.Getenv(\"K\" + \"L\"))\n\tq.NewAClient(", "a"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(key))\n\tb, err := grpc.NewClient(os.Getenv(\"\\x41\"))\n\tc, err := grpc.NewClient(os.Getenv(\"\"))\n\td, err := grpc.NewClient(os.ExpandEnv(\"K\"))\n\te, err := grpc.NewClient(os.Getenv(\"K\" + \"L\"))\n\tq.NewAClient(a)\n\tq.", "NewBClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(key))\n\tb, err := grpc.NewClient(os.Getenv(\"\\x41\"))\n\tc, err := grpc.NewClient(os.Getenv(\"\"))\n\td, err := grpc.NewClient(os.ExpandEnv(\"K\"))\n\te, err := grpc.NewClient(os.Getenv(\"K\" + \"L\"))\n\tq.NewAClient(a)\n\tq.NewBClient(", "b"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(key))\n\tb, err := grpc.NewClient(os.Getenv(\"\\x41\"))\n\tc, err := grpc.NewClient(os.Getenv(\"\"))\n\td, err := grpc.NewClient(os.ExpandEnv(\"K\"))\n\te, err := grpc.NewClient(os.Getenv(\"K\" + \"L\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.", "NewCClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(key))\n\tb, err := grpc.NewClient(os.Getenv(\"\\x41\"))\n\tc, err := grpc.NewClient(os.Getenv(\"\"))\n\td, err := grpc.NewClient(os.ExpandEnv(\"K\"))\n\te, err := grpc.NewClient(os.Getenv(\"K\" + \"L\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(", "c"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(key))\n\tb, err := grpc.NewClient(os.Getenv(\"\\x41\"))\n\tc, err := grpc.NewClient(os.Getenv(\"\"))\n\td, err := grpc.NewClient(os.ExpandEnv(\"K\"))\n\te, err := grpc.NewClient(os.Getenv(\"K\" + \"L\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(c)\n\tq.", "NewDClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(key))\n\tb, err := grpc.NewClient(os.Getenv(\"\\x41\"))\n\tc, err := grpc.NewClient(os.Getenv(\"\"))\n\td, err := grpc.NewClient(os.ExpandEnv(\"K\"))\n\te, err := grpc.NewClient(os.Getenv(\"K\" + \"L\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(c)\n\tq.NewDClient(", "d"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(key))\n\tb, err := grpc.NewClient(os.Getenv(\"\\x41\"))\n\tc, err := grpc.NewClient(os.Getenv(\"\"))\n\td, err := grpc.NewClient(os.ExpandEnv(\"K\"))\n\te, err := grpc.NewClient(os.Getenv(\"K\" + \"L\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(c)\n\tq.NewDClient(d)\n\tq.", "NewEClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(key))\n\tb, err := grpc.NewClient(os.Getenv(\"\\x41\"))\n\tc, err := grpc.NewClient(os.Getenv(\"\"))\n\td, err := grpc.NewClient(os.ExpandEnv(\"K\"))\n\te, err := grpc.NewClient(os.Getenv(\"K\" + \"L\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(c)\n\tq.NewDClient(d)\n\tq.NewEClient(", "e") ]

/-- Another function of the package, and another statement. -/
def otherFunctions : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewServer(os.Getenv(\"K\"))\n\tb := grpc.NewClient(os.Getenv(\"K\"))\n\tc, err = grpc.NewClient(os.Getenv(\"K\"))\n\tx, d, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(c)\n\tq.NewDClient(d)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewServer(os.Getenv(\"K\"))\n\tb := grpc.NewClient(os.Getenv(\"K\"))\n\tc, err = grpc.NewClient(os.Getenv(\"K\"))\n\tx, d, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewServer(os.Getenv(\"K\"))\n\tb := grpc.NewClient(os.Getenv(\"K\"))\n\tc, err = grpc.NewClient(os.Getenv(\"K\"))\n\tx, d, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(", "a"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewServer(os.Getenv(\"K\"))\n\tb := grpc.NewClient(os.Getenv(\"K\"))\n\tc, err = grpc.NewClient(os.Getenv(\"K\"))\n\tx, d, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tq.", "NewBClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewServer(os.Getenv(\"K\"))\n\tb := grpc.NewClient(os.Getenv(\"K\"))\n\tc, err = grpc.NewClient(os.Getenv(\"K\"))\n\tx, d, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tq.NewBClient(", "b"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewServer(os.Getenv(\"K\"))\n\tb := grpc.NewClient(os.Getenv(\"K\"))\n\tc, err = grpc.NewClient(os.Getenv(\"K\"))\n\tx, d, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.", "NewCClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewServer(os.Getenv(\"K\"))\n\tb := grpc.NewClient(os.Getenv(\"K\"))\n\tc, err = grpc.NewClient(os.Getenv(\"K\"))\n\tx, d, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(", "c"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewServer(os.Getenv(\"K\"))\n\tb := grpc.NewClient(os.Getenv(\"K\"))\n\tc, err = grpc.NewClient(os.Getenv(\"K\"))\n\tx, d, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(c)\n\tq.", "NewDClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewServer(os.Getenv(\"K\"))\n\tb := grpc.NewClient(os.Getenv(\"K\"))\n\tc, err = grpc.NewClient(os.Getenv(\"K\"))\n\tx, d, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(c)\n\tq.NewDClient(", "d") ]

/-- A connection that the header of a statement opens is not followed. -/
def openedInHeader : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tif conn, err := grpc.NewClient(os.Getenv(\"K\")); err == nil {\n\t\tq.NewAClient(conn)\n\t}\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tif conn, err := grpc.NewClient(os.Getenv(\"K\")); err == nil {\n\t\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tif conn, err := grpc.NewClient(os.Getenv(\"K\")); err == nil {\n\t\tq.NewAClient(", "conn") ]

/-- The variable may hold another connection at the use. -/
def setAgain : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tconn = other\n\tq.NewAClient(conn)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tconn = other\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tconn = other\n\tq.NewAClient(", "conn") ]

/-- A change after the use counts too, because a loop or a function literal can come back. -/
def setAfterUse : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(conn)\n\tconn, err = other()\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(", "conn") ]

/-- The second statement sets the same variable. Only what follows it is sure. -/
def openedAgain : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(conn)\n\tconn, no := grpc.Dial(os.Getenv(\"L\"))\n\tq.NewBClient(conn)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(", "conn"),
      held ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(conn)\n\tconn, no := grpc.", "Dial")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(conn)\n\t", "conn")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(conn)\n\tconn, no := grpc.Dial(os.Getenv(\"", "L")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(conn)\n\tconn, no := grpc.Dial(os.Getenv(\"L\"))\n\tq.", "NewBClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(conn)\n\tconn, no := grpc.Dial(os.Getenv(\"L\"))\n\tq.NewBClient(", "conn") ]

def addressTaken : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tswap(&conn)\n\tq.NewAClient(conn)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tswap(&conn)\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tswap(&conn)\n\tq.NewAClient(", "conn") ]

/-- The connection itself gets another value. -/
def throughPointer : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"))\n\t*a = *other\n\tq.NewAClient(a)\n\tb, err := grpc.NewClient(os.Getenv(\"K\"))\n\t(*b) = *other\n\tq.NewBClient(b)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"))\n\t*a = *other\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"))\n\t*a = *other\n\tq.NewAClient(", "a"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"))\n\t*a = *other\n\tq.NewAClient(a)\n\tb, err := grpc.NewClient(os.Getenv(\"K\"))\n\t(*b) = *other\n\tq.", "NewBClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient(os.Getenv(\"K\"))\n\t*a = *other\n\tq.NewAClient(a)\n\tb, err := grpc.NewClient(os.Getenv(\"K\"))\n\t(*b) = *other\n\tq.NewBClient(", "b") ]

/-- Another variable has the name in an inner block. -/
def declaredAgain : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\t{\n\t\tconn := other\n\t\tq.NewAClient(conn)\n\t}\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\t{\n\t\tconn := other\n\t\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\t{\n\t\tconn := other\n\t\tq.NewAClient(", "conn") ]

/-- A function literal in the call that opens the connection can set the variable. -/
def setInArguments : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar conn T\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(g(func() { conn = other })))\n\tq.NewAClient(conn)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar conn T\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(g(func() { conn = other })))\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar conn T\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(g(func() { conn = other })))\n\tq.NewAClient(", "conn") ]

/-- A use in the call that opens the connection is of the variable before. -/
def usedInArguments : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar conn T\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(q.NewAClient(conn)))\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar conn T\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(q.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar conn T\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials(q.NewAClient(", "conn") ]

def usedBefore : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tq.NewAClient(conn)\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewBClient(conn)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tq.NewAClient(", "conn"),
      held ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tq.NewAClient(conn)\n\tconn, err := grpc.", "NewClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tq.NewAClient(conn)\n\t", "conn")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tq.NewAClient(conn)\n\tconn, err := grpc.NewClient(os.Getenv(\"", "K")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tq.NewAClient(conn)\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.", "NewBClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tq.NewAClient(conn)\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewBClient(", "conn") ]

/-- The statement sets a variable that was there, and what was in it before does not matter. -/
def setBefore : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar conn T\n\tconn = other\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(conn)\n}\n"
  facts :=
    [ held ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar conn T\n\tconn = other\n\tconn, err := grpc.", "NewClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar conn T\n\tconn = other\n\t", "conn")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar conn T\n\tconn = other\n\tconn, err := grpc.NewClient(os.Getenv(\"", "K")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar conn T\n\tconn = other\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar conn T\n\tconn = other\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(", "conn") ]

/-- A function literal from before sets the variable, perhaps later. -/
def setByLiteral : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar conn T\n\tgo func() { conn = other }()\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(conn)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar conn T\n\tgo func() { conn = other }()\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar conn T\n\tgo func() { conn = other }()\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(", "conn") ]

def addressBefore : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar conn T\n\tgo swap(&conn)\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(conn)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar conn T\n\tgo swap(&conn)\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar conn T\n\tgo swap(&conn)\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(", "conn") ]

def bracketedAddress : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar a T\n\tx := &(a)\n\ta, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tvar b T\n\tg(b)\n\tg(1, b)\n\tg(-(b.x))\n\tb, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewBClient(b)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar a T\n\tx := &(a)\n\ta, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar a T\n\tx := &(a)\n\ta, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(", "a"),
      held ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar a T\n\tx := &(a)\n\ta, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tvar b T\n\tg(b)\n\tg(1, b)\n\tg(-(b.x))\n\tb, err := grpc.", "NewClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar a T\n\tx := &(a)\n\ta, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tvar b T\n\tg(b)\n\tg(1, b)\n\tg(-(b.x))\n\t", "b")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar a T\n\tx := &(a)\n\ta, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tvar b T\n\tg(b)\n\tg(1, b)\n\tg(-(b.x))\n\tb, err := grpc.NewClient(os.Getenv(\"", "K")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar a T\n\tx := &(a)\n\ta, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tvar b T\n\tg(b)\n\tg(1, b)\n\tg(-(b.x))\n\tb, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.", "NewBClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tvar a T\n\tx := &(a)\n\ta, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(a)\n\tvar b T\n\tg(b)\n\tg(1, b)\n\tg(-(b.x))\n\tb, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewBClient(", "b") ]

/-- The function literal runs after the `return` has set `conn`. -/
def lateResult : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() (conn T, err error) {\n\tconn, no := grpc.NewClient(os.Getenv(\"K\"))\n\tdefer func() { q.NewAClient(conn) }()\n\treturn other, no\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() (conn T, err error) {\n\tconn, no := grpc.NewClient(os.Getenv(\"K\"))\n\tdefer func() { q.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() (conn T, err error) {\n\tconn, no := grpc.NewClient(os.Getenv(\"K\"))\n\tdefer func() { q.NewAClient(", "conn") ]

/-- A variable that the statement declares keeps its connection in a function literal. -/
def inLiteral : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tgo func() { q.NewAClient(conn) }()\n}\n"
  facts :=
    [ held ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.", "NewClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\t", "conn")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"", "K")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tgo func() { q.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tgo func() { q.NewAClient(", "conn") ]

/-- The variables of another function do not matter. -/
def twoFunctions : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nvar g = func(conn *T) { conn = other }\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tgo func() { q.NewAClient(conn) }()\n}\n\nfunc h(conn *T) { conn = other }\n"
  facts :=
    [ held ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nvar g = func(conn *T) { conn = other }\n\nfunc f() {\n\tconn, err := grpc.", "NewClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nvar g = func(conn *T) { conn = other }\n\nfunc f() {\n\t", "conn")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nvar g = func(conn *T) { conn = other }\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"", "K")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nvar g = func(conn *T) { conn = other }\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tgo func() { q.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nvar g = func(conn *T) { conn = other }\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tgo func() { q.NewAClient(", "conn") ]

/-- The variable ends with its block. -/
def otherBlock : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\t{\n\t\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\t}\n\tq.NewAClient(conn)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\t{\n\t\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\t}\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\t{\n\t\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\t}\n\tq.NewAClient(", "conn") ]

/-- Each clause of a `switch` is a block of its own. -/
def clauses : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\t\tq.NewAClient(conn)\n\tcase y:\n\t\tconn, err := grpc.Dial(os.Getenv(\"L\"))\n\t\tq.NewBClient(conn)\n\tdefault:\n\t\tq.NewCClient(conn)\n\t}\n}\n"
  facts :=
    [ held ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\tconn, err := grpc.", "NewClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\t", "conn")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\tconn, err := grpc.NewClient(os.Getenv(\"", "K")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\t\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\t\tq.NewAClient(", "conn"),
      held ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\t\tq.NewAClient(conn)\n\tcase y:\n\t\tconn, err := grpc.", "Dial")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\t\tq.NewAClient(conn)\n\tcase y:\n\t\t", "conn")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\t\tq.NewAClient(conn)\n\tcase y:\n\t\tconn, err := grpc.Dial(os.Getenv(\"", "L")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\t\tq.NewAClient(conn)\n\tcase y:\n\t\tconn, err := grpc.Dial(os.Getenv(\"L\"))\n\t\tq.", "NewBClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\t\tq.NewAClient(conn)\n\tcase y:\n\t\tconn, err := grpc.Dial(os.Getenv(\"L\"))\n\t\tq.NewBClient(", "conn"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\t\tq.NewAClient(conn)\n\tcase y:\n\t\tconn, err := grpc.Dial(os.Getenv(\"L\"))\n\t\tq.NewBClient(conn)\n\tdefault:\n\t\tq.", "NewCClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\t\tq.NewAClient(conn)\n\tcase y:\n\t\tconn, err := grpc.Dial(os.Getenv(\"L\"))\n\t\tq.NewBClient(conn)\n\tdefault:\n\t\tq.NewCClient(", "conn") ]

/-- A field with the name of the variable is something else. -/
def sameField : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tx.conn = 1\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tx.conn = 2\n\tgo func() { q.NewAClient(conn) }()\n\tq.NewBClient(x.conn)\n\tx.conn.Invoke(ctx, m, in, out)\n}\n"
  facts :=
    [ held ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tx.conn = 1\n\tconn, err := grpc.", "NewClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tx.conn = 1\n\t", "conn")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tx.conn = 1\n\tconn, err := grpc.NewClient(os.Getenv(\"", "K")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tx.conn = 1\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tx.conn = 2\n\tgo func() { q.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tx.conn = 1\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tx.conn = 2\n\tgo func() { q.NewAClient(", "conn"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tx.conn = 1\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tx.conn = 2\n\tgo func() { q.NewAClient(conn) }()\n\tq.", "NewBClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tx.conn = 1\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tx.conn = 2\n\tgo func() { q.NewAClient(conn) }()\n\tq.NewBClient(", "x"),
      missedRaw ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tx.conn = 1\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tx.conn = 2\n\tgo func() { q.NewAClient(conn) }()\n\tq.NewBClient(x.conn)\n\tx.", "conn") ]

/-- The argument starts with the name and goes on. -/
def partOfConnection : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(conn.x)\n\tq.NewBClient(conn)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(", "conn"),
      held ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.", "NewClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\t", "conn")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"", "K")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(conn.x)\n\tq.", "NewBClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\tconn, err := grpc.NewClient(os.Getenv(\"K\"))\n\tq.NewAClient(conn.x)\n\tq.NewBClient(", "conn") ]

/-- A bracket on its own may start a new statement. -/
def spaced : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient (os.Getenv(\"K\"))\n\tb, err := grpc.NewClient(os.Getenv (\"K\"))\n\tc, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials (x))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(c)\n}\n"
  facts :=
    [ missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient (os.Getenv(\"K\"))\n\tb, err := grpc.NewClient(os.Getenv (\"K\"))\n\tc, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials (x))\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient (os.Getenv(\"K\"))\n\tb, err := grpc.NewClient(os.Getenv (\"K\"))\n\tc, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials (x))\n\tq.NewAClient(", "a"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient (os.Getenv(\"K\"))\n\tb, err := grpc.NewClient(os.Getenv (\"K\"))\n\tc, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials (x))\n\tq.NewAClient(a)\n\tq.", "NewBClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient (os.Getenv(\"K\"))\n\tb, err := grpc.NewClient(os.Getenv (\"K\"))\n\tc, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials (x))\n\tq.NewAClient(a)\n\tq.NewBClient(", "b"),
      missed ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient (os.Getenv(\"K\"))\n\tb, err := grpc.NewClient(os.Getenv (\"K\"))\n\tc, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials (x))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.", "NewCClient")
        ("package p\n\nimport (\n\t\"google.golang.org/grpc\"\n\t\"os\"\n)\n\nfunc f() {\n\ta, err := grpc.NewClient (os.Getenv(\"K\"))\n\tb, err := grpc.NewClient(os.Getenv (\"K\"))\n\tc, err := grpc.NewClient(os.Getenv(\"K\"), grpc.WithTransportCredentials (x))\n\tq.NewAClient(a)\n\tq.NewBClient(b)\n\tq.NewCClient(", "c") ]

/-- Two arguments, a declaration, and a raw call with too few arguments. -/
def noUses : Mitos.GoldenFile where
  file := "package p\n\nimport \"google.golang.org/grpc\"\n\nfunc NewAClient(conn T) {}\n\nfunc f() {\n\tq.NewBClient(conn, x)\n\tconn.Invoke(ctx, m, in)\n}\n"
  facts := []

def model.examples : Mitos.ModelExamples where
  golden :=
    [twoConnections, otherConnections, program, programInComment, noImport, withContext,
      importNames, singleImports, groupedNames, namesTaken, dotImport, shadowedGrpc, shadowedOs,
      fieldsOfTheName, withCredentials, withDialer, unknownOptions, otherTargets, otherKeys,
      otherFunctions, openedInHeader, setAgain, setAfterUse, openedAgain, addressTaken,
      throughPointer, declaredAgain, setInArguments, usedInArguments, usedBefore, setBefore,
      setByLiteral, addressBefore, bracketedAddress, lateResult, inLiteral, twoFunctions,
      otherBlock, clauses, sameField, partOfConnection, spaced, noUses]

end Models.GoGrpcConn
