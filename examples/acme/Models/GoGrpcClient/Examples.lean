module

public import Mitos.Core

@[expose] public section

namespace Models.GoGrpcClient

/-- A name and the text of the file before it. -/
abbrev Place : Type := String × String

def Place.field (name : String) (p : Place) : Mitos.Field := ⟨name, .after p.1 p.2, p.2⟩

/-- The golden fact of a method called on a variable. -/
def calls (client package constructor receiver method : Place) : Mitos.GoldenFact where
  obs := ⟨"grpc.client-call",
    [client.field "client", package.field "package", constructor.field "constructor",
      receiver.field "receiver", method.field "method"]⟩
  ident := none
  scope := .runtime

/-- The golden fact of a method called on the constructor. -/
def chains (package constructor method : Place) : Mitos.GoldenFact where
  obs := ⟨"grpc.client-call",
    [package.field "package", constructor.field "constructor", method.field "method"]⟩
  ident := none
  scope := .runtime

/-- The golden fact of a call that names its method by hand. -/
def raws (receiver call : Place) : Mitos.GoldenFact where
  obs := ⟨"grpc.raw-call", [receiver.field "receiver", call.field "call"]⟩
  ident := none
  scope := .runtime

/-- The golden fact of such a call on a receiver that is not a name. -/
def raw (call : Place) : Mitos.GoldenFact where
  obs := ⟨"grpc.raw-call", [call.field "call"]⟩
  ident := none
  scope := .runtime

/-- The golden fact of a client that is not followed, or not everywhere. -/
def missed (constructor : Place) : Mitos.GoldenFact where
  obs := ⟨"grpc.client-gap", [constructor.field "constructor"]⟩
  ident := none
  scope := .runtime
  gap := true

/-- Two clients in one function. Each call has the constructor of its own variable. -/
def twoClients : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\ta.Get(ctx)\n\ta.Put(ctx)\n\tb := r.NewBClient(conn)\n\tb.Get(ctx)\n}\n"
  facts :=
    [ calls ("package p\n\nfunc f() {\n\t", "a")
        ("package p\n\nfunc f() {\n\ta := ", "q")
        ("package p\n\nfunc f() {\n\ta := q.", "NewAClient")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\t", "a")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\ta.", "Get"),
      calls ("package p\n\nfunc f() {\n\t", "a")
        ("package p\n\nfunc f() {\n\ta := ", "q")
        ("package p\n\nfunc f() {\n\ta := q.", "NewAClient")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\ta.Get(ctx)\n\t", "a")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\ta.Get(ctx)\n\ta.", "Put"),
      calls ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\ta.Get(ctx)\n\ta.Put(ctx)\n\t", "b")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\ta.Get(ctx)\n\ta.Put(ctx)\n\tb := ", "r")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\ta.Get(ctx)\n\ta.Put(ctx)\n\tb := r.", "NewBClient")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\ta.Get(ctx)\n\ta.Put(ctx)\n\tb := r.NewBClient(conn)\n\t", "b")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\ta.Get(ctx)\n\ta.Put(ctx)\n\tb := r.NewBClient(conn)\n\tb.", "Get") ]

/-- The method is called directly on the constructor. -/
def chained : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tq.NewAClient(conn).Get(ctx)\n\tr.NewBClient(conn).Put(ctx)\n}\n"
  facts :=
    [ chains ("package p\n\nfunc f() {\n\t", "q")
        ("package p\n\nfunc f() {\n\tq.", "NewAClient")
        ("package p\n\nfunc f() {\n\tq.NewAClient(conn).", "Get"),
      chains ("package p\n\nfunc f() {\n\tq.NewAClient(conn).Get(ctx)\n\t", "r")
        ("package p\n\nfunc f() {\n\tq.NewAClient(conn).Get(ctx)\n\tr.", "NewBClient")
        ("package p\n\nfunc f() {\n\tq.NewAClient(conn).Get(ctx)\n\tr.NewBClient(conn).", "Put") ]

/-- Calls that name their method by hand. The receiver of the last is not a name. -/
def rawCalls : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tconn.Invoke(ctx, \"/a.v1.A/Get\", in, out)\n\ts.cc.NewStream(ctx, desc, \"/a.v1.A/Get\")\n\tdial(x).Invoke(ctx, m, in, out)\n}\n"
  facts :=
    [ raws ("package p\n\nfunc f() {\n\t", "conn")
        ("package p\n\nfunc f() {\n\tconn.", "Invoke"),
      raws ("package p\n\nfunc f() {\n\tconn.Invoke(ctx, \"/a.v1.A/Get\", in, out)\n\ts.", "cc")
        ("package p\n\nfunc f() {\n\tconn.Invoke(ctx, \"/a.v1.A/Get\", in, out)\n\ts.cc.", "NewStream"),
      raw ("package p\n\nfunc f() {\n\tconn.Invoke(ctx, \"/a.v1.A/Get\", in, out)\n\ts.cc.NewStream(ctx, desc, \"/a.v1.A/Get\")\n\tdial(x).", "Invoke") ]

/-- Too few arguments, no receiver, or a declaration. -/
def notRaw : Mitos.GoldenFile where
  file := "package p\n\nfunc (c *C) Invoke(ctx X, m string, in, out any) {\n\tconn.Invoke(ctx, m, in)\n\tInvoke(ctx, m, in, out)\n\tconn.NewStream(\n\t\tctx,\n\t\tdesc,\n\t)\n}\n"
  facts := []

/-- An alias, and a package whose name only its own file states. -/
def imports : Mitos.GoldenFile where
  file := "package p\n\nimport (\n\tq \"x/a\"\n\t\"x/r\"\n)\n\nfunc f() {\n\tq.NewAClient(conn).Get(ctx)\n\tr.NewBClient(conn).Get(ctx)\n}\n"
  facts :=
    [ chains ("package p\n\nimport (\n\tq \"x/a\"\n\t\"x/r\"\n)\n\nfunc f() {\n\t", "q")
        ("package p\n\nimport (\n\tq \"x/a\"\n\t\"x/r\"\n)\n\nfunc f() {\n\tq.", "NewAClient")
        ("package p\n\nimport (\n\tq \"x/a\"\n\t\"x/r\"\n)\n\nfunc f() {\n\tq.NewAClient(conn).", "Get"),
      chains ("package p\n\nimport (\n\tq \"x/a\"\n\t\"x/r\"\n)\n\nfunc f() {\n\tq.NewAClient(conn).Get(ctx)\n\t", "r")
        ("package p\n\nimport (\n\tq \"x/a\"\n\t\"x/r\"\n)\n\nfunc f() {\n\tq.NewAClient(conn).Get(ctx)\n\tr.", "NewBClient")
        ("package p\n\nimport (\n\tq \"x/a\"\n\t\"x/r\"\n)\n\nfunc f() {\n\tq.NewAClient(conn).Get(ctx)\n\tr.NewBClient(conn).", "Get") ]

/-- A client that is returned, stored or passed on, and one that is not used. -/
def notCalled : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ts.a = q.NewAClient(conn)\n\tstore(q.NewBClient(conn))\n\tc := q.NewCClient(conn)\n\treturn q.NewDClient(conn)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\ts.a = q.", "NewAClient"),
      missed ("package p\n\nfunc f() {\n\ts.a = q.NewAClient(conn)\n\tstore(q.", "NewBClient"),
      missed ("package p\n\nfunc f() {\n\ts.a = q.NewAClient(conn)\n\tstore(q.NewBClient(conn))\n\tc := q.", "NewCClient"),
      missed ("package p\n\nfunc f() {\n\ts.a = q.NewAClient(conn)\n\tstore(q.NewBClient(conn))\n\tc := q.NewCClient(conn)\n\treturn q.", "NewDClient") ]

/-- The call is read, and a gap says that the client also goes elsewhere. -/
def alsoPassedOn : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\ta.Get(ctx)\n\tstore(a)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\ta := q.", "NewAClient"),
      calls ("package p\n\nfunc f() {\n\t", "a")
        ("package p\n\nfunc f() {\n\ta := ", "q")
        ("package p\n\nfunc f() {\n\ta := q.", "NewAClient")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\t", "a")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\ta.", "Get") ]

/-- A method taken as a value is another use. -/
def methodValue : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\ta.Get(ctx)\n\tg := a.Put\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\ta := q.", "NewAClient"),
      calls ("package p\n\nfunc f() {\n\t", "a")
        ("package p\n\nfunc f() {\n\ta := ", "q")
        ("package p\n\nfunc f() {\n\ta := q.", "NewAClient")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\t", "a")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\ta.", "Get") ]

/-- The variable may hold another client at the call. -/
def setAgain : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\ta = other\n\ta.Get(ctx)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\ta := q.", "NewAClient") ]

def setInParentheses : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\t(a) = other\n\ta.Get(ctx)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\ta := q.", "NewAClient") ]

/-- A bracket on a new line after a name opens no argument list. -/
def setInList : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\tx := y\n\t(a), w = other, 1\n\ta.Get(ctx)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\ta := q.", "NewAClient") ]

def addressTaken : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\tswap(&a)\n\ta.Get(ctx)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\ta := q.", "NewAClient") ]

/-- Another variable has the name in an inner block, or as a parameter. -/
def declaredAgain : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\t{\n\t\ta := other\n\t\ta.Get(ctx)\n\t}\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\ta := q.", "NewAClient") ]

def parameter : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\tg(func(a B) { a.Get(ctx) })\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\ta := q.", "NewAClient") ]

/-- A function literal in the block uses the same variable. -/
def inClosure : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\tgo func() { a.Get(ctx) }()\n}\n"
  facts :=
    [ calls ("package p\n\nfunc f() {\n\t", "a")
        ("package p\n\nfunc f() {\n\ta := ", "q")
        ("package p\n\nfunc f() {\n\ta := q.", "NewAClient")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\tgo func() { ", "a")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\tgo func() { a.", "Get") ]

/-- A client that a statement's header sets is not followed. -/
def inHeader : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tif a := q.NewAClient(conn); ok {\n\t\ta.Get(ctx)\n\t}\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\tif a := q.", "NewAClient") ]

def inFor : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tfor a := q.NewAClient(conn); ok; {\n\t\ta.Get(ctx)\n\t}\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\tfor a := q.", "NewAClient") ]

def inSwitch : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tswitch a := q.NewAClient(conn); {\n\tcase ok:\n\t\ta.Get(ctx)\n\t}\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\tswitch a := q.", "NewAClient") ]

def twoVariables : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\terr, a := g(), q.NewAClient(conn)\n\ta.Get(ctx)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\terr, a := g(), q.", "NewAClient") ]

def secondVariable : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tx, a := q.NewAClient(conn)\n\ta.Get(ctx)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\tx, a := q.", "NewAClient") ]

/-- A `case` ends the block of the one before. -/
def otherClause : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\ta := q.NewAClient(conn)\n\t\ta.Get(ctx)\n\tcase y:\n\t\ta.Put(ctx)\n\tdefault:\n\t\ta.Put(ctx)\n\t}\n}\n"
  facts :=
    [ calls ("package p\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\t", "a")
        ("package p\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\ta := ", "q")
        ("package p\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\ta := q.", "NewAClient")
        ("package p\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\ta := q.NewAClient(conn)\n\t\t", "a")
        ("package p\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\ta := q.NewAClient(conn)\n\t\ta.", "Get") ]

def otherBlock : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\t{\n\t\ta := q.NewAClient(conn)\n\t}\n\ta.Get(ctx)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\t{\n\t\ta := q.", "NewAClient") ]

/-- `q` is a variable, so `q.NewAClient` may be anything. -/
def shadowedPackage : Mitos.GoldenFile where
  file := "package p\n\nfunc f(q Q) {\n\tq.NewAClient(conn).Get(ctx)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f(q Q) {\n\tq.", "NewAClient") ]

def fieldOfPackageName : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tx.q.NewAClient(conn).Get(ctx)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\tx.q.", "NewAClient") ]

/-- A constructor of the file's own package. -/
def ownPackage : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ta := NewAClient(conn)\n\ta.Get(ctx)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\ta := ", "NewAClient") ]

def constructorValue : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tn := q.NewAClient\n\tn(conn).Get(ctx)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\tn := q.", "NewAClient") ]

/-- `a` is what `Inner` returns, not the client. -/
def resultOfMethod : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ta := q.NewAClient(conn).Inner()\n\ta.Get(ctx)\n}\n"
  facts :=
    [ chains ("package p\n\nfunc f() {\n\ta := ", "q")
        ("package p\n\nfunc f() {\n\ta := q.", "NewAClient")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn).", "Inner") ]

/-- A field of the client, and a field that has the client's name. -/
def otherSelectors : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\ta.b.Get(ctx)\n\ts.a.Get(ctx)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\ta := q.", "NewAClient") ]

/-- A call with commas inside its one argument, and a comma after it. -/
def oneArgument : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tq.NewAClient(\n\t\tdial(x, y),\n\t).Get(ctx)\n}\n"
  facts :=
    [ chains ("package p\n\nfunc f() {\n\t", "q")
        ("package p\n\nfunc f() {\n\tq.", "NewAClient")
        ("package p\n\nfunc f() {\n\tq.NewAClient(\n\t\tdial(x, y),\n\t).", "Get") ]

/-- No argument, two arguments, or nothing between `New` and `Client`. -/
def otherConstructors : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tq.NewAClient().Get(ctx)\n\tq.NewAClient(conn, x).Get(ctx)\n\tq.NewClient(conn).Get(ctx)\n\tq.NewAConnection(conn).Get(ctx)\n\tq.MakeAClient(conn).Get(ctx)\n}\n"
  facts := []

/-- A function, a method, and a method of an interface. -/
def declarations : Mitos.GoldenFile where
  file := "package p\n\nfunc NewAClient(cc C) A {}\nfunc (s *S) NewBClient(cc C) B {}\n\ntype T interface {\n\tNewCClient(cc C) D\n}\n"
  facts := []

/-- Comments and literals hold no code. An offset counts bytes. -/
def hidden : Mitos.GoldenFile where
  file := "package p\n\n// q.NewAClient(é).Get(ctx)\nfunc f() {\n\tg(\"q.NewAClient(conn).Get(ctx)\")\n\tq.NewAClient(conn). /* .Put( */ Get(ctx)\n}\n"
  facts :=
    [ chains ("package p\n\n// q.NewAClient(é).Get(ctx)\nfunc f() {\n\tg(\"q.NewAClient(conn).Get(ctx)\")\n\t", "q")
        ("package p\n\n// q.NewAClient(é).Get(ctx)\nfunc f() {\n\tg(\"q.NewAClient(conn).Get(ctx)\")\n\tq.", "NewAClient")
        ("package p\n\n// q.NewAClient(é).Get(ctx)\nfunc f() {\n\tg(\"q.NewAClient(conn).Get(ctx)\")\n\tq.NewAClient(conn). /* .Put( */ ", "Get") ]

/-- A bracket on the next line starts a new statement. `Do` is no method of a client. -/
def lineEnds : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tn := q.NewAClient\n\t(*p).Do(ctx)\n\ta := q.NewBClient(conn)\n\tg := a.Put\n\t(*h)(ctx)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\tn := q.", "NewAClient"),
      missed ("package p\n\nfunc f() {\n\tn := q.NewAClient\n\t(*p).Do(ctx)\n\ta := q.", "NewBClient") ]

/-- Space before the arguments. -/
def spaced : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tq.NewAClient (conn).Get(ctx)\n\tNewBClient (conn)\n\tq.NewCClient(conn).Get (ctx)\n\tcc.Invoke (ctx, m, in, out)\n\tcc.NewStream (ctx, d, m)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\tq.", "NewAClient"),
      missed ("package p\n\nfunc f() {\n\tq.NewAClient (conn).Get(ctx)\n\t", "NewBClient"),
      missed ("package p\n\nfunc f() {\n\tq.NewAClient (conn).Get(ctx)\n\tNewBClient (conn)\n\tq.", "NewCClient") ]

/-- A bracket after a keyword holds no arguments. -/
def inHeaders : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\tif(a), w = other, 1; w > 0 {\n\t}\n\ta.Get(ctx)\n\tb := q.NewBClient(conn)\n\tfor(b) = range ch {\n\t}\n\tb.Get(ctx)\n\tc := q.NewCClient(conn)\n\tswitch(c), w = other, 1; {\n\t}\n\tc.Get(ctx)\n\td := q.NewDClient(conn)\n\tselect {\n\tcase(d), ok = <-ch:\n\t}\n\td.Get(ctx)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\ta := q.", "NewAClient"),
      missed ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\tif(a), w = other, 1; w > 0 {\n\t}\n\ta.Get(ctx)\n\tb := q.", "NewBClient"),
      missed ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\tif(a), w = other, 1; w > 0 {\n\t}\n\ta.Get(ctx)\n\tb := q.NewBClient(conn)\n\tfor(b) = range ch {\n\t}\n\tb.Get(ctx)\n\tc := q.", "NewCClient"),
      missed ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\tif(a), w = other, 1; w > 0 {\n\t}\n\ta.Get(ctx)\n\tb := q.NewBClient(conn)\n\tfor(b) = range ch {\n\t}\n\tb.Get(ctx)\n\tc := q.NewCClient(conn)\n\tswitch(c), w = other, 1; {\n\t}\n\tc.Get(ctx)\n\td := q.", "NewDClient") ]

/-- A parameter with dots, and a constant that a group declares. -/
def otherParameters : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\tg(func(a ...B) { a.Get(ctx) })\n\tb := q.NewBClient(conn)\n\t{\n\t\tconst (\n\t\t\tx = iota\n\t\t\tb\n\t\t)\n\t\tb.Get(ctx)\n\t}\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\ta := q.", "NewAClient"),
      missed ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\tg(func(a ...B) { a.Get(ctx) })\n\tb := q.", "NewBClient") ]

/-- `q` is a parameter with dots. -/
def variadicPackage : Mitos.GoldenFile where
  file := "package p\n\nfunc f(q ...Q) {\n\tq.NewAClient(conn).Get(ctx)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f(q ...Q) {\n\tq.", "NewAClient") ]

/-- The last argument of a call whose result is compared. -/
def comparedLast : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\tok := same(b, a) == g(a)\n\ta.Get(ctx)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\ta := q.", "NewAClient"),
      calls ("package p\n\nfunc f() {\n\t", "a")
        ("package p\n\nfunc f() {\n\ta := ", "q")
        ("package p\n\nfunc f() {\n\ta := q.", "NewAClient")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\tok := same(b, a) == g(a)\n\t", "a")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\tok := same(b, a) == g(a)\n\ta.", "Get") ]

/-- The brackets before the name are those of a type. -/
def afterFuncType : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tvar g func()\n\tNewAClient(conn).Get(ctx)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\tvar g func()\n\t", "NewAClient") ]

/-- The first `a` is a parameter. -/
def usedBefore : Mitos.GoldenFile where
  file := "package p\n\nfunc f(a B) {\n\ta.Get(ctx)\n\t{\n\t\ta := q.NewAClient(conn)\n\t\ta.Put(ctx)\n\t}\n}\n"
  facts :=
    [ calls ("package p\n\nfunc f(a B) {\n\ta.Get(ctx)\n\t{\n\t\t", "a")
        ("package p\n\nfunc f(a B) {\n\ta.Get(ctx)\n\t{\n\t\ta := ", "q")
        ("package p\n\nfunc f(a B) {\n\ta.Get(ctx)\n\t{\n\t\ta := q.", "NewAClient")
        ("package p\n\nfunc f(a B) {\n\ta.Get(ctx)\n\t{\n\t\ta := q.NewAClient(conn)\n\t\t", "a")
        ("package p\n\nfunc f(a B) {\n\ta.Get(ctx)\n\t{\n\t\ta := q.NewAClient(conn)\n\t\ta.", "Put") ]

/-- A call before the dot, and a comparison that is no statement. -/
def otherQualifiers : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tg().NewAClient(conn).Get(ctx)\n\tok = a == q.NewBClient(conn)\n\ta.Get(ctx)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\tg().", "NewAClient"),
      missed ("package p\n\nfunc f() {\n\tg().NewAClient(conn).Get(ctx)\n\tok = a == q.", "NewBClient") ]

/-- A constructor of the file's own package that is not called. -/
def ownValue : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tn := NewAClient\n\tn(conn).Get(ctx)\n}\n"
  facts := []

/-- A comma in square brackets, and a comma in a call before the last argument. -/
def indexArgument : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ta := q.NewAClient(dial[x, y])\n\ta.Get(ctx)\n\tsame(g(), a)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\ta := q.", "NewAClient"),
      calls ("package p\n\nfunc f() {\n\t", "a")
        ("package p\n\nfunc f() {\n\ta := ", "q")
        ("package p\n\nfunc f() {\n\ta := q.", "NewAClient")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(dial[x, y])\n\t", "a")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(dial[x, y])\n\ta.", "Get") ]

/-- A `case` of an inner `switch` does not end the block. -/
def innerSwitch : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\tswitch {\n\tcase x:\n\t\ta.Get(ctx)\n\t}\n}\n"
  facts :=
    [ calls ("package p\n\nfunc f() {\n\t", "a")
        ("package p\n\nfunc f() {\n\ta := ", "q")
        ("package p\n\nfunc f() {\n\ta := q.", "NewAClient")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\tswitch {\n\tcase x:\n\t\t", "a")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\tswitch {\n\tcase x:\n\t\ta.", "Get") ]

def defaultClause : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\ta := q.NewAClient(conn)\n\t\ta.Get(ctx)\n\tdefault:\n\t\ta.Put(ctx)\n\t}\n}\n"
  facts :=
    [ calls ("package p\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\t", "a")
        ("package p\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\ta := ", "q")
        ("package p\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\ta := q.", "NewAClient")
        ("package p\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\ta := q.NewAClient(conn)\n\t\t", "a")
        ("package p\n\nfunc f() {\n\tswitch {\n\tcase x:\n\t\ta := q.NewAClient(conn)\n\t\ta.", "Get") ]

/-- A group of constants that ends before the client. -/
def constBefore : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tconst (\n\t\tx = iota\n\t)\n\ta := q.NewAClient(conn)\n\ta.Get(ctx)\n\tstore(a)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\tconst (\n\t\tx = iota\n\t)\n\ta := q.", "NewAClient"),
      calls ("package p\n\nfunc f() {\n\tconst (\n\t\tx = iota\n\t)\n\t", "a")
        ("package p\n\nfunc f() {\n\tconst (\n\t\tx = iota\n\t)\n\ta := ", "q")
        ("package p\n\nfunc f() {\n\tconst (\n\t\tx = iota\n\t)\n\ta := q.", "NewAClient")
        ("package p\n\nfunc f() {\n\tconst (\n\t\tx = iota\n\t)\n\ta := q.NewAClient(conn)\n\t", "a")
        ("package p\n\nfunc f() {\n\tconst (\n\t\tx = iota\n\t)\n\ta := q.NewAClient(conn)\n\ta.", "Get") ]

/-- Fields with the names of the client and of the package. -/
def sameField : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\ta.Get(ctx)\n\ts.a = nil\n\ts.q = nil\n}\n"
  facts :=
    [ calls ("package p\n\nfunc f() {\n\t", "a")
        ("package p\n\nfunc f() {\n\ta := ", "q")
        ("package p\n\nfunc f() {\n\ta := q.", "NewAClient")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\t", "a")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\ta.", "Get") ]

def bracketsAfterSemicolon : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\tx = 0;(a), w = other, 1\n\ta.Get(ctx)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\ta := q.", "NewAClient") ]

/-- The next line is a call too. -/
def nextCall : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\ta.Get(ctx)\n\tstore(a)\n\tg(ctx)\n}\n"
  facts :=
    [ missed ("package p\n\nfunc f() {\n\ta := q.", "NewAClient"),
      calls ("package p\n\nfunc f() {\n\t", "a")
        ("package p\n\nfunc f() {\n\ta := ", "q")
        ("package p\n\nfunc f() {\n\ta := q.", "NewAClient")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\t", "a")
        ("package p\n\nfunc f() {\n\ta := q.NewAClient(conn)\n\ta.", "Get") ]

/-- Methods with other names. -/
def otherMethods : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tcc.Dial(ctx, m, in, out)\n\tcc.Stream(ctx, d, m)\n}\n"
  facts := []

def spacedDeclaration : Mitos.GoldenFile where
  file := "package p\n\nfunc NewAClient (cc C) A {}\n"
  facts := []

def model.examples : Mitos.ModelExamples where
  golden := [
    twoClients,
    chained,
    rawCalls,
    notRaw,
    imports,
    notCalled,
    alsoPassedOn,
    methodValue,
    setAgain,
    setInParentheses,
    setInList,
    addressTaken,
    declaredAgain,
    parameter,
    inClosure,
    inHeader,
    inFor,
    inSwitch,
    twoVariables,
    secondVariable,
    otherClause,
    otherBlock,
    shadowedPackage,
    fieldOfPackageName,
    ownPackage,
    constructorValue,
    resultOfMethod,
    otherSelectors,
    oneArgument,
    otherConstructors,
    declarations,
    hidden,
    lineEnds,
    spaced,
    inHeaders,
    otherParameters,
    variadicPackage,
    comparedLast,
    afterFuncType,
    usedBefore,
    otherQualifiers,
    ownValue,
    indexArgument,
    innerSwitch,
    defaultClause,
    constBefore,
    sameField,
    bracketsAfterSemicolon,
    nextCall,
    otherMethods,
    spacedDeclaration ]

end Models.GoGrpcClient
