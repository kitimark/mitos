module

public import Mitos.Core

@[expose] public section

namespace Models.GoGrpcServer

/-- A name and the text of the file before it. -/
abbrev Place : Type := String × String

def Place.field (name : String) (p : Place) : Mitos.Field := ⟨name, .after p.1 p.2, p.2⟩

/-- The golden fact of a register function of another package. -/
def regs (package register : Place) : Mitos.GoldenFact where
  obs := ⟨"grpc.registration", [package.field "package", register.field "register"]⟩
  ident := none
  scope := .runtime

/-- The golden fact of a handler type of the same package. -/
def gives (register type_ : Place) : Mitos.GoldenFact where
  obs := ⟨"grpc.handler", [register.field "register", type_.field "type"]⟩
  ident := none
  scope := .runtime

/-- The golden fact of a register function with no qualifier. -/
def regsOwn (register : Place) : Mitos.GoldenFact where
  obs := ⟨"grpc.registration", [register.field "register"]⟩
  ident := none
  scope := .runtime

/-- The golden fact of a handler type of another package. -/
def givesOf (register package type_ : Place) : Mitos.GoldenFact where
  obs := ⟨"grpc.handler", [register.field "register", package.field "package", type_.field "type"]⟩
  ident := none
  scope := .runtime

/-- The golden fact of a handler whose type the call does not show. -/
def handlerMissed (register : Place) : Mitos.GoldenFact where
  obs := ⟨"grpc.handler-gap", [register.field "register"]⟩
  ident := none
  scope := .runtime
  gap := true

/-- The golden fact of a registration that is not followed. -/
def regMissed (register : Place) : Mitos.GoldenFact where
  obs := ⟨"grpc.registration-gap", [register.field "register"]⟩
  ident := none
  scope := .runtime
  gap := true

/-- The golden fact of a method that may be a handler. -/
def mayHandle (package type_ method : Place) : Mitos.GoldenFact where
  obs := ⟨"go.method", [package.field "package", type_.field "type", method.field "method"]⟩
  ident := none
  scope := .runtime

/-- Two registrations. Each handler has the type in its own call. -/
def twoServers : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tq.RegisterAServer(s, &T{})\n\tz.RegisterBServer(s, U{a: 1})\n}\n"
  facts :=
    [ regs ("package p\n\nfunc f() {\n\t", "q")
        ("package p\n\nfunc f() {\n\tq.", "RegisterAServer"),
      gives ("package p\n\nfunc f() {\n\tq.", "RegisterAServer")
        ("package p\n\nfunc f() {\n\tq.RegisterAServer(s, &", "T"),
      regs ("package p\n\nfunc f() {\n\tq.RegisterAServer(s, &T{})\n\t", "z")
        ("package p\n\nfunc f() {\n\tq.RegisterAServer(s, &T{})\n\tz.", "RegisterBServer"),
      gives ("package p\n\nfunc f() {\n\tq.RegisterAServer(s, &T{})\n\tz.", "RegisterBServer")
        ("package p\n\nfunc f() {\n\tq.RegisterAServer(s, &T{})\n\tz.RegisterBServer(s, ", "U") ]

/-- Handler types of other packages. -/
def otherPackages : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tRegisterAServer(s, &h.T{})\n\tRegisterBServer(s, k.U{})\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\t", "RegisterAServer"),
      givesOf ("package p\n\nfunc f() {\n\t", "RegisterAServer")
        ("package p\n\nfunc f() {\n\tRegisterAServer(s, &", "h")
        ("package p\n\nfunc f() {\n\tRegisterAServer(s, &h.", "T"),
      regsOwn ("package p\n\nfunc f() {\n\tRegisterAServer(s, &h.T{})\n\t", "RegisterBServer"),
      givesOf ("package p\n\nfunc f() {\n\tRegisterAServer(s, &h.T{})\n\t", "RegisterBServer")
        ("package p\n\nfunc f() {\n\tRegisterAServer(s, &h.T{})\n\tRegisterBServer(s, ", "k")
        ("package p\n\nfunc f() {\n\tRegisterAServer(s, &h.T{})\n\tRegisterBServer(s, k.", "U") ]

/-- A variable that the same block sets to a literal. -/
def variables : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tx := &T{}\n\ty := k.U{b: c{}}\n\tx.a = 1\n\tRegisterAServer(s, x)\n\tRegisterBServer(s, y)\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\tx := &T{}\n\ty := k.U{b: c{}}\n\tx.a = 1\n\t", "RegisterAServer"),
      gives ("package p\n\nfunc f() {\n\tx := &T{}\n\ty := k.U{b: c{}}\n\tx.a = 1\n\t", "RegisterAServer")
        ("package p\n\nfunc f() {\n\tx := &", "T"),
      regsOwn ("package p\n\nfunc f() {\n\tx := &T{}\n\ty := k.U{b: c{}}\n\tx.a = 1\n\tRegisterAServer(s, x)\n\t", "RegisterBServer"),
      givesOf ("package p\n\nfunc f() {\n\tx := &T{}\n\ty := k.U{b: c{}}\n\tx.a = 1\n\tRegisterAServer(s, x)\n\t", "RegisterBServer")
        ("package p\n\nfunc f() {\n\tx := &T{}\n\ty := ", "k")
        ("package p\n\nfunc f() {\n\tx := &T{}\n\ty := k.", "U") ]

/-- The receiver of the method that holds the call. -/
def receivers : Mitos.GoldenFile where
  file := "package p\n\nfunc (x *T) serve() {\n\tRegisterAServer(s, x)\n}\n\nfunc (x U) serve() {\n\tRegisterBServer(s, x)\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc (x *T) serve() {\n\t", "RegisterAServer"),
      gives ("package p\n\nfunc (x *T) serve() {\n\t", "RegisterAServer")
        ("package p\n\nfunc (x *", "T"),
      regsOwn ("package p\n\nfunc (x *T) serve() {\n\tRegisterAServer(s, x)\n}\n\nfunc (x U) serve() {\n\t", "RegisterBServer"),
      gives ("package p\n\nfunc (x *T) serve() {\n\tRegisterAServer(s, x)\n}\n\nfunc (x U) serve() {\n\t", "RegisterBServer")
        ("package p\n\nfunc (x *T) serve() {\n\tRegisterAServer(s, x)\n}\n\nfunc (x ", "U") ]

/-- A comma after the last argument. -/
def onLines : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tRegisterAServer(\n\t\tdial(a, b),\n\t\t&T{a: 1, b: 2},\n\t)\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\t", "RegisterAServer"),
      gives ("package p\n\nfunc f() {\n\t", "RegisterAServer")
        ("package p\n\nfunc f() {\n\tRegisterAServer(\n\t\tdial(a, b),\n\t\t&", "T") ]

/-- A function gives the handler, or a field holds it. -/
def handlerCalls : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tRegisterAServer(s, build())\n\tRegisterBServer(s, x.a)\n\tRegisterCServer(both())\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f() {\n\t", "RegisterAServer"),
      regsOwn ("package p\n\nfunc f() {\n\tRegisterAServer(s, build())\n\t", "RegisterBServer"),
      handlerMissed ("package p\n\nfunc f() {\n\tRegisterAServer(s, build())\n\t", "RegisterBServer"),
      regsOwn ("package p\n\nfunc f() {\n\tRegisterAServer(s, build())\n\tRegisterBServer(s, x.a)\n\t", "RegisterCServer"),
      handlerMissed ("package p\n\nfunc f() {\n\tRegisterAServer(s, build())\n\tRegisterBServer(s, x.a)\n\t", "RegisterCServer") ]

/-- The literal is only the start of the value, or inside it. -/
def notWhole : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tRegisterAServer(s, T{}.build())\n\tRegisterBServer(s, wrap(&T{}))\n\tx := T{}.build()\n\tRegisterCServer(s, x)\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f() {\n\t", "RegisterAServer"),
      regsOwn ("package p\n\nfunc f() {\n\tRegisterAServer(s, T{}.build())\n\t", "RegisterBServer"),
      handlerMissed ("package p\n\nfunc f() {\n\tRegisterAServer(s, T{}.build())\n\t", "RegisterBServer"),
      regsOwn ("package p\n\nfunc f() {\n\tRegisterAServer(s, T{}.build())\n\tRegisterBServer(s, wrap(&T{}))\n\tx := T{}.build()\n\t", "RegisterCServer"),
      handlerMissed ("package p\n\nfunc f() {\n\tRegisterAServer(s, T{}.build())\n\tRegisterBServer(s, wrap(&T{}))\n\tx := T{}.build()\n\t", "RegisterCServer") ]

/-- The second argument is not the last. -/
def threeArguments : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tRegisterAServer(ctx, T{}, h)\n\tx := T{}\n\tRegisterBServer(ctx, x, h)\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f() {\n\t", "RegisterAServer"),
      regsOwn ("package p\n\nfunc f() {\n\tRegisterAServer(ctx, T{}, h)\n\tx := T{}\n\t", "RegisterBServer"),
      handlerMissed ("package p\n\nfunc f() {\n\tRegisterAServer(ctx, T{}, h)\n\tx := T{}\n\t", "RegisterBServer") ]

def structLiteral : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tRegisterAServer(s, struct{ B }{x})\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f() {\n\t", "RegisterAServer") ]

/-- `T` is a type of the function, alone or in a group. -/
def localType : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ttype T struct{ *B }\n\tRegisterAServer(s, &T{b})\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\ttype T struct{ *B }\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f() {\n\ttype T struct{ *B }\n\t", "RegisterAServer") ]

def localGroup : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ttype (\n\t\tU int\n\t\tT struct{ *B }\n\t)\n\tRegisterAServer(s, &T{b})\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\ttype (\n\t\tU int\n\t\tT struct{ *B }\n\t)\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f() {\n\ttype (\n\t\tU int\n\t\tT struct{ *B }\n\t)\n\t", "RegisterAServer") ]

def typeParameter : Mitos.GoldenFile where
  file := "package p\n\nfunc f[K, T any]() {\n\tRegisterAServer(s, &T{})\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f[K, T any]() {\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f[K, T any]() {\n\t", "RegisterAServer") ]

def typeParameterOf : Mitos.GoldenFile where
  file := "package p\n\nfunc f[T ~struct{}]() {\n\tRegisterAServer(s, &T{})\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f[T ~struct{}]() {\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f[T ~struct{}]() {\n\t", "RegisterAServer") ]

def variableSetAgain : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tx := &T{}\n\t{\n\t\tx := y\n\t\tRegisterAServer(s, x)\n\t}\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\tx := &T{}\n\t{\n\t\tx := y\n\t\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f() {\n\tx := &T{}\n\t{\n\t\tx := y\n\t\t", "RegisterAServer") ]

def variableOfHeader : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tif x := (T{}); ok {\n\t\tRegisterAServer(s, x)\n\t}\n\tfor x := &T{}; ok; {\n\t\tRegisterBServer(s, x)\n\t}\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\tif x := (T{}); ok {\n\t\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f() {\n\tif x := (T{}); ok {\n\t\t", "RegisterAServer"),
      regsOwn ("package p\n\nfunc f() {\n\tif x := (T{}); ok {\n\t\tRegisterAServer(s, x)\n\t}\n\tfor x := &T{}; ok; {\n\t\t", "RegisterBServer"),
      handlerMissed ("package p\n\nfunc f() {\n\tif x := (T{}); ok {\n\t\tRegisterAServer(s, x)\n\t}\n\tfor x := &T{}; ok; {\n\t\t", "RegisterBServer") ]

def variableOfBlock : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\t{\n\t\tx := &T{}\n\t}\n\tRegisterAServer(s, x)\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\t{\n\t\tx := &T{}\n\t}\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f() {\n\t{\n\t\tx := &T{}\n\t}\n\t", "RegisterAServer") ]

/-- The receiver of another method. -/
def otherFunction : Mitos.GoldenFile where
  file := "package p\n\nfunc (x *T) serve() {}\n\nfunc f() {\n\tRegisterAServer(s, x)\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc (x *T) serve() {}\n\nfunc f() {\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc (x *T) serve() {}\n\nfunc f() {\n\t", "RegisterAServer") ]

def receiverSetAgain : Mitos.GoldenFile where
  file := "package p\n\nfunc (x *T) serve() {\n\tx := y\n\tRegisterAServer(s, x)\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc (x *T) serve() {\n\tx := y\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc (x *T) serve() {\n\tx := y\n\t", "RegisterAServer") ]

/-- `h` is a variable, so `h.T` is no type of a package. -/
def shadowedHandler : Mitos.GoldenFile where
  file := "package p\n\nfunc f(h H) {\n\tRegisterAServer(s, &h.T{})\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f(h H) {\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f(h H) {\n\t", "RegisterAServer") ]

/-- `q` is a variable, so the function may be anything. -/
def shadowedPackage : Mitos.GoldenFile where
  file := "package p\n\nfunc f(q Q) {\n\tq.RegisterAServer(s, &T{})\n\tx.q.RegisterBServer(s, &U{})\n}\n"
  facts :=
    [ regMissed ("package p\n\nfunc f(q Q) {\n\tq.", "RegisterAServer"),
      gives ("package p\n\nfunc f(q Q) {\n\tq.", "RegisterAServer")
        ("package p\n\nfunc f(q Q) {\n\tq.RegisterAServer(s, &", "T"),
      regMissed ("package p\n\nfunc f(q Q) {\n\tq.RegisterAServer(s, &T{})\n\tx.q.", "RegisterBServer"),
      gives ("package p\n\nfunc f(q Q) {\n\tq.RegisterAServer(s, &T{})\n\tx.q.", "RegisterBServer")
        ("package p\n\nfunc f(q Q) {\n\tq.RegisterAServer(s, &T{})\n\tx.q.RegisterBServer(s, &", "U") ]

/-- A register function that is not called. -/
def registerValue : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\treg := q.RegisterAServer\n\treg(s, &T{})\n\tg(RegisterBServer)\n}\n"
  facts :=
    [ regMissed ("package p\n\nfunc f() {\n\treg := q.", "RegisterAServer"),
      regMissed ("package p\n\nfunc f() {\n\treg := q.RegisterAServer\n\treg(s, &T{})\n\tg(", "RegisterBServer") ]

/-- A service registered without its generated function. A call with no argument registers nothing. -/
def byHand : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ts.RegisterService(&d, x)\n\tg := s.RegisterService\n\ts.RegisterService()\n}\n"
  facts :=
    [ regMissed ("package p\n\nfunc f() {\n\ts.", "RegisterService"),
      regMissed ("package p\n\nfunc f() {\n\ts.RegisterService(&d, x)\n\tg := s.", "RegisterService") ]

/-- A method `RegisterService` that passes on its own first parameter. -/
def passedOn : Mitos.GoldenFile where
  file := "package p\n\nfunc (g *G) RegisterService(d *D, x any) {\n\tg.s.RegisterService(d, x)\n}\n"
  facts := []

/-- It passes on another value, or it is not a method. -/
def notPassedOn : Mitos.GoldenFile where
  file := "package p\n\nfunc (g *G) RegisterService(d *D, x any) {\n\td = other\n\tg.s.RegisterService(d, x)\n}\n\nfunc RegisterService(d *D, x any) {\n\ts.RegisterService(d, x)\n}\n"
  facts :=
    [ regMissed ("package p\n\nfunc (g *G) RegisterService(d *D, x any) {\n\td = other\n\tg.s.", "RegisterService"),
      regMissed ("package p\n\nfunc (g *G) RegisterService(d *D, x any) {\n\td = other\n\tg.s.RegisterService(d, x)\n}\n\nfunc RegisterService(d *D, x any) {\n\ts.", "RegisterService") ]

def otherParameter : Mitos.GoldenFile where
  file := "package p\n\nfunc (g *G) RegisterService(n int, d *D) {\n\tg.s.RegisterService(d, n)\n}\n\nfunc (g *G) other(d *D) {\n\tg.s.RegisterService(n, d)\n}\n"
  facts :=
    [ regMissed ("package p\n\nfunc (g *G) RegisterService(n int, d *D) {\n\tg.s.", "RegisterService"),
      regMissed ("package p\n\nfunc (g *G) RegisterService(n int, d *D) {\n\tg.s.RegisterService(d, n)\n}\n\nfunc (g *G) other(d *D) {\n\tg.s.", "RegisterService") ]

/-- A function, a method, and a method of an interface. Three other names. -/
def declarations : Mitos.GoldenFile where
  file := "package p\n\nfunc RegisterAServer(s S, h A) {}\nfunc (g *G) RegisterBServer(h B) {}\n\ntype T interface {\n\tRegisterCServer(s S, h C)\n}\n\nfunc f() {\n\tRegisterServer(s, h)\n\tRegisterGreeter(s, h)\n\tInstallGreeterServer(s, h)\n}\n"
  facts := []

/-- The four forms of a receiver, and the forms of a last result `error`. -/
def methods : Mitos.GoldenFile where
  file := "package p\n\nfunc (x *A) Get(c C, r *R) (*Q, error) {}\nfunc (x B) Watch(r *R) error {}\nfunc (*C) Put() (q Q, err error) {}\nfunc (D) List() (\n\tQ,\n\terror,\n) {}\n"
  facts :=
    [ mayHandle ("package ", "p")
        ("package p\n\nfunc (x *", "A")
        ("package p\n\nfunc (x *A) ", "Get"),
      mayHandle ("package ", "p")
        ("package p\n\nfunc (x *A) Get(c C, r *R) (*Q, error) {}\nfunc (x ", "B")
        ("package p\n\nfunc (x *A) Get(c C, r *R) (*Q, error) {}\nfunc (x B) ", "Watch"),
      mayHandle ("package ", "p")
        ("package p\n\nfunc (x *A) Get(c C, r *R) (*Q, error) {}\nfunc (x B) Watch(r *R) error {}\nfunc (*", "C")
        ("package p\n\nfunc (x *A) Get(c C, r *R) (*Q, error) {}\nfunc (x B) Watch(r *R) error {}\nfunc (*C) ", "Put"),
      mayHandle ("package ", "p")
        ("package p\n\nfunc (x *A) Get(c C, r *R) (*Q, error) {}\nfunc (x B) Watch(r *R) error {}\nfunc (*C) Put() (q Q, err error) {}\nfunc (", "D")
        ("package p\n\nfunc (x *A) Get(c C, r *R) (*Q, error) {}\nfunc (x B) Watch(r *R) error {}\nfunc (*C) Put() (q Q, err error) {}\nfunc (D) ", "List") ]

/-- No handler has a small letter, another last result or no receiver. A generic type is not read. -/
def notMethods : Mitos.GoldenFile where
  file := "package p\n\nfunc (x *A) get() error {}\nfunc (x *A) Close() {}\nfunc (x *A) Name() (error, string) {}\nfunc Get() error {}\nfunc (x *G[K]) Get() error {}\n"
  facts := []

/-- A file with no package clause is not Go. -/
def noPackage : Mitos.GoldenFile where
  file := "func (x T) Get() error {}\n"
  facts := []

/-- Comments and literals hold no code. An offset counts bytes. -/
def hidden : Mitos.GoldenFile where
  file := "package p\n\n// q.RegisterAServer(s, é)\nfunc f() {\n\tg(\"q.RegisterAServer(s, x)\")\n\tRegisterAServer(s /* , U{} */, &T{})\n}\n"
  facts :=
    [ regsOwn ("package p\n\n// q.RegisterAServer(s, é)\nfunc f() {\n\tg(\"q.RegisterAServer(s, x)\")\n\t", "RegisterAServer"),
      gives ("package p\n\n// q.RegisterAServer(s, é)\nfunc f() {\n\tg(\"q.RegisterAServer(s, x)\")\n\t", "RegisterAServer")
        ("package p\n\n// q.RegisterAServer(s, é)\nfunc f() {\n\tg(\"q.RegisterAServer(s, x)\")\n\tRegisterAServer(s /* , U{} */, &", "T") ]

/-- A bracket on the next line starts a new statement, and a block is no literal. -/
def lineEnds : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\treg := q.RegisterAServer\n\t(*p).Get()\n\ty := k.Default\n\t{\n\t\t_ = 1\n\t}\n\tRegisterBServer(s, y)\n}\n"
  facts :=
    [ regMissed ("package p\n\nfunc f() {\n\treg := q.", "RegisterAServer"),
      regsOwn ("package p\n\nfunc f() {\n\treg := q.RegisterAServer\n\t(*p).Get()\n\ty := k.Default\n\t{\n\t\t_ = 1\n\t}\n\t", "RegisterBServer"),
      handlerMissed ("package p\n\nfunc f() {\n\treg := q.RegisterAServer\n\t(*p).Get()\n\ty := k.Default\n\t{\n\t\t_ = 1\n\t}\n\t", "RegisterBServer") ]

/-- Space before the arguments or the literal's body. -/
def spaced : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tRegisterAServer (s, &T{})\n\tRegisterBServer(s, &T {})\n}\n"
  facts :=
    [ regMissed ("package p\n\nfunc f() {\n\t", "RegisterAServer"),
      regsOwn ("package p\n\nfunc f() {\n\tRegisterAServer (s, &T{})\n\t", "RegisterBServer"),
      handlerMissed ("package p\n\nfunc f() {\n\tRegisterAServer (s, &T{})\n\t", "RegisterBServer") ]

/-- The last result only ends in the word `error`. -/
def otherResults : Mitos.GoldenFile where
  file := "package p\n\nfunc (x *A) Errs() (int, []error) {}\nfunc (x *A) Chan() (chan error) {}\nfunc (x *A) Named() (c chan error) {}\nfunc (x *A) Ptr() (*error) {}\nfunc (x *A) Fn() (int, func() error) {}\nfunc (x *A) Map() (int, map[string]error) {}\n"
  facts := []

/-- One result in brackets, and two of one type. -/
def errorResults : Mitos.GoldenFile where
  file := "package p\n\nfunc (x *A) One() (error) {}\nfunc (x *A) Two() (a, b error) {}\nfunc (x *A) Err() (err error) {}\n"
  facts :=
    [ mayHandle ("package ", "p")
        ("package p\n\nfunc (x *", "A")
        ("package p\n\nfunc (x *A) ", "One"),
      mayHandle ("package ", "p")
        ("package p\n\nfunc (x *A) One() (error) {}\nfunc (x *", "A")
        ("package p\n\nfunc (x *A) One() (error) {}\nfunc (x *A) ", "Two"),
      mayHandle ("package ", "p")
        ("package p\n\nfunc (x *A) One() (error) {}\nfunc (x *A) Two() (a, b error) {}\nfunc (x *", "A")
        ("package p\n\nfunc (x *A) One() (error) {}\nfunc (x *A) Two() (a, b error) {}\nfunc (x *A) ", "Err") ]

/-- The type parameter of a receiver. -/
def receiverParameters : Mitos.GoldenFile where
  file := "package p\n\nfunc (g *G[T]) serve() {\n\tRegisterAServer(s, T{})\n}\n\nfunc (g *H[U, K]) serve() {\n\tRegisterBServer(s, U{})\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc (g *G[T]) serve() {\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc (g *G[T]) serve() {\n\t", "RegisterAServer"),
      regsOwn ("package p\n\nfunc (g *G[T]) serve() {\n\tRegisterAServer(s, T{})\n}\n\nfunc (g *H[U, K]) serve() {\n\t", "RegisterBServer"),
      handlerMissed ("package p\n\nfunc (g *G[T]) serve() {\n\tRegisterAServer(s, T{})\n}\n\nfunc (g *H[U, K]) serve() {\n\t", "RegisterBServer") ]

def lastParameter : Mitos.GoldenFile where
  file := "package p\n\nfunc (g *H[K, T]) serve() {\n\tRegisterAServer(s, T{})\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc (g *H[K, T]) serve() {\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc (g *H[K, T]) serve() {\n\t", "RegisterAServer") ]

def secondParameter : Mitos.GoldenFile where
  file := "package p\n\nfunc f[K any, T ~struct{}]() {\n\tRegisterAServer(s, T{})\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f[K any, T ~struct{}]() {\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f[K any, T ~struct{}]() {\n\t", "RegisterAServer") ]

def bracketParameter : Mitos.GoldenFile where
  file := "package p\n\nfunc f[K any, T (C)]() {\n\tRegisterAServer(s, T{})\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f[K any, T (C)]() {\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f[K any, T (C)]() {\n\t", "RegisterAServer") ]

def sharedConstraint : Mitos.GoldenFile where
  file := "package p\n\nfunc f[T, K any]() {\n\tRegisterAServer(s, T{})\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f[T, K any]() {\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f[T, K any]() {\n\t", "RegisterAServer") ]

def pointerConstraint : Mitos.GoldenFile where
  file := "package p\n\nfunc f[K any, T *K]() {\n\tRegisterAServer(s, T{})\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f[K any, T *K]() {\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f[K any, T *K]() {\n\t", "RegisterAServer") ]

def sliceConstraint : Mitos.GoldenFile where
  file := "package p\n\nfunc f[K any, T []K]() {\n\tRegisterAServer(s, T{})\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f[K any, T []K]() {\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f[K any, T []K]() {\n\t", "RegisterAServer") ]

def channelConstraint : Mitos.GoldenFile where
  file := "package p\n\nfunc f[K any, T <-chan K]() {\n\tRegisterAServer(s, T{})\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f[K any, T <-chan K]() {\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f[K any, T <-chan K]() {\n\t", "RegisterAServer") ]

def threeParameters : Mitos.GoldenFile where
  file := "package p\n\nfunc f[K, T, U any]() {\n\tRegisterAServer(s, T{})\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f[K, T, U any]() {\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f[K, T, U any]() {\n\t", "RegisterAServer") ]

/-- The type of the package is also a key, a type argument and a qualifier. -/
def typeUses : Mitos.GoldenFile where
  file := "package p\n\ntype T struct{}\n\nfunc f() {\n\ttype U struct{}\n\tvar m map[T]int\n\tvar l [T.n]int\n\tRegisterAServer(s, &T{})\n}\n"
  facts :=
    [ regsOwn ("package p\n\ntype T struct{}\n\nfunc f() {\n\ttype U struct{}\n\tvar m map[T]int\n\tvar l [T.n]int\n\t", "RegisterAServer"),
      gives ("package p\n\ntype T struct{}\n\nfunc f() {\n\ttype U struct{}\n\tvar m map[T]int\n\tvar l [T.n]int\n\t", "RegisterAServer")
        ("package p\n\ntype T struct{}\n\nfunc f() {\n\ttype U struct{}\n\tvar m map[T]int\n\tvar l [T.n]int\n\tRegisterAServer(s, &", "T") ]

/-- `x` is a slice in the function literal. -/
def variadic : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tx := &T{}\n\tg := func(x ...U) { RegisterAServer(s, x) }\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\tx := &T{}\n\tg := func(x ...U) { ", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f() {\n\tx := &T{}\n\tg := func(x ...U) { ", "RegisterAServer") ]

/-- The function is a parameter, so it may be anything. -/
def shadowedRegister : Mitos.GoldenFile where
  file := "package p\n\nfunc f(RegisterAServer func(S, A)) {\n\tRegisterAServer(s, &T{})\n}\n"
  facts :=
    [ regMissed ("package p\n\nfunc f(", "RegisterAServer"),
      regMissed ("package p\n\nfunc f(RegisterAServer func(S, A)) {\n\t", "RegisterAServer"),
      gives ("package p\n\nfunc f(RegisterAServer func(S, A)) {\n\t", "RegisterAServer")
        ("package p\n\nfunc f(RegisterAServer func(S, A)) {\n\tRegisterAServer(s, &", "T") ]

/-- The function is also an argument. -/
def passedAndCalled : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tg(RegisterAServer)\n\tRegisterAServer(s, &T{})\n}\n"
  facts :=
    [ regMissed ("package p\n\nfunc f() {\n\tg(", "RegisterAServer"),
      regsOwn ("package p\n\nfunc f() {\n\tg(RegisterAServer)\n\t", "RegisterAServer"),
      gives ("package p\n\nfunc f() {\n\tg(RegisterAServer)\n\t", "RegisterAServer")
        ("package p\n\nfunc f() {\n\tg(RegisterAServer)\n\tRegisterAServer(s, &", "T") ]

/-- The brackets before the name are those of a type. -/
def afterFuncType : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tvar stop func()\n\tRegisterAServer(s, &T{})\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\tvar stop func()\n\t", "RegisterAServer"),
      gives ("package p\n\nfunc f() {\n\tvar stop func()\n\t", "RegisterAServer")
        ("package p\n\nfunc f() {\n\tvar stop func()\n\tRegisterAServer(s, &", "T") ]

/-- A method of an interface has no body. -/
def interfaceMethod : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tx.(interface {\n\t\tClose()\n\t\tRegisterService(d *D, x any)\n\t}).RegisterService(d, x)\n}\n"
  facts :=
    [ regMissed ("package p\n\nfunc f() {\n\tx.(interface {\n\t\tClose()\n\t\tRegisterService(d *D, x any)\n\t}).", "RegisterService") ]

/-- The function literal is in no method. -/
def afterMethod : Mitos.GoldenFile where
  file := "package p\n\nfunc (g *G) RegisterService(d *D, x any) {}\n\nvar a = g(func() { s.RegisterService(d, x) })\n\nfunc (x *T) serve() {}\n\nvar b = g(func() { RegisterAServer(s, x) })\n"
  facts :=
    [ regMissed ("package p\n\nfunc (g *G) RegisterService(d *D, x any) {}\n\nvar a = g(func() { s.", "RegisterService"),
      regsOwn ("package p\n\nfunc (g *G) RegisterService(d *D, x any) {}\n\nvar a = g(func() { s.RegisterService(d, x) })\n\nfunc (x *T) serve() {}\n\nvar b = g(func() { ", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc (g *G) RegisterService(d *D, x any) {}\n\nvar a = g(func() { s.RegisterService(d, x) })\n\nfunc (x *T) serve() {}\n\nvar b = g(func() { ", "RegisterAServer") ]

/-- A loop gives `d` another value after the call. -/
def setLater : Mitos.GoldenFile where
  file := "package p\n\nfunc (g *G) RegisterService(d *D, x any) {\n\tfor {\n\t\tg.s.RegisterService(d, x)\n\t\td = other\n\t}\n}\n"
  facts :=
    [ regMissed ("package p\n\nfunc (g *G) RegisterService(d *D, x any) {\n\tfor {\n\t\tg.s.", "RegisterService") ]

/-- Another function has its own `d`. -/
def parameterElsewhere : Mitos.GoldenFile where
  file := "package p\n\nfunc (g *G) RegisterService(d *D, x any) {\n\tg.s.RegisterService(d, x)\n}\n\nfunc f(d *D) {}\n"
  facts := []

/-- The method that passes on its parameter has another name. -/
def otherMethod : Mitos.GoldenFile where
  file := "package p\n\nfunc (g *G) other(d *D, x any) {\n\tg.s.RegisterService(d, x)\n}\n"
  facts :=
    [ regMissed ("package p\n\nfunc (g *G) other(d *D, x any) {\n\tg.s.", "RegisterService") ]

def variableAssigned : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tx := &T{}\n\tx = y\n\tRegisterAServer(s, x)\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\tx := &T{}\n\tx = y\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f() {\n\tx := &T{}\n\tx = y\n\t", "RegisterAServer") ]

/-- The variable is not the receiver. -/
def notReceiver : Mitos.GoldenFile where
  file := "package p\n\nfunc (x *T) serve() {\n\tRegisterAServer(s, h)\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc (x *T) serve() {\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc (x *T) serve() {\n\t", "RegisterAServer") ]

/-- The `x` in the literal is another variable. -/
def inOwnLiteral : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tx := &T{g: func() { RegisterAServer(s, x) }}\n\th()\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\tx := &T{g: func() { ", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f() {\n\tx := &T{g: func() { ", "RegisterAServer") ]

/-- A call before the dot, and a field. -/
def otherQualifiers : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tg().RegisterAServer(s, &T{})\n\tx.q.RegisterBServer(s, &U{})\n}\n"
  facts :=
    [ regMissed ("package p\n\nfunc f() {\n\tg().", "RegisterAServer"),
      gives ("package p\n\nfunc f() {\n\tg().", "RegisterAServer")
        ("package p\n\nfunc f() {\n\tg().RegisterAServer(s, &", "T"),
      regMissed ("package p\n\nfunc f() {\n\tg().RegisterAServer(s, &T{})\n\tx.q.", "RegisterBServer"),
      gives ("package p\n\nfunc f() {\n\tg().RegisterAServer(s, &T{})\n\tx.q.", "RegisterBServer")
        ("package p\n\nfunc f() {\n\tg().RegisterAServer(s, &T{})\n\tx.q.RegisterBServer(s, &", "U") ]

def genericFunction : Mitos.GoldenFile where
  file := "package p\n\nfunc RegisterAServer[T any](s S, h T) {}\n"
  facts := []

/-- A function literal in a method. -/
def inClosure : Mitos.GoldenFile where
  file := "package p\n\nfunc (x *T) serve() {\n\tgo func() {}()\n\tgo func() { RegisterAServer(s, x) }()\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc (x *T) serve() {\n\tgo func() {}()\n\tgo func() { ", "RegisterAServer"),
      gives ("package p\n\nfunc (x *T) serve() {\n\tgo func() {}()\n\tgo func() { ", "RegisterAServer")
        ("package p\n\nfunc (x *", "T") ]

/-- A method that Go does not write has no body. -/
def noBody : Mitos.GoldenFile where
  file := "package p\n\nfunc (x *T) serve()\n\nfunc f() {\n\tRegisterAServer(s, x)\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc (x *T) serve()\n\nfunc f() {\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc (x *T) serve()\n\nfunc f() {\n\t", "RegisterAServer") ]

/-- The brackets before the name are those of another call, after a method and an interface. -/
def afterCall : Mitos.GoldenFile where
  file := "package p\n\ntype A interface{ serve() }\n\nfunc (x *T) serve() {\n\tg()\n\tRegisterAServer(s, &U{})\n}\n"
  facts :=
    [ regsOwn ("package p\n\ntype A interface{ serve() }\n\nfunc (x *T) serve() {\n\tg()\n\t", "RegisterAServer"),
      gives ("package p\n\ntype A interface{ serve() }\n\nfunc (x *T) serve() {\n\tg()\n\t", "RegisterAServer")
        ("package p\n\ntype A interface{ serve() }\n\nfunc (x *T) serve() {\n\tg()\n\tRegisterAServer(s, &", "U") ]

/-- A field with the name of the function. -/
def sameField : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tt.RegisterAServer = nil\n\tRegisterAServer(s, &U{})\n}\n"
  facts :=
    [ regMissed ("package p\n\nfunc f() {\n\tt.", "RegisterAServer"),
      regsOwn ("package p\n\nfunc f() {\n\tt.RegisterAServer = nil\n\t", "RegisterAServer"),
      gives ("package p\n\nfunc f() {\n\tt.RegisterAServer = nil\n\t", "RegisterAServer")
        ("package p\n\nfunc f() {\n\tt.RegisterAServer = nil\n\tRegisterAServer(s, &", "U") ]

/-- It passes on a field of its parameter. -/
def fieldPassedOn : Mitos.GoldenFile where
  file := "package p\n\nfunc (g *G) RegisterService(d *D, x any) {\n\tg.s.RegisterService(d.d, x)\n}\n"
  facts :=
    [ regMissed ("package p\n\nfunc (g *G) RegisterService(d *D, x any) {\n\tg.s.", "RegisterService") ]

/-- A declaration can have its type in brackets. -/
def bracketedVariable : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tvar RegisterAServer(F) = g\n\tRegisterAServer(s, &T{})\n}\n"
  facts :=
    [ regMissed ("package p\n\nfunc f() {\n\tvar ", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f() {\n\tvar ", "RegisterAServer"),
      regMissed ("package p\n\nfunc f() {\n\tvar RegisterAServer(F) = g\n\t", "RegisterAServer"),
      gives ("package p\n\nfunc f() {\n\tvar RegisterAServer(F) = g\n\t", "RegisterAServer")
        ("package p\n\nfunc f() {\n\tvar RegisterAServer(F) = g\n\tRegisterAServer(s, &", "T") ]

def bracketedParameter : Mitos.GoldenFile where
  file := "package p\n\nfunc f(RegisterAServer(F), s S) {\n\tRegisterAServer(s, &T{})\n}\n"
  facts :=
    [ regMissed ("package p\n\nfunc f(", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f(", "RegisterAServer"),
      regMissed ("package p\n\nfunc f(RegisterAServer(F), s S) {\n\t", "RegisterAServer"),
      gives ("package p\n\nfunc f(RegisterAServer(F), s S) {\n\t", "RegisterAServer")
        ("package p\n\nfunc f(RegisterAServer(F), s S) {\n\tRegisterAServer(s, &", "T") ]

def bracketedLast : Mitos.GoldenFile where
  file := "package p\n\nfunc f(s S, RegisterAServer(F)) {\n\tRegisterAServer(s, &T{})\n}\n"
  facts :=
    [ regMissed ("package p\n\nfunc f(s S, ", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f(s S, ", "RegisterAServer"),
      regMissed ("package p\n\nfunc f(s S, RegisterAServer(F)) {\n\t", "RegisterAServer"),
      gives ("package p\n\nfunc f(s S, RegisterAServer(F)) {\n\t", "RegisterAServer")
        ("package p\n\nfunc f(s S, RegisterAServer(F)) {\n\tRegisterAServer(s, &", "T") ]

def bracketedGroup : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tvar (\n\t\tx = 1\n\t\tRegisterAServer(F)\n\t)\n\tRegisterAServer(s, &T{})\n}\n"
  facts :=
    [ regMissed ("package p\n\nfunc f() {\n\tvar (\n\t\tx = 1\n\t\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f() {\n\tvar (\n\t\tx = 1\n\t\t", "RegisterAServer"),
      regMissed ("package p\n\nfunc f() {\n\tvar (\n\t\tx = 1\n\t\tRegisterAServer(F)\n\t)\n\t", "RegisterAServer"),
      gives ("package p\n\nfunc f() {\n\tvar (\n\t\tx = 1\n\t\tRegisterAServer(F)\n\t)\n\t", "RegisterAServer")
        ("package p\n\nfunc f() {\n\tvar (\n\t\tx = 1\n\t\tRegisterAServer(F)\n\t)\n\tRegisterAServer(s, &", "T") ]

def bracketedType : Mitos.GoldenFile where
  file := "package p\n\ntype RegisterAServer(F)\n"
  facts :=
    [ regMissed ("package p\n\ntype ", "RegisterAServer"),
      handlerMissed ("package p\n\ntype ", "RegisterAServer") ]

def bracketedTypes : Mitos.GoldenFile where
  file := "package p\n\ntype (\n\tU int\n\tRegisterAServer(F)\n)\n"
  facts :=
    [ regMissed ("package p\n\ntype (\n\tU int\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\ntype (\n\tU int\n\t", "RegisterAServer") ]

def bracketedField : Mitos.GoldenFile where
  file := "package p\n\ntype T struct {\n\tx int\n\tRegisterAServer(F)\n}\n"
  facts :=
    [ regMissed ("package p\n\ntype T struct {\n\tx int\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\ntype T struct {\n\tx int\n\t", "RegisterAServer") ]

/-- A function literal in a group of variables. -/
def inGroup : Mitos.GoldenFile where
  file := "package p\n\nvar (\n\tx = 1\n\ty = func() { RegisterAServer(s, &T{}) }\n)\n"
  facts :=
    [ regsOwn ("package p\n\nvar (\n\tx = 1\n\ty = func() { ", "RegisterAServer"),
      gives ("package p\n\nvar (\n\tx = 1\n\ty = func() { ", "RegisterAServer")
        ("package p\n\nvar (\n\tx = 1\n\ty = func() { RegisterAServer(s, &", "T") ]

def bracketedConstant : Mitos.GoldenFile where
  file := "package p\n\nconst RegisterAServer(F) = 1\n"
  facts :=
    [ regMissed ("package p\n\nconst ", "RegisterAServer"),
      handlerMissed ("package p\n\nconst ", "RegisterAServer") ]

def bracketedConstants : Mitos.GoldenFile where
  file := "package p\n\nconst (\n\tx = 1\n\tRegisterAServer(F) = 1\n)\n"
  facts :=
    [ regMissed ("package p\n\nconst (\n\tx = 1\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nconst (\n\tx = 1\n\t", "RegisterAServer") ]

/-- The block gives the name of the function to a variable. -/
def setFunction : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tRegisterAServer := g\n\tRegisterAServer(s, &T{})\n}\n"
  facts :=
    [ regMissed ("package p\n\nfunc f() {\n\t", "RegisterAServer"),
      regMissed ("package p\n\nfunc f() {\n\tRegisterAServer := g\n\t", "RegisterAServer"),
      gives ("package p\n\nfunc f() {\n\tRegisterAServer := g\n\t", "RegisterAServer")
        ("package p\n\nfunc f() {\n\tRegisterAServer := g\n\tRegisterAServer(s, &", "T") ]

/-- The method also reads its parameter. -/
def forwardsAfterUse : Mitos.GoldenFile where
  file := "package p\n\nfunc (g *G) RegisterService(d *D, x any) {\n\trecord(d.name)\n\tg.s.RegisterService(d, x)\n}\n"
  facts := []

/-- The method gives its parameter to another function. -/
def givenAway : Mitos.GoldenFile where
  file := "package p\n\nfunc (g *G) RegisterService(d *D, x any) {\n\trecord(d, x)\n\tg.s.RegisterService(d, x)\n}\n"
  facts :=
    [ regMissed ("package p\n\nfunc (g *G) RegisterService(d *D, x any) {\n\trecord(d, x)\n\tg.s.", "RegisterService") ]

def otherLocalGroup : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ttype (\n\t\tU int\n\t)\n\tRegisterAServer(s, &T{})\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\ttype (\n\t\tU int\n\t)\n\t", "RegisterAServer"),
      gives ("package p\n\nfunc f() {\n\ttype (\n\t\tU int\n\t)\n\t", "RegisterAServer")
        ("package p\n\nfunc f() {\n\ttype (\n\t\tU int\n\t)\n\tRegisterAServer(s, &", "T") ]

/-- The type of the receiver, in many places. -/
def ownType : Mitos.GoldenFile where
  file := "package p\n\nfunc (x *T) serve() {\n\tvar m map[T]int\n\tg(func(m map[T]int) {})\n\tRegisterAServer(s, &T{})\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc (x *T) serve() {\n\tvar m map[T]int\n\tg(func(m map[T]int) {})\n\t", "RegisterAServer"),
      gives ("package p\n\nfunc (x *T) serve() {\n\tvar m map[T]int\n\tg(func(m map[T]int) {})\n\t", "RegisterAServer")
        ("package p\n\nfunc (x *T) serve() {\n\tvar m map[T]int\n\tg(func(m map[T]int) {})\n\tRegisterAServer(s, &", "T") ]

def typeInBrackets : Mitos.GoldenFile where
  file := "package p\n\nfunc (g G[K]) serve() {\n\tvar m map[T]int\n\tRegisterAServer(s, &T{})\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc (g G[K]) serve() {\n\tvar m map[T]int\n\t", "RegisterAServer"),
      gives ("package p\n\nfunc (g G[K]) serve() {\n\tvar m map[T]int\n\t", "RegisterAServer")
        ("package p\n\nfunc (g G[K]) serve() {\n\tvar m map[T]int\n\tRegisterAServer(s, &", "T") ]

def inLiteralType : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tg(func(m map[T]int) {})\n\tRegisterAServer(s, &T{})\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\tg(func(m map[T]int) {})\n\t", "RegisterAServer"),
      gives ("package p\n\nfunc f() {\n\tg(func(m map[T]int) {})\n\t", "RegisterAServer")
        ("package p\n\nfunc f() {\n\tg(func(m map[T]int) {})\n\tRegisterAServer(s, &", "T") ]

/-- A conversion, a slice and a name are no literals of a type. -/
def conversions : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tRegisterAServer(s, T(x))\n\tRegisterBServer(s, h.T(x))\n\tRegisterCServer(s, []T{})\n\tRegisterDServer(s, h.T)\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f() {\n\t", "RegisterAServer"),
      regsOwn ("package p\n\nfunc f() {\n\tRegisterAServer(s, T(x))\n\t", "RegisterBServer"),
      handlerMissed ("package p\n\nfunc f() {\n\tRegisterAServer(s, T(x))\n\t", "RegisterBServer"),
      regsOwn ("package p\n\nfunc f() {\n\tRegisterAServer(s, T(x))\n\tRegisterBServer(s, h.T(x))\n\t", "RegisterCServer"),
      handlerMissed ("package p\n\nfunc f() {\n\tRegisterAServer(s, T(x))\n\tRegisterBServer(s, h.T(x))\n\t", "RegisterCServer"),
      regsOwn ("package p\n\nfunc f() {\n\tRegisterAServer(s, T(x))\n\tRegisterBServer(s, h.T(x))\n\tRegisterCServer(s, []T{})\n\t", "RegisterDServer"),
      handlerMissed ("package p\n\nfunc f() {\n\tRegisterAServer(s, T(x))\n\tRegisterBServer(s, h.T(x))\n\tRegisterCServer(s, []T{})\n\t", "RegisterDServer") ]

/-- A comparison sets nothing. -/
def comparedVariable : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tok = x == T{}\n\tRegisterAServer(s, x)\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\tok = x == T{}\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f() {\n\tok = x == T{}\n\t", "RegisterAServer") ]

def secondOfTwo : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\ty, x := T{}\n\tRegisterAServer(s, x)\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\ty, x := T{}\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f() {\n\ty, x := T{}\n\t", "RegisterAServer") ]

/-- The line before ends in a name in brackets. -/
def receiverAfterCall : Mitos.GoldenFile where
  file := "package p\n\nfunc (x *T) serve() {\n\tg(y)\n\tRegisterAServer(s, x)\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc (x *T) serve() {\n\tg(y)\n\t", "RegisterAServer"),
      gives ("package p\n\nfunc (x *T) serve() {\n\tg(y)\n\t", "RegisterAServer")
        ("package p\n\nfunc (x *", "T") ]

/-- A function type with a line after it is no method. -/
def literalParameter : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\tvar g func(x *T) E\n\t(*p)()\n\tRegisterAServer(s, x)\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\tvar g func(x *T) E\n\t(*p)()\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f() {\n\tvar g func(x *T) E\n\t(*p)()\n\t", "RegisterAServer") ]

/-- The block of the variable ends before the call. -/
def usedInBlock : Mitos.GoldenFile where
  file := "package p\n\nfunc f() {\n\t{\n\t\tx := &T{}\n\t\tg(x)\n\t}\n\tRegisterAServer(s, x)\n}\n"
  facts :=
    [ regsOwn ("package p\n\nfunc f() {\n\t{\n\t\tx := &T{}\n\t\tg(x)\n\t}\n\t", "RegisterAServer"),
      handlerMissed ("package p\n\nfunc f() {\n\t{\n\t\tx := &T{}\n\t\tg(x)\n\t}\n\t", "RegisterAServer") ]

/-- A result with the name `error`, and a comma after another result. -/
def namedError : Mitos.GoldenFile where
  file := "package p\n\nfunc (x *A) Odd() (a int, error string) {}\nfunc (x *A) Comma() (\n\tQ,\n\tint,\n) {}\n"
  facts := []

def model.examples : Mitos.ModelExamples where
  golden := [
    twoServers,
    otherPackages,
    variables,
    receivers,
    onLines,
    handlerCalls,
    notWhole,
    threeArguments,
    structLiteral,
    localType,
    localGroup,
    typeParameter,
    typeParameterOf,
    variableSetAgain,
    variableOfHeader,
    variableOfBlock,
    otherFunction,
    receiverSetAgain,
    shadowedHandler,
    shadowedPackage,
    registerValue,
    byHand,
    passedOn,
    notPassedOn,
    otherParameter,
    declarations,
    methods,
    notMethods,
    noPackage,
    hidden,
    lineEnds,
    spaced,
    otherResults,
    errorResults,
    receiverParameters,
    lastParameter,
    secondParameter,
    bracketParameter,
    sharedConstraint,
    pointerConstraint,
    sliceConstraint,
    channelConstraint,
    threeParameters,
    typeUses,
    variadic,
    shadowedRegister,
    passedAndCalled,
    afterFuncType,
    interfaceMethod,
    afterMethod,
    setLater,
    parameterElsewhere,
    otherMethod,
    variableAssigned,
    notReceiver,
    inOwnLiteral,
    otherQualifiers,
    genericFunction,
    inClosure,
    noBody,
    afterCall,
    sameField,
    fieldPassedOn,
    bracketedVariable,
    bracketedParameter,
    bracketedLast,
    bracketedGroup,
    bracketedType,
    bracketedTypes,
    bracketedField,
    inGroup,
    bracketedConstant,
    bracketedConstants,
    setFunction,
    forwardsAfterUse,
    givenAway,
    otherLocalGroup,
    ownType,
    typeInBrackets,
    inLiteralType,
    conversions,
    comparedVariable,
    secondOfTwo,
    receiverAfterCall,
    literalParameter,
    usedInBlock,
    namedError ]

end Models.GoGrpcServer
