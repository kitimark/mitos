module

public import Mitos.Core

@[expose] public section

namespace Models.GoGrpcStub

/-- A name and the text of the file before it. -/
abbrev Place : Type := String × String

def Place.field (name : String) (p : Place) : Mitos.Field := ⟨name, .after p.1 p.2, p.2⟩

/-- The golden fact of a method that passes its wire name as a literal. -/
def sends (package constructor client method operation : Place) : Mitos.GoldenFact where
  obs := ⟨"grpc.stub-method", [package.field "package", constructor.field "constructor",
    client.field "client", method.field "method", operation.field "operation"]⟩
  ident := some { kind := "grpc-method", key := operation.2 }
  scope := .runtime

/-- The golden fact of a method that passes its wire name through a constant. -/
def sendsBy (package constructor client method constant operation : Place) : Mitos.GoldenFact where
  obs := ⟨"grpc.stub-method", [package.field "package", constructor.field "constructor",
    client.field "client", method.field "method", constant.field "constant",
    operation.field "operation"]⟩
  ident := some { kind := "grpc-method", key := operation.2 }
  scope := .runtime

/-- The golden fact of a method with no wire name that the model reads. -/
def misses (package constructor client method : Place) : Mitos.GoldenFact where
  obs := ⟨"grpc.stub-gap", [package.field "package", constructor.field "constructor",
    client.field "client", method.field "method"]⟩
  ident := none
  scope := .runtime
  gap := true

/-- The golden fact of a `Register` function. -/
def serves (package register descriptor service : Place) : Mitos.GoldenFact where
  obs := ⟨"grpc.stub-service", [package.field "package", register.field "register",
    descriptor.field "descriptor", service.field "service"]⟩
  ident := none
  scope := .runtime

/-! The golden files share the pieces below. Each file is the pieces that `file` joins. -/

def clause : String := "package p\n\n"

def newA : String := "func NewAClient(cc grpc.ClientConnInterface) AClient {\n\treturn &aClient{cc}\n}\n"

def newB : String := "func NewBClient(cc grpc.ClientConnInterface) BClient {\n\treturn &bClient{cc}\n}\n"

/-- The end of a method, after its call. -/
def tail : String := " in, out)\n}\n"

/-- What `protoc-gen-go-grpc` writes: a constant for each name, one unary and one stream method, each
in its own client. -/
def constants : String :=
  "const (\n\tA_Get_FullMethodName = \"/a.v1.A/Get\"\n\tB_Watch_FullMethodName = \"/a.v1.B/Watch\"\n)\n"

def getA : String := "func (c *aClient) Get(ctx context.Context, in *R) error {\n\treturn c.cc.Invoke(ctx, "

def watchB : String :=
  "func (c *bClient) Watch(ctx context.Context) error {\n\ts, err := c.cc.NewStream(ctx, &B_ServiceDesc.Streams[0], "

def constantNames : Mitos.GoldenFile where
  file := clause ++ constants ++ newA ++ getA ++ "A_Get_FullMethodName," ++ tail ++ newB ++ watchB ++
    "B_Watch_FullMethodName," ++ tail
  facts :=
    [ sendsBy ("package ", "p") (clause ++ constants ++ "func ", "NewAClient")
        (clause ++ constants ++ newA ++ "func (c *", "aClient")
        (clause ++ constants ++ newA ++ "func (c *aClient) ", "Get")
        (clause ++ constants ++ newA ++ getA, "A_Get_FullMethodName")
        (clause ++ "const (\n\tA_Get_FullMethodName = \"", "/a.v1.A/Get"),
      sendsBy ("package ", "p")
        (clause ++ constants ++ newA ++ getA ++ "A_Get_FullMethodName," ++ tail ++ "func ", "NewBClient")
        (clause ++ constants ++ newA ++ getA ++ "A_Get_FullMethodName," ++ tail ++ newB ++ "func (c *",
          "bClient")
        (clause ++ constants ++ newA ++ getA ++ "A_Get_FullMethodName," ++ tail ++ newB ++
          "func (c *bClient) ", "Watch")
        (clause ++ constants ++ newA ++ getA ++ "A_Get_FullMethodName," ++ tail ++ newB ++ watchB,
          "B_Watch_FullMethodName")
        (clause ++ "const (\n\tA_Get_FullMethodName = \"/a.v1.A/Get\"\n\tB_Watch_FullMethodName = \"",
          "/a.v1.B/Watch") ]

/-- What `protoc-gen-go` wrote before that: the name is in the call. -/
def literalNames : Mitos.GoldenFile where
  file := clause ++ newA ++ getA ++ "\"/a.v1.A/Get\"," ++ tail ++ newB ++ watchB ++
    "\"/a.v1.B/Watch\"," ++ tail
  facts :=
    [ sends ("package ", "p") (clause ++ "func ", "NewAClient")
        (clause ++ newA ++ "func (c *", "aClient") (clause ++ newA ++ "func (c *aClient) ", "Get")
        (clause ++ newA ++ getA ++ "\"", "/a.v1.A/Get"),
      sends ("package ", "p") (clause ++ newA ++ getA ++ "\"/a.v1.A/Get\"," ++ tail ++ "func ", "NewBClient")
        (clause ++ newA ++ getA ++ "\"/a.v1.A/Get\"," ++ tail ++ newB ++ "func (c *", "bClient")
        (clause ++ newA ++ getA ++ "\"/a.v1.A/Get\"," ++ tail ++ newB ++ "func (c *bClient) ", "Watch")
        (clause ++ newA ++ getA ++ "\"/a.v1.A/Get\"," ++ tail ++ newB ++ watchB ++ "\"", "/a.v1.B/Watch") ]

/-- The stubs of 2017 call `grpc.Invoke`, which the model does not read. -/
def oldInvoke : String :=
  "func (c *aClient) Get(ctx context.Context, in *R) error {\n\treturn grpc.Invoke(ctx, \"/a.v1.A/Get\", in, out, c.cc)\n}\n"

def oldStream : String :=
  "func (c *bClient) Watch(ctx context.Context) error {\n\ts, err := grpc.NewClientStream(ctx, &d.Streams[0], c.cc, \"/a.v1.B/Watch\")\n}\n"

def oldCalls : Mitos.GoldenFile where
  file := clause ++ newA ++ oldInvoke ++ newB ++ oldStream
  facts :=
    [ misses ("package ", "p") (clause ++ "func ", "NewAClient")
        (clause ++ newA ++ "func (c *", "aClient") (clause ++ newA ++ "func (c *aClient) ", "Get"),
      misses ("package ", "p") (clause ++ newA ++ oldInvoke ++ "func ", "NewBClient")
        (clause ++ newA ++ oldInvoke ++ newB ++ "func (c *", "bClient")
        (clause ++ newA ++ oldInvoke ++ newB ++ "func (c *bClient) ", "Watch") ]

/-- A file with the client `aClient` and its method `Get`, which has no wire name that can be read. -/
def gapOf (before call : String) : Mitos.GoldenFile where
  file := clause ++ before ++ newA ++ getA ++ call
  facts :=
    [ misses ("package ", "p") (clause ++ before ++ "func ", "NewAClient")
        (clause ++ before ++ newA ++ "func (c *", "aClient")
        (clause ++ before ++ newA ++ "func (c *aClient) ", "Get") ]

/-- A name that is only the start of the argument is not the wire name. -/
def joinedLiteral : Mitos.GoldenFile := gapOf "" "\"/a.v1.\" + x, in, out)\n}\n"

/-- Nor is a literal that is only the start of a constant's value. -/
def joinedConstant : Mitos.GoldenFile :=
  gapOf "const n = \"/a.v1.\" + \"A/Get\"\n" "n, in, out)\n}\n"

/-- The value of a literal with an escape is not its text. -/
def escapedName : Mitos.GoldenFile := gapOf "" "\"/a.v1.\\x41/Get\", in, out)\n}\n"

/-- The file does not say what the constant is, or says it twice. -/
def constantOfAnotherFile : Mitos.GoldenFile := gapOf "" "n, in, out)\n}\n"

def constantSetTwice : Mitos.GoldenFile :=
  gapOf "const n = \"/a.v1.A/Get\"\nfunc f() {\n\tconst n = \"/a.v1.A/Put\"\n}\n" "n, in, out)\n}\n"

/-- Another file can set a variable again. -/
def variableName : Mitos.GoldenFile :=
  gapOf "const m = 1\nvar n = \"/a.v1.A/Get\"\n" "n, in, out)\n}\n"

def setInFunction : Mitos.GoldenFile :=
  gapOf "const m = 1\nfunc f() {\n\tn = \"/a.v1.A/Get\"\n\tf()\n}\n" "n, in, out)\n}\n"

def setAfterType : Mitos.GoldenFile :=
  gapOf "func f() {\n\tconst m = 1\n\ttype T int\n\tn = \"/a.v1.A/Get\"\n\tf()\n}\n" "n, in, out)\n}\n"

/-- The value of a constant may end at a `;` or a `)`. -/
def constantsOnOneLine : Mitos.GoldenFile where
  file := clause ++ "const (n = \"/a.v1.A/Get\"; m = \"/a.v1.A/Put\")\n" ++ newA ++ getA ++ "n," ++ tail ++
    "func (c *aClient) Put(ctx C) error {\n\treturn c.cc.Invoke(ctx, m," ++ tail
  facts :=
    [ sendsBy ("package ", "p")
        (clause ++ "const (n = \"/a.v1.A/Get\"; m = \"/a.v1.A/Put\")\nfunc ", "NewAClient")
        (clause ++ "const (n = \"/a.v1.A/Get\"; m = \"/a.v1.A/Put\")\n" ++ newA ++ "func (c *", "aClient")
        (clause ++ "const (n = \"/a.v1.A/Get\"; m = \"/a.v1.A/Put\")\n" ++ newA ++ "func (c *aClient) ",
          "Get")
        (clause ++ "const (n = \"/a.v1.A/Get\"; m = \"/a.v1.A/Put\")\n" ++ newA ++ getA, "n")
        (clause ++ "const (n = \"", "/a.v1.A/Get"),
      sendsBy ("package ", "p")
        (clause ++ "const (n = \"/a.v1.A/Get\"; m = \"/a.v1.A/Put\")\nfunc ", "NewAClient")
        (clause ++ "const (n = \"/a.v1.A/Get\"; m = \"/a.v1.A/Put\")\n" ++ newA ++ getA ++ "n," ++ tail ++
          "func (c *", "aClient")
        (clause ++ "const (n = \"/a.v1.A/Get\"; m = \"/a.v1.A/Put\")\n" ++ newA ++ getA ++ "n," ++ tail ++
          "func (c *aClient) ", "Put")
        (clause ++ "const (n = \"/a.v1.A/Get\"; m = \"/a.v1.A/Put\")\n" ++ newA ++ getA ++ "n," ++ tail ++
          "func (c *aClient) Put(ctx C) error {\n\treturn c.cc.Invoke(ctx, ", "m")
        (clause ++ "const (n = \"/a.v1.A/Get\"; m = \"", "/a.v1.A/Put") ]

def emptyName : Mitos.GoldenFile := gapOf "" "\"\", in, out)\n}\n"

/-- Two calls in one method: no single name. -/
def twoCalls : Mitos.GoldenFile :=
  gapOf "" "\"/a.v1.A/Get\", in, out)\n\treturn c.cc.Invoke(ctx, \"/a.v1.A/Put\", in, out)\n}\n"

/-- A call of another client's connection, and one inside a function literal. -/
def callOfAnother : Mitos.GoldenFile where
  file := clause ++ newA ++
    "func (c *aClient) Get(d *aClient) error {\n\treturn d.cc.Invoke(ctx, \"/a.v1.A/Get\", in, out)\n}\n"
  facts :=
    [ misses ("package ", "p") (clause ++ "func ", "NewAClient")
        (clause ++ newA ++ "func (c *", "aClient") (clause ++ newA ++ "func (c *aClient) ", "Get") ]

def callInFunctionLiteral : Mitos.GoldenFile where
  file := clause ++ newA ++
    "func (c *aClient) Get() {\n\tgo func() { c.cc.Invoke(ctx, \"/a.v1.A/Get\", in, out) }()\n}\n"
  facts :=
    [ misses ("package ", "p") (clause ++ "func ", "NewAClient")
        (clause ++ newA ++ "func (c *", "aClient") (clause ++ newA ++ "func (c *aClient) ", "Get") ]

/-- Calls that only look like the two that a stub makes. -/
def otherField : Mitos.GoldenFile where
  file := clause ++ newA ++
    "func (c *aClient) Get() error {\n\treturn c.conn.Invoke(ctx, \"/a.v1.A/Get\", in, out)\n}\n"
  facts :=
    [ misses ("package ", "p") (clause ++ "func ", "NewAClient")
        (clause ++ newA ++ "func (c *", "aClient") (clause ++ newA ++ "func (c *aClient) ", "Get") ]

def otherCall : Mitos.GoldenFile where
  file := clause ++ newA ++
    "func (c *aClient) Get() error {\n\treturn c.cc.Call(ctx, \"/a.v1.A/Get\", in, out)\n}\n"
  facts :=
    [ misses ("package ", "p") (clause ++ "func ", "NewAClient")
        (clause ++ newA ++ "func (c *", "aClient") (clause ++ newA ++ "func (c *aClient) ", "Get") ]

def otherStream : Mitos.GoldenFile where
  file := clause ++ newA ++
    "func (c *aClient) Get() error {\n\treturn c.cc.Open(ctx, &d.Streams[0], \"/a.v1.A/Get\", out)\n}\n"
  facts :=
    [ misses ("package ", "p") (clause ++ "func ", "NewAClient")
        (clause ++ newA ++ "func (c *", "aClient") (clause ++ newA ++ "func (c *aClient) ", "Get") ]

/-- A constructor is `New…Client`, and it returns the address of a new value. -/
def otherConstructors : Mitos.GoldenFile where
  file := clause ++ "func MakeAClient(cc C) A {\n\treturn &aClient{cc}\n}\nfunc NewAConnection(cc C) A {\n\
      \treturn &aClient{cc}\n}\nfunc NewBClient(cc C) A {\n\tx := &aClient{cc}\n}\n" ++ getA ++
    "\"/a.v1.A/Get\", in, out)\n}\n"
  facts := []

/-- A method of the value, not of the pointer. -/
def valueReceiver : Mitos.GoldenFile where
  file := clause ++ newA ++ "func (c aClient) Get() error {\n\treturn c.cc.Invoke(ctx, \"/a.v1.A/Get\", in, out)\n}\n"
  facts := []

/-- No `New…Client` returns the type, or two do: which constructor leads here is not known. -/
def noConstructor : Mitos.GoldenFile where
  file := clause ++ "func newA(cc C) A {\n\treturn &aClient{cc}\n}\n" ++ getA ++ "\"/a.v1.A/Get\", in, out)\n}\n"
  facts := []

def twoConstructors : Mitos.GoldenFile where
  file := clause ++ newA ++ "func NewClient(cc C) A {\n\treturn &aClient{cc}\n}\nfunc NewOldClient(cc C) A {\n\
      \treturn &aClient{cc}\n}\n" ++ getA ++ "\"/a.v1.A/Get\", in, out)\n}\n"
  facts := []

/-- `NewClient` names no service, so it does not count as a second constructor. -/
def unnamedConstructor : Mitos.GoldenFile where
  file := clause ++ newA ++ "func NewClient(cc C) A {\n\treturn &aClient{cc}\n}\n" ++ getA ++
    "\"/a.v1.A/Get\", in, out)\n}\n"
  facts :=
    [ sends ("package ", "p") (clause ++ "func ", "NewAClient")
        (clause ++ newA ++ "func NewClient(cc C) A {\n\treturn &aClient{cc}\n}\nfunc (c *", "aClient")
        (clause ++ newA ++ "func NewClient(cc C) A {\n\treturn &aClient{cc}\n}\nfunc (c *aClient) ", "Get")
        (clause ++ newA ++ "func NewClient(cc C) A {\n\treturn &aClient{cc}\n}\n" ++ getA ++ "\"",
          "/a.v1.A/Get") ]

/-- A comment and a string hide what they hold, and offsets are bytes. -/
def hidden : Mitos.GoldenFile where
  file := clause ++ "// café func NewAClient(cc C) A { return &aClient{cc} }\n" ++ newA ++
    "var s = `func (c *aClient) Put(`\n" ++ getA ++ "\"/a.v1.A/Get\" /* \"/x\" */, in, out)\n}\n"
  facts :=
    [ sends ("package ", "p")
        (clause ++ "// café func NewAClient(cc C) A { return &aClient{cc} }\nfunc ", "NewAClient")
        (clause ++ "// café func NewAClient(cc C) A { return &aClient{cc} }\n" ++ newA ++
          "var s = `func (c *aClient) Put(`\nfunc (c *", "aClient")
        (clause ++ "// café func NewAClient(cc C) A { return &aClient{cc} }\n" ++ newA ++
          "var s = `func (c *aClient) Put(`\nfunc (c *aClient) ", "Get")
        (clause ++ "// café func NewAClient(cc C) A { return &aClient{cc} }\n" ++ newA ++
          "var s = `func (c *aClient) Put(`\n" ++ getA ++ "\"", "/a.v1.A/Get") ]

def registerA : String :=
  "func RegisterAServer(s grpc.ServiceRegistrar, srv AServer) {\n\ts.RegisterService(&A_ServiceDesc, srv)\n}\n"

def registerB : String :=
  "func RegisterBServer(s *grpc.Server, srv BServer) {\n\ts.RegisterService(&_B_serviceDesc, srv)\n}\n"

def descriptorA : String := "var A_ServiceDesc = grpc.ServiceDesc{\n\tServiceName: \"a.v1.A\",\n}\n"

/-- Two services, with the descriptor names of both generators. -/
def services : Mitos.GoldenFile where
  file := clause ++ registerA ++ registerB ++ descriptorA ++
    "var _B_serviceDesc = grpc.ServiceDesc{\n\tServiceName: \"a.v1.B\",\n}\n"
  facts :=
    [ serves ("package ", "p") (clause ++ "func ", "RegisterAServer")
        (clause ++ "func RegisterAServer(s grpc.ServiceRegistrar, srv AServer) {\n\ts.RegisterService(&",
          "A_ServiceDesc")
        (clause ++ registerA ++ registerB ++ "var A_ServiceDesc = grpc.ServiceDesc{\n\tServiceName: \"",
          "a.v1.A"),
      serves ("package ", "p") (clause ++ registerA ++ "func ", "RegisterBServer")
        (clause ++ registerA ++ "func RegisterBServer(s *grpc.Server, srv BServer) {\n\ts.RegisterService(&",
          "_B_serviceDesc")
        (clause ++ registerA ++ registerB ++ descriptorA ++
          "var _B_serviceDesc = grpc.ServiceDesc{\n\tServiceName: \"", "a.v1.B") ]

/-- The descriptor is set twice, so its service is not known. -/
def descriptorSetTwice : Mitos.GoldenFile where
  file := clause ++ registerA ++ descriptorA ++ "func init() { A_ServiceDesc = other }\n"
  facts := []

/-- The descriptor is not in the file. -/
def descriptorOfAnotherFile : Mitos.GoldenFile where
  file := clause ++ registerA
  facts := []

/-- A descriptor with no service name first, and a function that registers with a name of its own. -/
def otherDescriptor : Mitos.GoldenFile where
  file := clause ++ registerA ++ "var A_ServiceDesc = grpc.ServiceDesc{HandlerType: nil, ServiceName: \"a.v1.A\"}\n"
  facts := []

def renamedDescriptor : Mitos.GoldenFile where
  file := clause ++ registerA ++ registerB ++ "var A_ServiceDesc = grpc.Desc{ServiceName: \"a.v1.A\",}\n\
      var _B_serviceDesc = grpc.ServiceDesc{Metadata: \"b.proto\",}\n"
  facts := []

/-- Two services in one function, or the descriptor by value. -/
def twoRegistrations : Mitos.GoldenFile where
  file := clause ++ "func RegisterAServer(s S) {\n\ts.RegisterService(&A_ServiceDesc, srv)\n\
      \ts.RegisterService(&A_ServiceDesc, srv)\n}\n" ++ descriptorA
  facts := []

def descriptorByValue : Mitos.GoldenFile where
  file := clause ++ "func RegisterAServer(s S) {\n\ts.RegisterService(A_ServiceDesc, srv)\n}\n" ++ descriptorA
  facts := []

def otherRegister : Mitos.GoldenFile where
  file := clause ++ "func RegisterGreeter(s S) {\n\ts.RegisterService(&A_ServiceDesc, srv)\n}\n\
      func InstallGreeterServer(s S) {\n\ts.RegisterService(&A_ServiceDesc, srv)\n}\n\
      func RegisterServer(s S) {\n\ts.RegisterService(&A_ServiceDesc, srv)\n}\n" ++ descriptorA
  facts := []

/-- Without a package clause at the start, the file is not Go. -/
def noPackage : Mitos.GoldenFile where
  file := registerA ++ descriptorA
  facts := []

def model.examples : Mitos.ModelExamples where
  golden :=
    [ constantNames,
      literalNames,
      oldCalls,
      services,
      joinedLiteral,
      joinedConstant,
      escapedName,
      constantOfAnotherFile,
      constantSetTwice,
      variableName,
      setInFunction,
      setAfterType,
      constantsOnOneLine,
      emptyName,
      twoCalls,
      callOfAnother,
      callInFunctionLiteral,
      otherField,
      otherCall,
      otherStream,
      otherConstructors,
      valueReceiver,
      noConstructor,
      twoConstructors,
      unnamedConstructor,
      hidden,
      descriptorSetTwice,
      descriptorOfAnotherFile,
      otherDescriptor,
      renamedDescriptor,
      twoRegistrations,
      descriptorByValue,
      otherRegister,
      noPackage ]

end Models.GoGrpcStub
