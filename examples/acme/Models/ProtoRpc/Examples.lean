module

public import Mitos.Core

@[expose] public section

namespace Models.ProtoRpc

/-- A name and the text of the file before it. -/
abbrev Place : Type := String × String

def Place.field (name : String) (p : Place) : Mitos.Field := ⟨name, .after p.1 p.2, p.2⟩

/-- The golden fact of a method in a file with a package. Its key is written out by hand. -/
def declares (package service method : Place) (key : String) : Mitos.GoldenFact where
  obs := ⟨"proto.rpc", [package.field "package", service.field "service", method.field "method"]⟩
  ident := some { kind := "grpc-method", key := key }
  scope := .runtime

/-- The golden fact of a method in a file with no package. -/
def declaresBare (service method : Place) (key : String) : Mitos.GoldenFact where
  obs := ⟨"proto.rpc", [service.field "service", method.field "method"]⟩
  ident := some { kind := "grpc-method", key := key }
  scope := .runtime

/-- The golden fact of a method whose package cannot be given. -/
def misses (method : Place) : Mitos.GoldenFact where
  obs := ⟨"proto.rpc-gap", [method.field "method"]⟩
  ident := none
  scope := .runtime
  gap := true

/-- Two services, with a stream, a body with options, and a message between them. -/
def twoServices : Mitos.GoldenFile where
  file := "syntax = \"proto3\";\npackage a.b.v1;\nservice S {\n  rpc Get(R) returns (R) {\n    option deprecated = true;\n  }\n  rpc Watch(stream R) returns (stream R);\n}\nmessage R { string rpc = 1; }\nservice T { rpc Get (R) returns (R) {} }\n"
  facts :=
    [ declares ("syntax = \"proto3\";\npackage ", "a.b.v1")
        ("syntax = \"proto3\";\npackage a.b.v1;\nservice ", "S")
        ("syntax = \"proto3\";\npackage a.b.v1;\nservice S {\n  rpc ", "Get") "/a.b.v1.S/Get",
      declares ("syntax = \"proto3\";\npackage ", "a.b.v1")
        ("syntax = \"proto3\";\npackage a.b.v1;\nservice ", "S")
        ("syntax = \"proto3\";\npackage a.b.v1;\nservice S {\n  rpc Get(R) returns (R) {\n    option deprecated = true;\n  }\n  rpc ",
          "Watch") "/a.b.v1.S/Watch",
      declares ("syntax = \"proto3\";\npackage ", "a.b.v1")
        ("syntax = \"proto3\";\npackage a.b.v1;\nservice S {\n  rpc Get(R) returns (R) {\n    option deprecated = true;\n  }\n  rpc Watch(stream R) returns (stream R);\n}\nmessage R { string rpc = 1; }\nservice ",
          "T")
        ("syntax = \"proto3\";\npackage a.b.v1;\nservice S {\n  rpc Get(R) returns (R) {\n    option deprecated = true;\n  }\n  rpc Watch(stream R) returns (stream R);\n}\nmessage R { string rpc = 1; }\nservice T { rpc ",
          "Get") "/a.b.v1.T/Get" ]

/-- With no package, the key is the service and the method. -/
def noPackage : Mitos.GoldenFile where
  file := "service S { rpc Get(R) returns (R); }\nservice T { rpc Put(R) returns (R); }\n"
  facts :=
    [ declaresBare ("service ", "S") ("service S { rpc ", "Get") "/S/Get",
      declaresBare ("service S { rpc Get(R) returns (R); }\nservice ", "T")
        ("service S { rpc Get(R) returns (R); }\nservice T { rpc ", "Put") "/T/Put" ]

/-- The clause may stand after the service. -/
def packageAtTheEnd : Mitos.GoldenFile where
  file := "service S { rpc Get(R) returns (R); }\npackage a;\n"
  facts :=
    [declares ("service S { rpc Get(R) returns (R); }\npackage ", "a") ("service ", "S")
      ("service S { rpc ", "Get") "/a.S/Get"]

/-- `protoc` takes a space or a comment inside the name, and the name then has no text of its own. -/
def spacedPackage : Mitos.GoldenFile where
  file := "package a . b;\nservice S { rpc Get(R) returns (R); rpc Put(R) returns (R); }\n"
  facts :=
    [ misses ("package a . b;\nservice S { rpc ", "Get"),
      misses ("package a . b;\nservice S { rpc Get(R) returns (R); rpc ", "Put") ]

def commentInPackage : Mitos.GoldenFile where
  file := "package a./* c */b;\nservice S { rpc Get(R) returns (R); }\n"
  facts := [misses ("package a./* c */b;\nservice S { rpc ", "Get")]

/-- `protoc` rejects a second clause. -/
def twoPackages : Mitos.GoldenFile where
  file := "package a;\npackage b;\nservice S { rpc Get(R) returns (R); }\n"
  facts := [misses ("package a;\npackage b;\nservice S { rpc ", "Get")]

/-- The words are no keywords here: they name messages, fields and even a service and its method. -/
def keywordsAsNames : Mitos.GoldenFile where
  file := "package rpc.package;\nmessage service { string rpc = 1; }\nmessage package { service service = 1; }\nservice service { rpc rpc(rpc) returns (rpc); }\n"
  facts :=
    [declares ("package ", "rpc.package")
      ("package rpc.package;\nmessage service { string rpc = 1; }\nmessage package { service service = 1; }\nservice ",
        "service")
      ("package rpc.package;\nmessage service { string rpc = 1; }\nmessage package { service service = 1; }\nservice service { rpc ",
        "rpc") "/rpc.package.service/rpc"]

/-- Comments and strings of both quotes hide what they hold, and offsets are bytes. -/
def hidden : Mitos.GoldenFile where
  file := "// café service X { rpc No(R) }\npackage a;\noption x = 'service Y { rpc No(R)';\noption y = \"rpc No(\";\nservice S { /* rpc No(R) */ rpc /* é */ Get(R) returns (R); }\n"
  facts :=
    [declares ("// café service X { rpc No(R) }\npackage ", "a")
      ("// café service X { rpc No(R) }\npackage a;\noption x = 'service Y { rpc No(R)';\noption y = \"rpc No(\";\nservice ",
        "S")
      ("// café service X { rpc No(R) }\npackage a;\noption x = 'service Y { rpc No(R)';\noption y = \"rpc No(\";\nservice S { /* rpc No(R) */ rpc /* é */ ",
        "Get") "/a.S/Get"]

/-- A field may be named `package`, and only the clause at the top level names the file's. -/
def packageField : Mitos.GoldenFile where
  file := "message M { package package = 2; }\npackage a;\nservice S { rpc Get(R) returns (R); }\n"
  facts :=
    [declares ("message M { package package = 2; }\npackage ", "a")
      ("message M { package package = 2; }\npackage a;\nservice ", "S")
      ("message M { package package = 2; }\npackage a;\nservice S { rpc ", "Get") "/a.S/Get"]

/-- A vertical tab and a form feed are whitespace. -/
def otherSpaces : Mitos.GoldenFile where
  file := "package\x0ca;\nservice\x0bS { rpc\x0cGet(R) returns (R); }\n"
  facts :=
    [declares ("package\x0c", "a") ("package\x0ca;\nservice\x0b", "S")
      ("package\x0ca;\nservice\x0bS { rpc\x0c", "Get") "/a.S/Get"]

/-- An `rpc` that is not directly in a service is none. The option's value is text format. -/
def notInAService : Mitos.GoldenFile where
  file := "message M { rpc Get(R) }\nservice S { option (o) = { rpc No(R) }; }\nrpc Put(R)\n"
  facts := []

/-- A file with no service has no method. -/
def noService : Mitos.GoldenFile where
  file := "package a;\nmessage R { string service = 1; }\n"
  facts := []

def model.examples : Mitos.ModelExamples where
  golden :=
    [ twoServices,
      noPackage,
      packageAtTheEnd,
      spacedPackage,
      commentInPackage,
      twoPackages,
      keywordsAsNames,
      hidden,
      packageField,
      otherSpaces,
      notInAService,
      noService ]

end Models.ProtoRpc
