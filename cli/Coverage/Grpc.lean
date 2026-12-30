module

public import Cli.Case.Text

public section

/-!
# What each case in `go-grpc/` gets

The cases use the health service that comes with gRPC, so there is no generated file here. The version is the one of the suite `Grpc`.
-/

namespace Coverage
open Cli.Case (File)

private def version := "v1.79.3"

/-- `open` gives a connection to this server, which listens on a free port of this machine. -/
def grpcFiles : List File := [
  ⟨"go.mod", ["module a", "", "go 1.24.0", "", "require (", s!"\tgoogle.golang.org/grpc {version}", "\tgolang.org/x/net v0.48.0 // indirect",
    "\tgolang.org/x/sys v0.39.0 // indirect", "\tgolang.org/x/text v0.32.0 // indirect",
    "\tgoogle.golang.org/genproto/googleapis/rpc v0.0.0-20251202230838-ff82c1b0f217 // indirect", "\tgoogle.golang.org/protobuf v1.36.10 // indirect", ")"]⟩,
  ⟨"go.sum", [
    "golang.org/x/net v0.48.0 h1:zyQRTTrjc33Lhh0fBgT/H3oZq9WuvRR5gPC70xpDiQU=",
    "golang.org/x/net v0.48.0/go.mod h1:+ndRgGjkh8FGtu1w1FGbEC31if4VrNVMuKTgcAAnQRY=",
    "golang.org/x/sys v0.39.0 h1:CvCKL8MeisomCi6qNZ+wbb0DN9E5AATixKsvNtMoMFk=",
    "golang.org/x/sys v0.39.0/go.mod h1:OgkHotnGiDImocRcuBABYBEXf8A9a87e/uXjp9XT3ks=",
    "golang.org/x/text v0.32.0 h1:ZD01bjUt1FQ9WJ0ClOL5vxgxOI/sVCNgX1YtKwcY0mU=",
    "golang.org/x/text v0.32.0/go.mod h1:o/rUWzghvpD5TXrTIBuJU77MTaN0ljMWE47kxGJQ7jY=",
    "google.golang.org/genproto/googleapis/rpc v0.0.0-20251202230838-ff82c1b0f217 h1:gRkg/vSppuSQoDjxyiGfN4Upv/h/DQmIR10ZU8dh4Ww=",
    "google.golang.org/genproto/googleapis/rpc v0.0.0-20251202230838-ff82c1b0f217/go.mod h1:7i2o+ce6H/6BluujYR+kqX3GKH+dChPTQU19wjRPiGk=",
    "google.golang.org/grpc v1.79.3 h1:sybAEdRIEtvcD68Gx7dmnwjZKlyfuc61Dyo9pGXXkKE=",
    "google.golang.org/grpc v1.79.3/go.mod h1:KmT0Kjez+0dde/v2j9vzwoAScgEPx/Bw1CYChhHLrHQ=",
    "google.golang.org/protobuf v1.36.10 h1:AYd7cD/uASjIL6Q9LiTjz8JLcrh/88q5UObnmY3aOOE=",
    "google.golang.org/protobuf v1.36.10/go.mod h1:HTf+CrKn2C3g5S8VImy6tdcUvCska2kB7j23XfzDpco="
    ]⟩,
  ⟨"open.go", ["package main", "", "import (", "\t\"net\"", "", "\t\"google.golang.org/grpc\"", "\t\"google.golang.org/grpc/credentials/insecure\"", ")", "",
    "func open(s *grpc.Server, options ...grpc.DialOption) *grpc.ClientConn {", "\tl, _ := net.Listen(\"tcp\", \"127.0.0.1:0\")", "\tgo s.Serve(l)",
    "\tc, _ := grpc.NewClient(l.Addr().String(), append(options, grpc.WithTransportCredentials(insecure.NewCredentials()))...)", "\treturn c", "}"]⟩]

end Coverage
