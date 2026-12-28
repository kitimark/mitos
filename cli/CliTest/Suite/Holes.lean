module

public import CliTest.Suite.Grpc

public section

/-! What the reader for Go cannot know opens the answer, and an operation that nobody serves is a dead end. -/

set_option autoImplicit false

namespace CliTest.Suite

private def north := "status/cmd/north/main.go"
private def register := "statusv1.RegisterStatusServer(server, &handler.Status{})"
private def client := ["ask", "checkout.main", "--use", "grpc"]
private def server := ["ask", "Status/Check", "--use", "grpc"]

/-- One server registers through a function of its own, and the other one goes. -/
private def wrapped (p : Project) (call : String) : IO Unit := do
  p.edit north register call
  p.edit north "func main() {" "func start(s grpc.ServiceRegistrar, h statusv1.StatusServer) { statusv1.RegisterStatusServer(s, h) }\nfunc main() {"
  p.remove "status/cmd/south"

def holes : Suite where
  name := "Holes"
  run c := do
    let p ← c.shop
    p.case "no server" do
      for f in (← p.git #["ls-files", "status/cmd/*/main.go"]).splitOn "\n" do
        if f != "" then
          p.edit f register "_ = handler.Status{}"
          p.write f ("\n".intercalate (((← p.read f).splitOn "\n").filter (!·.startsWith "\t\"example.test/contracts")))
      let j ← p.answer 0 client
      expectEq "the dead end" (← (← items j "dead_ends").mapM (text · "name")) ["mitos.status.v1.Status/Check"]
      noReach j "handler.Status.Check"
      let r ← p.run client; r.says ["DEAD END", "! operation mitos.status.v1.Status/Check"]; r.silent "=>"
    p.case "a wrapper" do
      wrapped p "start(server, &handler.Status{})"
      reaches (← p.answer 0 server) "code:status/internal/handler.Status.Check"
    p.case "a stored function" do
      wrapped p "f := start; f(server, &handler.Status{})"
      openFor (← p.answer 3 server) "passes start on"
    p.case "a computed name" do
      p.edit "contracts/gen/statusv1/status_grpc.pb.go" "Status_Check_FullMethodName, in" "Status_Check_FullMethodName+in.String(), in"
      openFor (← p.answer 3 client) "sends an operation whose name is computed"
    p.case "code that does not compile" do
      p.append "status/internal/handler/status.go" "func\n"
      openFor (← p.answer 3 client) "does not compile"

end CliTest.Suite
