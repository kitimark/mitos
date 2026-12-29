module

public import CliTest.Suite.Grpc

public section

/-! The first commands in a Go project, on a computer without Lean. -/

namespace CliTest.Suite

/-- Run with only these programs on `PATH`. -/
private def Project.only (p : Project) (c : Context) (tools : List String) (args : List String) : IO Ran := do
  let bin := c.tmp / s!"bin-{"-".intercalate tools}"
  unless ← bin.pathExists do
    IO.FS.createDirAll bin
    for t in tools do
      let at_ := (← must c.tmp "sh" #["-c", s!"command -v {t}"]).trimAscii.copy
      discard <| must c.tmp "ln" #["-s", at_, (bin / t).toString]
  let r ← exec p.dir "env" (#[s!"PATH={bin}", p.mitos.toString] ++ args)
  return { r with command := s!"mitos {" ".intercalate args}, with only {tools}" }

private def doctor (c : Context) (p : Project) : CheckM Unit := do
  p.case "doctor in a Go project needs no Lean" do
    let r ← Project.only p c ["git", "go"] ["doctor"]
    r.says ["go version go", "3 Go modules", "gRPC operation", "All of the Go code could be read"]
    for part in ["`lean`", "Lake", "Lean file"] do r.silent part
  p.case "doctor names Go code that cannot be read" do
    p.append "status/internal/handler/status.go" "\nvar broken int = \"text\"\n"
    let r ← Project.only p c ["git", "go"] ["doctor"]
    r.says ["could not be read", "status/internal/handler does not compile"]; r.silent "All of the Go code"
  p.case "doctor names a tool that is missing, and what it stops" do
    let r ← Project.only p c ["git"] ["doctor"]; r.code? 1 "no Go"
    r.says ["`go` does not run here, so `mitos ask --use grpc` cannot answer", "https://go.dev/dl"]; r.silent "`lean`"
    p.write "lean-toolchain" "x\n"; p.write "lakefile.toml" "name = \"a\"\n"
    let r ← Project.only p c ["git"] ["doctor"]; r.code? 1 "no Lean in a project with both"
    r.says ["`lean` does not run here, so `mitos checks` and `mitos ask --use lean` cannot answer", "Install Lean"]
    -- Nothing says that somebody asks about the Go code.
    r.silent "`go`"
    p.write "mitos.toml" "use = [\"grpc\"]\n"
    let r ← Project.only p c ["git"] ["doctor"]; r.code? 1 "both are missing"; r.says ["`go` does not run", "`lean` does not run"]

def first : Suite where
  name := "First"
  run c := do
    let p ← c.shop
    doctor c p

end CliTest.Suite
