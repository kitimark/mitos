module

public import CliTest.Suite.Grpc

public section

/-! Links that a person writes, with no reader at all. -/

set_option autoImplicit false

namespace CliTest.Suite

private def toml := "[[wire]]\nfrom = \"job\"\nfollow = \"starts\"\nto = \"job\"\n\n[[link]]\nrel = \"starts\"\nfrom = \"nightly\"\nto = \"backup\"\nat = \"crontab\"\n"

def written : Suite where
  name := "Written"
  run c := do
    let p ← c.project "hand" [("mitos.toml", toml)]
    p.case "a link by hand" do
      let j ← p.answer 0 ["ask", "nightly"]
      expectEq "given" (← texts j "given") ["mitos.toml"]; expectEq "reached" (← reached j) ["job:backup"]; step j "backup" "crontab"
      (← p.run ["ask", "nightly"]).says ["COMPLETE, given mitos.toml", "job backup  crontab"]
    p.case "a wrong key" do
      p.edit "mitos.toml" "\nat = " "\natt = "
      let r ← p.run ["ask", "nightly"]; r.code? 1; r.says ["unknown key att in a link"]
    p.case "options" do
      let r ← p.run ["ask", "nightly", "--jsn"]; r.code? 1; r.says ["unknown option --jsn"]
      let r ← p.run ["ask"]; r.code? 1 "no name"; r.says ["ask takes one name"]

end CliTest.Suite
