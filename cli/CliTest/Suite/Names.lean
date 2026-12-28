module

public import CliTest.Suite.Acme

public section

/-! A link that names what is not there. The walk stops at it, so the answer has to be open, from both ends. -/

set_option autoImplicit false

namespace CliTest.Suite

private def hand (to : String) := s!"\n[[link]]\nrel = \"uses\"\nfrom = \"web.Refund\"\nto = \"{to}\"\nat = \"a letter\"\n"

def names : Suite where
  name := "Names"
  run c := do
    let p ← c.acme
    p.case "a wrong name in a file of an extension" do
      p.edit "edge/shop.routes" "web.Checkout" "web.Chekout"
      let why := "edge/shop.routes:2 names code web.Chekout, which is not there"
      openFor (← p.answer 3 ["ask", "POST /checkout"]) why
      openFor (← p.answer 3 ["ask", "web.Chekout"]) "no code is named web.Chekout"
      -- What was meant can be any function, so nobody can say what runs this one.
      openFor (← p.answer 3 ["ask", "Service.Charge", "--back"]) why
      let r ← p.run ["rules"]; r.code? 3; r.silent "[BROKEN]"
    p.case "a wrong name in a link by hand" do
      p.edit "web/web.go" "\"refund.\"+name" "\"refund.asked\""
      let row := ((← p.read "mitos.toml").splitOn "\n").length + 3
      p.append "mitos.toml" (hand "orders.Creatd")
      openFor (← p.answer 3 ["ask", "web.Refund"]) s!"mitos.toml:{row} names code orders.Creatd, which is not there"
    p.case "a link by hand to a function that uses nothing" do
      p.edit "web/web.go" "\"refund.\"+name" "\"refund.asked\""
      p.append "web/web.go" "\nfunc Idle() {}\n"
      p.append "mitos.toml" (hand "web.Idle")
      let j ← p.answer 0 ["ask", "web.Refund"]
      reaches j "code:web.Idle"; step j "web.Idle" "a letter"
    p.case "a link by hand to code outside of the repository that this one uses" do
      p.edit "web/web.go" "\"refund.\"+name" "\"refund.asked\""
      p.append "web/web.go" "\nfunc idle() string { return strings.ToUpper(\"\") }\n"
      p.edit "web/web.go" "import " "import \"strings\"\nimport "
      p.append "mitos.toml" (hand "strings.ToUpper")
      reaches (← p.answer 0 ["ask", "web.Refund"]) "code:strings.ToUpper"

end CliTest.Suite
