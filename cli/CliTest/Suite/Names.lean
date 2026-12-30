module

public import CliTest.Suite.Acme

public section

/-! A link that names what is not there. The walk stops at it, so the answer has to be open, from both ends. -/

namespace CliTest.Suite

private def hand (to : String) := s!"\n[[link]]\nrel = \"uses\"\nfrom = \"web.Refund\"\nto = \"{to}\"\nat = \"a letter\"\n"

/-- A generic interface. The reader gives a call with a known argument a name of its own, `It.At(of int)`. -/
private def generic := "package v

type It[T any] interface{ At() T }

type X struct{}

func (X) At() int { return 1 }

type Y struct{}

func (Y) At() string { return \"\" }

func ints(i It[int]) int { return i.At() }

func words(i It[string]) string { return i.At() }

func idle() {}

func Start() { ints(X{}); idle() }
"

private def rule (says from_ row to : String) := s!"[[rule]]\nsays = \"{says}\"\nfrom = \"{from_}\"\n{row} = [\"{to}\"]\n"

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
    let g ← c.project "generic" [("go.mod", "module v\n\ngo 1.23\n"), ("v.go", generic), ("mitos.toml", "use = [\"grpc\"]\n")]
    let (at_, int) := ("v.It.At", "v.It.At(of int)")
    g.case "a question about a generic name is about each of its parts" do
      expectEq "who leads to it" (← reached (← g.answer 0 ["ask", at_, "--back"])) ["code:v.ints", "code:v.words", "code:v.Start"]
      expectEq "and to one part" ((← reached (← g.answer 0 ["ask", int, "--back"])).filter (· == "code:v.words")) []
      for (a, b, says) in [("v.Start", at_, "yes, in 2 steps"), ("v.Start", int, "yes, in 2 steps"), ("v.words", int, "no, unless"), ("v.idle", at_, "no, unless"),
          ("v.*", at_, "yes, in 1 step"), (at_, int, "yes, in 1 step"), (int, at_, "no, unless")] do
        let r ← g.run ["ask", a, "--to", b]; r.code? 0; r.says [says]
        let r ← g.run ["ask", b, "--back", "--to", a]; r.code? 0; r.says [says]
      let r ← g.run ["uses", at_]; r.code? 0; r.says ["who uses it: 2 users", "wrong: none"]
    g.case "a rule about a generic name is broken at each of its parts" do
      g.append "mitos.toml" (rule "one" "v.Start" "never" at_ ++ rule "two" "v.Start" "must" at_ ++ rule "three" "v.words" "never" int ++ rule "four" "v.idle" "never" at_ ++
        rule "five" "v.It.*" "never" at_ ++ rule "six" at_ "never" int)
      let r ← g.run ["rules"]; r.code? 1
      r.says ["[BROKEN] one\n    v.Start\n      -> v.ints  v.go:19\n      -> v.It.At(of int)  v.go:13", "[holds] two", "[holds] three", "[holds] four", "[holds] five", "[BROKEN] six"]

end CliTest.Suite
