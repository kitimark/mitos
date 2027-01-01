module

public import CliTest.Kit
public import Cli.Config

public section

/-! `mitos.toml`, read without a project. A slip of the pen is an error with the name of what is wrong. -/

namespace CliTest.Suite
open Cli

private def wire := "[[wire]]\nfrom = \"a\"\nfollow = \"r\"\nto = \"b\"\n"

private def load (text : String) : IO Config := Config.load "mitos.toml" text

private def refused (name text why : String) : CheckM Unit := do
  let got ← try discard <| load text; pure "it was accepted" catch e => pure (toString e)
  expect name (has got why) s!"no \"{why}\" in: {got}"

def config : Suite where
  name := "Config"
  run _ := do
    let c ← load (wire ++ "back = true\n[[point]]\nname = \"b\"\nshow = true\n[[link]]\nrel = \"r\"\nfrom = \"x\"\nto = \"y\"\n[[rule]]\nsays = \"s\"\nfrom = \"x\"\nnever = [\"y\"]\n")
    expectEq "a wire" (c.wires.map fun w => (w.source, w.rel, w.back, w.target)) [("a", "r", true, "b")]
    expectEq "a point" (c.points.map fun p => (p.name, p.main, p.mustLead)) [("b", true, false)]
    expectEq "a link knows its own line" (c.links.map fun l => (l.place, l.row)) [(none, ⟨"mitos.toml", 11⟩)]
    expectEq "a rule" (c.rules.map fun r => (r.says, r.never, r.must)) [("s", ["y"], [])]
    let g ← load "use = [\"grpc\"]\n"
    expectEq "gRPC brings its readers" g.readers ["go", "ts", "c"]; expectEq "and its wires" (g.wires.map (·.rel)) ["uses", "can-be", "takes", "sends", "serves", "forwards", "sends", "meets"]
    let both ← Config.load "mitos.toml" "use = [\"grpc\"]\n" ["grpc"]
    expectEq "asked for twice, it counts once" both.wires.length g.wires.length
    -- The keys of `mitos checks` live in the same file.
    expectEq "keys of the other command" (← load "skip = [\"docs/\"]\n[[check]]\nrun = \"x\"\n").wires.length 0
    refused "an unknown key" "wires = 1\n" "unknown key wires"
    refused "a reader is not for a project to name" "readers = [\"go\"]\n" "unknown key readers"
    refused "an unknown key in a wire" (wire ++ "too = \"c\"\n") "unknown key too in a wire"
    refused "a wire without an end" "[[wire]]\nfrom = \"a\"\nfollow = \"r\"\n" "a wire has no `to`"
    refused "an empty name" "[[wire]]\nfrom = \"\"\nfollow = \"r\"\nto = \"b\"\n" "a wire has no `from`"
    refused "a rule with neither" (wire ++ "[[rule]]\nsays = \"s\"\nfrom = \"x\"\n") "needs `never` or `must`"
    refused "a rule with both" (wire ++ "[[rule]]\nsays = \"s\"\nfrom = \"x\"\nnever = [\"y\"]\nmust = [\"z\"]\n") "needs `never` or `must`"
    refused "a link that no wire follows" (wire ++ "[[link]]\nrel = \"q\"\nfrom = \"x\"\nto = \"y\"\n") "a link says `q`, which no wire follows"
    refused "a complete relation that no wire follows" ("complete = [\"q\"]\n" ++ wire) "`complete` names `q`"
    refused "a point that no wire touches" (wire ++ "[[point]]\nname = \"z\"\n") "no wire touches the point `z`"
    refused "an unknown wiring" "use = [\"soap\"]\n" "Mitos has `grpc` for Go"
    -- A value of the wrong kind would be left out without a word, and a link that is lost makes an answer wrong.
    let link := "rel = \"r\"\nfrom = \"x\"\nto = \"y\"\n"
    refused "a link with one bracket" (wire ++ "[link]\n" ++ link) "each row starts with [[link]]"
    refused "a rule with one bracket" (wire ++ "[rule]\nsays = \"s\"\nfrom = \"x\"\nnever = [\"y\"]\n") "each row starts with [[rule]]"
    refused "a text among the links" ("link = [{rel = \"r\", from = \"x\", to = \"y\"}, \"x\"]\n" ++ wire) "`link` has a row that is no table"
    refused "a flag as a text" (wire ++ "back = \"true\"\n") "`back` has to be true or false"
    refused "a flag of a point as a number" (wire ++ "[[point]]\nname = \"b\"\nmust_lead = 1\n") "`must_lead` has to be true or false"
    refused "a number in a rule" (wire ++ "[[rule]]\nsays = \"s\"\nfrom = \"x\"\nnever = [\"a\", 5]\n") "`never` has something that is no text"
    refused "a number as a place" (wire ++ "[[link]]\n" ++ link ++ "at = 7\n") "`at` has to be a text"
    refused "a number as a name" (wire ++ "[[link]]\nrel = \"r\"\nfrom = 1\nto = \"y\"\n") "`from` has to be a text"
    refused "a number as a relation" ("complete = [3]\n" ++ wire) "`complete` has something that is no text"
    refused "a flag as a wiring" "use = true\n" "`use` has to be a list of texts"
    expectEq "one text is a list of one" (← load "use = \"grpc\"\n").uses ["grpc"]
    refused "no TOML" "[[" "mitos.toml"

end CliTest.Suite
