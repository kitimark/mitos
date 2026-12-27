module

public import CliTest.Kit
public import Cli.Config

public section

/-! `mitos.toml`, read without a project. A slip of the pen is an error with the name of what is wrong. -/

set_option autoImplicit false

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
    expectEq "gRPC brings its reader" g.readers ["go"]; expectEq "and its wires" (g.wires.map (·.rel)) ["uses", "can-be", "sends", "serves"]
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
    refused "an unknown wiring" "use = [\"soap\"]\n" "Mitos has grpc"
    refused "no TOML" "[[" "mitos.toml"

end CliTest.Suite
