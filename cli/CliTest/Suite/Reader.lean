module

public import CliTest.Kit
public import Cli.Reader

public section

/-! The lines that a reader prints. One that is not understood is an error, since a lost line would be a lost link. -/

set_option autoImplicit false

namespace CliTest.Suite
open Cli Mitos

private def link := "{\"unit\":\"u\",\"rel\":\"r\",\"from\":\"a\",\"to\":\"b\",\"at\":\"f.go:7\"}\n"
private def hole := "{\"unit\":\"u\",\"rel\":\"r\",\"hole\":\"why\",\"from\":\"a\"}\n"
private def done := "{\"unit\":\"u\",\"rel\":\"r\",\"reader\":\"tool 1\",\"read\":true}\n"

private def parse := Found.parse "go" ["r"]

private def refused (name text why : String) : CheckM Unit :=
  match parse text with
  | .ok _ => expect name false "it was accepted"
  | .error e => expect name (has e why) s!"no \"{why}\" in: {e}"

def reader : Suite where
  name := "Reader"
  run _ := do
    match parse (link ++ hole ++ done) with
    | .error e => expect "a good output" false e
    | .ok f =>
      expectEq "the link" f.links [⟨"u", "r", ["a"], ["b"], ⟨"f.go", 7⟩, "go"⟩]
      expectEq "the report, with its hole and the name of the tool" f.reports [⟨"u", "r", ["tool 1"], .tool, [⟨some ["a"], none, "why", none⟩]⟩]
    match parse ("{\"call\":true,\"from\":\"a\"}\n" ++ done) with
    | .error e => expect "a call" false e
    | .ok f => expectEq "a call is kept for the extensions and is no link" (f.calls.length, f.links.length) (1, 0)
    refused "a link in a relation that was not read" link "no line says that r was read in u"
    refused "an unknown relation" "{\"unit\":\"u\",\"rel\":\"q\",\"read\":true}\n" "unknown relation"
    refused "no unit" "{\"rel\":\"r\",\"read\":true}\n" "no unit"
    refused "a link without an end" ("{\"unit\":\"u\",\"rel\":\"r\",\"from\":\"a\"}\n" ++ done) "no end"
    refused "no JSON" "panic: out of memory\n" "unexpected input"
    let f := Found.fail "reader" "go" ["r", "q"] "gone"
    expectEq "a reader that failed is a hole in each relation" (f.reports.map fun p => (p.rel, p.holes.length)) [("r", 1), ("q", 1)]

end CliTest.Suite
