module

public import Cli.Repo

public section

/-! # What a go.mod says -/

namespace Cli

/-- The path of the module that a `go.mod` describes. -/
def modulePath (goMod : String) : Option String :=
  (((lines goMod).map (·.replace "\t" " ")).find? (·.startsWith "module ")).map fun l =>
    ((((l.splitOn "//").headD "").trimAscii.copy.splitOn " ").getLastD "").replace "\"" ""

/-- The modules that a go.mod requires, or nothing if a line of it is none that Go knows. -/
def requiresOf (goMod : String) : Option (List String) := Id.run do
  let mut block := ""
  let mut out := []
  for l in goMod.splitOn "\n" do
    let ws := ((((l.splitOn "//").headD "").map fun c => if c == '\t' || c == '\r' then ' ' else c).splitOn " ").filter (· != "") |>.map (·.replace "\"" "")
    match ws with
    | [] => pure ()
    | [")"] => if block == "" then return none else block := ""
    | w :: rest =>
      let (kind, ws) := if block != "" then (block, ws) else (w, rest)
      unless ["module", "go", "toolchain", "require", "replace", "exclude", "retract", "tool", "ignore", "godebug"].contains kind do return none
      if block == "" && rest == ["("] then block := kind
      else if kind == "require" then out := ws.take 1 ++ out
  return if (goMod.splitOn "module ").length > 1 then some out.reverse else none

#guard requiresOf "module a\ngo 1.25\nrequire b/c v1.0.0 // it\nrequire (\n\td v1\n)\n" == some ["b/c", "d"] && requiresOf "module a\nnonsense (\n" == none

end Cli
