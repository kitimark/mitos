module

public import Cli.Calls
public import Cli.Steps
public import Cli.Lake

public section

/-!
# What CI runs of Lake
-/

namespace Cli

/-- What `leanprover/lean-action` runs. It finds out by itself whether there are tests and a linter. -/
private def ofAction (file : String) (packages : List Package) (es : List Entry) (e : Entry) : List Call :=
  match e.ofStep "uses" with
  | none => []
  | some step =>
    let input (k : String) := (valueAt es (k :: "with" :: step)).getD ""
    let dir := clean (input "lake-package-directory")
    let has (test : Package → Bool) := packages.any fun p => p.dir == dir && test p
    let on (k : String) (found : Bool) := input k == "true" || found && input k != "false" && input "auto-config" != "false"
    let lines := (if input "mk_all-check" == "true" then [s!"lake exe mk_all --check {input "mk_all-args"}"] else []) ++
      (if on "build" true then [s!"lake build {input "build-args"}"] else []) ++
      (if on "test" (has (·.testDriver.isSome)) then [s!"lake test {input "test-args"}"] else []) ++
      (if on "lint" (has fun p => p.lintDriver.isSome || p.builtinLint) then [s!"lake lint {input "lint-args"}"] else []) ++
      match input "lake-check" with | "true" => ["lake check"] | "paranoid" => ["lake check --paranoid"] | _ => []
    lines.flatMap fun l => callsOfText file true e.line dir l

/-- The workflows and actions in `.github/`, and each action of the repository that one of them uses. -/
partial def workflowsOf (root : String) (files : List String) : IO (List String) := do
  let there := Std.HashSet.ofList files
  let rec go (todo out : List String) : IO (List String) := do
    match todo with
    | [] => return out.reverse
    | f :: rest =>
      if out.contains f then go rest out else
      let more := ((yaml (← IO.FS.readFile s!"{root}/{f}")).flatMap actionFiles).filter there.contains
      go (more ++ rest) (f :: out)
  go (files.filter ofCi) []

/-- Every command of Lake in `.github/` and in these files. Tests of the CI scripts are left out, since their commands are made up. A value of a
workflow that no step runs by itself, such as one of a matrix, is searched too. -/
def callsOfCi (root : String) (files workflows : List String) (packages : List Package) : IO (List Call) := do
  let mut out := []
  for f in (files.filter (·.startsWith ".github/") ++ workflows).eraseDups.filter fun (f : String) => (f.splitOn ".test.").length == 1 do
    if f.endsWith ".sh" then out := out ++ callsOfText f false 1 "" (← IO.FS.readFile s!"{root}/{f}")
    else if f.endsWith ".yml" || f.endsWith ".yaml" then
      let es := yaml (← IO.FS.readFile s!"{root}/{f}")
      for e in es do
        if (e.value.splitOn "leanprover/lean-action").length > 1 then out := out ++ ofAction f packages es e
        else if let some s := (runsOf [e]).head? then
          let dir := ((runsOf es).find? (·.line == s.line)).elim "" (·.dir)
          out := out ++ callsOfText f true s.line dir s.run
        else unless ["name", "description"].contains (e.path.headD "") do
          out := out ++ (callsOfText f true e.line "" e.value).map fun c =>
            if (e.value.splitOn ".lake/build/bin/").length > 1 then { c with text := none } else c
  return out

end Cli
