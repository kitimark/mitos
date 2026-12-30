module

public import Cli.Plan
public import Lean.Data.Json

public section

/-!
# The answer as text and as JSON
-/

namespace Cli

private def cut (limit : Nat) (xs : List String) : List String :=
  xs.take limit ++ if xs.length > limit then [s!"  … and {xs.length - limit} more (--all)"] else []

def Reply.verdict (r : Reply) (limit : Nat) : List String :=
  (if r.complete then "COMPLETE" ++ givenText r.given else "OPEN: there can be more checks than these.") ::
    cut limit (r.doubts.map ("  ? " ++ ·))

def Reply.unchecked (r : Reply) (limit : Nat) : List String :=
  let part (title : String) (fs : List String) := if fs.isEmpty then [] else title :: cut limit (fs.map ("  ! " ++ ·))
  part s!"NO CHECK BUILDS OR READS {many r.stuck.length "file"}:" r.stuck ++
    part s!"CHECKS ONLY READ {many r.onlyRead.length "Lean file"}, and none compiles it, so an error in it is not found:" r.onlyRead

/-- What CI runs and this answer is not about. -/
def Reply.notAbout (r : Reply) : List String :=
  if r.others.isEmpty then [] else
    let shown := ", ".intercalate ((r.others.take 3).map fun (c, s) => s!"`{c}` ({s.text})")
    let more := if r.others.length > 3 then s!" and {r.others.length - 3} more" else ""
    [s!"CI also runs {many r.others.length "command"} that mitos does not follow and mitos.toml does not list, so this answer is not about them: {shown}{more}"]

/-- The verdict comes first. -/
def Reply.text (r : Reply) (limit : Nat) : String :=
  let size := many r.changed "changed file" ++ (if r.skipped == 0 then "" else s!" ({r.skipped} more need no check)") ++
    s!", {many r.reached "file"} import them, {many r.needs.length "check"}."
  let some_ (n : Nat) (xs : List String) := ", ".intercalate (xs.take n) ++ if xs.length > n then s!" and {xs.length - n} more" else ""
  let mark (n : Need) := if n.passed then "[passed]" else "[to run]"
  let full (n : Need) := [s!"{mark n} {n.run}", s!"    {n.when_}",
    let first := if r.uses.2.2.isSome || n.direct.isEmpty then n.compiles else n.compiles.take (n.using_.length + n.unsure.length)
    if first.isEmpty then s!"    compiles or reads {some_ 3 n.direct}" else s!"    look first at {some_ 3 first}"]
  let group (title : String) (show_ : Need → List String) (ns : List Need) :=
    if ns.isEmpty then [] else title :: ns.flatMap show_
  let p := r.plan
  let less := if p.less.isEmpty then [] else
    [s!"Left out, because a check above compiles the same files: {", ".intercalate (p.less.map fun n => s!"{mark n} {n.run}")}"]
  let needs := group "NO PULL REQUEST RUNS THESE. Run them yourself, or tell the user:" full p.late ++
    group "These compile a changed file, or a file that imports one:" full p.builds ++
    group "These compile files that import a change, and none was found to use it. Run them last:" (fun n => [s!"{mark n} {n.run}"]) p.last ++
    group "These only read a changed file:" (fun n => [s!"{mark n} {n.run}"]) p.reads
  let told := if r.told.isEmpty then [] else [s!"Documents name it too, and nothing checks them: {some_ 3 ((r.told.map (·.2.text)).eraseDups)}"]
  let (yes, maybe, failed) := r.uses
  let uses := match failed with
    | some why => if r.reached == 0 then [] else [s!"Who uses what changed is not known, so this follows imports alone: {why}."]
    | none => if r.reached == 0 then [] else if yes + maybe == 0 then ["None of them was found to use what changed."] else
      [s!"{yes} of them use what changed" ++ if maybe == 0 then "." else s!", and of {maybe} more it is not known (not built, or a use that leaves no trace)."] ++
        r.first.map ("  " ++ ·)
  "\n".intercalate (r.verdict limit ++ size :: uses ++ r.unchecked limit ++ needs ++ less ++ told ++ r.notAbout ++
    ["Follows imports, Lake targets, mitos.toml and scripts. A folder or a pattern in a script is not followed."])

def Reply.json (r : Reply) : Lean.Json := .mkObj [
  ("complete", r.complete), ("open_because", .arr (r.doubts.map Lean.Json.str).toArray),
  ("given", .arr (r.given.map Lean.Json.str).toArray),
  ("changed", r.changed), ("skipped", r.skipped), ("importing_files", r.reached),
  ("uses_not_known_because", (r.uses.2.2.map Lean.Json.str).getD .null),
  ("no_check", .arr (r.stuck.map Lean.Json.str).toArray),
  ("only_read", .arr (r.onlyRead.map Lean.Json.str).toArray),
  ("documents", .arr (r.told.map fun (f, s) => .mkObj [("names", f), ("at", s.text)]).toArray),
  ("not_about", .arr (r.others.map fun (c, s) => .mkObj [("run", c), ("at", s.text)]).toArray),
  ("checks", .arr (r.needs.map fun n => .mkObj [("run", n.run), ("when", n.when_), ("on_pull_request", n.pr), ("passed", n.passed),
    ("uses", .arr (n.using_.map Lean.Json.str).toArray), ("may_use", .arr (n.unsure.map Lean.Json.str).toArray),
    ("compiles", .arr (n.compiles.map Lean.Json.str).toArray), ("direct", .arr (n.direct.map Lean.Json.str).toArray)]).toArray)]

end Cli
