module

public import Cli.Facts
public import Std.Data.HashSet
public import Lean.Data.Json

public section

/-!
# The answer as text and as JSON
-/

set_option autoImplicit false

namespace Cli
open Mitos

/-- One check that the change can affect. -/
structure Need where
  run : String
  when_ : String
  pr : Bool
  passed : Bool
  /-- Affected files that it compiles, those of its own package first and then the nearest to the change. The
  changed files are left out. -/
  compiles : List String
  /-- Changed files that it compiles or reads by itself. -/
  direct : List String
  /-- Whether it compiles one of the changed files itself. -/
  own : Bool
  /-- The affected files that it starts to build from. It compiles what they import too. -/
  roots : List State

/-- The files that lead to a check, nearest to the change first. The search goes breadth first, so the order
of its hops is the order of distance. -/
def leading (hops : List Hop) (order : List State) (check : State) : List State := Id.run do
  let back := hops.foldl (init := (∅ : Std.HashMap State (List State))) fun m h => m.insert h.after (h.before :: m.getD h.after [])
  let mut seen : Std.HashSet State := ∅
  let mut todo := [check]
  for _ in [0:hops.length + 1] do
    match todo with
    | [] => break
    | s :: rest =>
      let new := (back.getD s []).filter (!seen.contains ·)
      seen := new.foldl (·.insert ·) seen
      todo := new.eraseDups ++ rest
  return order.filter seen.contains

structure Reply where
  complete : Bool
  doubts : List String
  given : List String
  changed : Nat
  skipped : Nat
  reached : Nat
  needs : List Need
  stuck : List String
  told : List (String × Spot)

def reply (f : Facts) (passed : List String) : Option Reply := do
  let q := checksQuestion
  let a ← ask f.ledger q.steps start
  let ends := (a.states.filter fun s => q.ends.contains s.point).eraseDups
  let given := ((a.leansOn f.ledger q.steps).filterMap fun x => (f.ledger.report? x.1 x.2).map (·.readers)).flatten.eraseDups
  let order := a.states.eraseDups
  let changed := f.changed
  let needs := ends.map fun s =>
    let run := s.vars.getD 0 ""
    let check : State := ⟨"check", [run]⟩
    let row := (f.table.checks.find? (·.run == run)).getD { run }
    let home := row.package
    let files := ((leading a.hops order check).filter (·.point == "file")).filterMap (·.vars.head?) |>.filter (!changed.contains ·)
    let (own, other) := files.partition (home != "" && below home ·)
    { run, when_ := s.vars.getD 1 "", pr := row.pr, passed := passed.contains run, compiles := own ++ other
      direct := (a.hops.filter fun h => h.after == check && h.before.point == "changed").filterMap (·.before.vars.head?) |>.eraseDups
      own := a.hops.any fun h => h.after == check && h.before.point == "changed" && h.link.rel == "builds"
      roots := ((a.hops.filter fun h => h.after == check && h.link.rel == "builds").map (·.before)).eraseDups }
  let doubts := (if a.whole then [] else ["the search stopped at its limit"]) ++
    (a.doubts.map fun d => (d.hole.map (·.why)).getD s!"nobody read {d.rel} in {d.unit}").eraseDups
  return { complete := a.complete, doubts, given, changed := f.changed.length, skipped := f.skipped
           reached := ((a.states.filter (·.point == "file")).map (·.vars)).eraseDups.length, needs
           -- Files that a check may read come before those that only import one.
           stuck := (a.stuck q).flatMap (·.vars) |>.eraseDups
           told := f.told }

private def many (n : Nat) (one : String) : String := s!"{n} {one}{if n == 1 then "" else "s"}"

private def cut (limit : Nat) (xs : List String) : List String :=
  xs.take limit ++ if xs.length > limit then [s!"  … and {xs.length - limit} more (--all)"] else []

/-- `lake build` and nothing else. Such a check finds nothing that another one does not find, if that one builds the same. -/
def onlyBuilds (run : String) : Bool :=
  match run.splitOn " " with
  | "lake" :: "build" :: rest | "lake" :: "--dir" :: _ :: "build" :: rest => rest.all fun w => !["&&", "||", ";", "|"].contains w
  | _ => false

#guard onlyBuilds "lake --dir core build --wfail"
#guard !onlyBuilds "lake build && lake test"

/-- Each check, or the one that already does all of it. A nightly check does not stand in for one of a pull request. -/
def covered (needs : List Need) : List (Need × Option Need) :=
  needs.zipIdx.map fun (n, i) => (n, if !onlyBuilds n.run || n.roots.isEmpty then none else
    (needs.zipIdx.find? fun (m, j) => i != j && (m.pr || !n.pr) && n.roots.all m.roots.contains &&
      -- Of two that build the same, the first one stays.
      (j < i || !onlyBuilds m.run || !m.roots.all n.roots.contains)).map (·.1))

/-- The verdict comes first. -/
def Reply.text (r : Reply) (limit : Nat) : String :=
  let given := ", ".intercalate r.given
  let verdict := if r.complete then s!"COMPLETE, given {given}." else "OPEN: there can be more checks than these."
  let doubts := cut limit (r.doubts.map ("  ? " ++ ·))
  let size := many r.changed "changed file" ++ (if r.skipped == 0 then "" else s!" ({r.skipped} more need no check)") ++
    s!", {many r.reached "file"} import them, {many r.needs.length "check"}."
  let some_ (n : Nat) (xs : List String) := ", ".intercalate (xs.take n) ++ if xs.length > n then s!" and {xs.length - n} more" else ""
  let mark (n : Need) := if n.passed then "[passed]" else "[to run]"
  let full (n : Need) := [s!"{mark n} {n.run}", s!"    {n.when_}",
    if n.compiles.isEmpty then s!"    compiles or reads {some_ 3 n.direct}" else s!"    look first at {some_ 3 n.compiles}"]
  let group (title : String) (show_ : Need → List String) (ns : List Need) :=
    if ns.isEmpty then [] else title :: ns.flatMap show_
  let (less, needs) := (covered r.needs).partition (·.2.isSome)
  let needs := needs.map (·.1)
  let less := if less.isEmpty then [] else
    [s!"Left out, because a check above compiles the same files: {", ".intercalate (less.map fun (n, _) => s!"{mark n} {n.run}")}"]
  let late := needs.filter (!·.pr)
  let (builds, reads) := (needs.filter (·.pr)).partition fun n => n.own || !n.compiles.isEmpty
  let needs := group "NO PULL REQUEST RUNS THESE. Run them yourself, or tell the user:" full late ++
    group "These compile a changed file, or a file that imports one:" full builds ++
    group "These only read a changed file:" (fun n => [s!"{mark n} {n.run}"]) reads
  let stuck := if r.stuck.isEmpty then [] else
    s!"NO CHECK BUILDS OR READS {many r.stuck.length "file"}:" :: cut limit (r.stuck.map ("  ! " ++ ·))
  let told := if r.told.isEmpty then [] else [s!"Documents name it too, and nothing checks them: {some_ 3 ((r.told.map (·.2.text)).eraseDups)}"]
  "\n".intercalate (verdict :: doubts ++ size :: stuck ++ needs ++ less ++ told ++
    ["Follows imports, Lake targets, mitos.toml and scripts. A folder or a pattern in a script is not followed."])

def Reply.json (r : Reply) : Lean.Json := .mkObj [
  ("complete", r.complete), ("open_because", .arr (r.doubts.map Lean.Json.str).toArray),
  ("given", .arr (r.given.map Lean.Json.str).toArray),
  ("changed", r.changed), ("skipped", r.skipped), ("importing_files", r.reached),
  ("no_check", .arr (r.stuck.map Lean.Json.str).toArray),
  ("documents", .arr (r.told.map fun (f, s) => .mkObj [("names", f), ("at", s.text)]).toArray),
  ("checks", .arr (r.needs.map fun n => .mkObj [("run", n.run), ("when", n.when_), ("on_pull_request", n.pr), ("passed", n.passed),
    ("compiles", .arr (n.compiles.map Lean.Json.str).toArray), ("direct", .arr (n.direct.map Lean.Json.str).toArray)]).toArray)]

end Cli
