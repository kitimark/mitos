module

public import Cli.Facts
public import Cli.Uses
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
  /-- Affected files that it compiles, without the changed ones. Those that use a change or may use it come first, then
  those of its own package, then the nearest to the change. -/
  compiles : List String
  /-- Those of them that use what changed, and those of which that is not known. -/
  using_ : List String
  unsure : List String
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
  /-- Files that import a change, by what is known of their uses: it is used, it may be, and the reason if nothing is known. -/
  uses : Nat × Nat × Option String
  /-- The nearest uses, each with its line. -/
  first : List String

def reply (f : Facts) (passed : List String) (u : Uses := {}) : Option Reply := do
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
    -- In its own package, what may use a change comes before what does so elsewhere: nobody else compiles it.
    let (using_, unsure) := (u.using_.contains, fun f => u.unsure.contains f && !u.using_.contains f)
    let first := own.filter using_ ++ own.filter unsure ++ other.filter using_ ++ other.filter unsure
    { run, when_ := s.vars.getD 1 "", pr := row.pr, passed := passed.contains run, compiles := first ++ (own ++ other).filter fun f => !using_ f && !unsure f
      using_ := first.filter using_, unsure := first.filter unsure
      direct := (a.hops.filter fun h => h.after == check && h.before.point == "changed").filterMap (·.before.vars.head?) |>.eraseDups
      own := a.hops.any fun h => h.after == check && h.before.point == "changed" && h.link.rel == "builds"
      roots := ((a.hops.filter fun h => h.after == check && h.link.rel == "builds").map (·.before)).eraseDups }
  let doubts := (if a.whole then [] else ["the search stopped at its limit"]) ++
    (a.doubts.map fun d => (d.hole.map (·.why)).getD s!"nobody read {d.rel} in {d.unit}").eraseDups
  return { complete := a.complete, doubts, given, changed := f.changed.length, skipped := f.skipped
           reached := ((a.states.filter (·.point == "file")).map (·.vars)).eraseDups.length, needs
           -- Files that a check may read come before those that only import one.
           stuck := (a.stuck q).flatMap (·.vars) |>.eraseDups
           told := f.told
           uses := let fs := ((a.states.filter (·.point == "file")).filterMap (·.vars.head?)).eraseDups.filter (!changed.contains ·)
             ((fs.filter u.using_.contains).length, (fs.filter fun f => u.unsure.contains f && !u.using_.contains f).length, u.failed)
           first := u.first }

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

/-- The checks in the order in which to run them. -/
structure Plan where
  /-- No pull request runs these, so nobody else finds a break. -/
  late : List Need
  builds : List Need
  /-- They compile no change themselves, and no file that uses one or may. -/
  last : List Need
  reads : List Need
  /-- Another one does all of it. -/
  less : List Need

def Plan.all (p : Plan) : List Need := p.late ++ p.builds ++ p.last ++ p.reads

def Reply.plan (r : Reply) : Plan :=
  let (less, needs) := (covered r.needs).partition (·.2.isSome)
  let needs := needs.map (·.1)
  let (builds, reads) := (needs.filter (·.pr)).partition fun n => n.own || !n.compiles.isEmpty
  let (last, builds) := builds.partition fun n => r.uses.2.2.isNone && !n.own && n.direct.isEmpty && n.using_.isEmpty && n.unsure.isEmpty
  { late := needs.filter (!·.pr), builds, last, reads, less := less.map (·.1) }

def Reply.verdict (r : Reply) (limit : Nat) : List String :=
  (if r.complete then s!"COMPLETE, given {", ".intercalate r.given}." else "OPEN: there can be more checks than these.") ::
    cut limit (r.doubts.map ("  ? " ++ ·))

def Reply.unchecked (r : Reply) (limit : Nat) : List String :=
  if r.stuck.isEmpty then [] else
    s!"NO CHECK BUILDS OR READS {many r.stuck.length "file"}:" :: cut limit (r.stuck.map ("  ! " ++ ·))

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
  "\n".intercalate (r.verdict limit ++ size :: uses ++ r.unchecked limit ++ needs ++ less ++ told ++
    ["Follows imports, Lake targets, mitos.toml and scripts. A folder or a pattern in a script is not followed."])

def Reply.json (r : Reply) : Lean.Json := .mkObj [
  ("complete", r.complete), ("open_because", .arr (r.doubts.map Lean.Json.str).toArray),
  ("given", .arr (r.given.map Lean.Json.str).toArray),
  ("changed", r.changed), ("skipped", r.skipped), ("importing_files", r.reached),
  ("uses_not_known_because", (r.uses.2.2.map Lean.Json.str).getD .null),
  ("no_check", .arr (r.stuck.map Lean.Json.str).toArray),
  ("documents", .arr (r.told.map fun (f, s) => .mkObj [("names", f), ("at", s.text)]).toArray),
  ("checks", .arr (r.needs.map fun n => .mkObj [("run", n.run), ("when", n.when_), ("on_pull_request", n.pr), ("passed", n.passed),
    ("uses", .arr (n.using_.map Lean.Json.str).toArray), ("may_use", .arr (n.unsure.map Lean.Json.str).toArray),
    ("compiles", .arr (n.compiles.map Lean.Json.str).toArray), ("direct", .arr (n.direct.map Lean.Json.str).toArray)]).toArray)]

end Cli
