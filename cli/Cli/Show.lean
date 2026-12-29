module

public import Cli.Facts
public import Cli.Uses
public import Cli.Shell
meta import Cli.Shell
public import Std.Data.HashSet
public import Lean.Data.Json

public section

/-!
# The answer as text and as JSON
-/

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

structure Reply where
  complete : Bool
  doubts : List String
  given : List String
  changed : Nat
  skipped : Nat
  reached : Nat
  needs : List Need
  stuck : List String
  /-- Changed Lean files that some check reads as text and none compiles. -/
  onlyRead : List String
  told : List (String × Spot)
  /-- Files that import a change, by what is known of their uses: it is used, it may be, and the reason if nothing is known. -/
  uses : Nat × Nat × Option String
  /-- The nearest uses, each with its line. -/
  first : List String

def reply (f : Facts) (passed : List String) (u : Uses := {}) : Option Reply := do
  let a ← ask (.of f.ledger) checksQuery (f.changed.map (⟨"changed", ·⟩))
  let changed := Std.HashSet.ofList f.changed
  let states := a.nearest.map (·.1)
  let ofKind (k : String) := (states.filter (·.point == k)).map (·.name)
  let hops := a.hops
  let back := hops.foldl (init := (∅ : Std.HashMap State (List State))) fun m (s, _, t) => m.insert t (s :: m.getD t [])
  -- These states, and all that leads to them.
  let before (ends : List State) : Std.HashSet State := Id.run do
    let mut seen : Std.HashSet State := {}
    let mut todo := ends
    for _ in [0:states.length + 1] do
      let new := unique (todo.filter (!seen.contains ·))
      if new.isEmpty then break
      seen := seen.insertMany new
      todo := new.flatMap (back.getD · [])
    return seen
  let compiled := before ((hops.filter fun (_, l, t) => t.point == "check" && l.rel == "builds").map (·.1))
  let needs := (states.filter (·.point == "check")).map fun check =>
    let run := check.name
    let row := (f.table.checks.find? (·.run == run)).getD { run }
    let home := row.package
    let leading := before [check]
    -- The nearest to the change first.
    let files := (states.filter fun s => s.point == "file" && leading.contains s && !changed.contains s.name).map (·.name)
    let (own, other) := files.partition (home != "" && below home ·)
    -- In its own package, what may use a change comes before what does so elsewhere: nobody else compiles it.
    let (using_, unsure) := (u.using_.contains, fun f => u.unsure.contains f && !u.using_.contains f)
    let first := own.filter using_ ++ own.filter unsure ++ other.filter using_ ++ other.filter unsure
    let into := hops.filter (·.2.2 == check)
    { run, when_ := row.when_, pr := row.pr, passed := passed.contains run, compiles := first ++ (own ++ other).filter fun f => !using_ f && !unsure f
      using_ := first.filter using_, unsure := first.filter unsure
      direct := unique ((into.filter (·.1.point == "changed")).map (·.1.name))
      own := into.any fun (s, l, _) => s.point == "changed" && l.rel == "builds"
      roots := unique ((into.filter (·.2.1.rel == "builds")).map (·.1)) }
  let files := ofKind "file"
  let others := files.filter (!changed.contains ·)
  let stuck := unique ((a.stuck fun s => s.point != "check").map (·.name))
  return { complete := a.complete, doubts := unique (a.holes.map (·.why)), given := givenOf a
           changed := f.changed.length, skipped := f.skipped, reached := files.length, needs
           -- Files that a check may read come before those that only import one.
           stuck, onlyRead := f.changed.filter fun x => x.endsWith ".lean" && (x.splitOn "/").getLast? != some "lakefile.lean" &&
             !stuck.contains x && !compiled.contains ⟨"changed", x⟩
           told := f.told
           uses := ((others.filter u.using_.contains).length, (others.filter fun f => u.unsure.contains f && !u.using_.contains f).length, u.failed)
           first := u.first }

private def cut (limit : Nat) (xs : List String) : List String :=
  xs.take limit ++ if xs.length > limit then [s!"  … and {xs.length - limit} more (--all)"] else []

/-- `lake build` and nothing else. Such a check finds nothing that another one does not find, if that one builds the same as strictly. -/
def onlyBuilds (run : String) : Bool :=
  -- The words as they are written, too: the shell reads past `!`, `time` or a variable in front.
  run.startsWith "lake " && !run.contains '`' && match shell run with
    | [c] => match c.words with
      | "lake" :: "build" :: _ | "lake" :: "--dir" :: _ :: "build" :: _ => true
      | _ => false
    | _ => false

#guard onlyBuilds "lake --dir core build --wfail"
#guard !onlyBuilds "lake build && lake test"
#guard !onlyBuilds "lake build A; ./t.sh" && !onlyBuilds "lake build A\n./t.sh" && !onlyBuilds "lake build A&&./t.sh" && !onlyBuilds "lake build $(./t.sh)"

/-- Whether a command that ends with 0 shows that each part of it did. That holds for `a && b`. After `;`, `|`, `||`, `&` or in
`$( )` a part can fail and nobody sees it. A sign in quotes counts too: then a check runs that could have been left out. -/
def allPass (run : String) : Bool :=
  let rest := run.replace "&&" " "
  !rest.toList.any (";|&\n`".toList.contains ·) && (rest.splitOn "$(").length == 1 && !(rest.splitOn " ").contains "!"

#guard allPass "cd a && lake build --wfail" && allPass "./build.sh -x"
#guard !allPass "lake build || true" && !allPass "lake build | cat" && !allPass "lake build; true" && !allPass "lake build\ntrue" && !allPass "! lake build"

/-- How strict a check builds, as far as its command says it. A script says nothing, so it counts as a plain build. -/
structure Strict where
  /-- What fails it: 0 is an error, 1 also a warning, 2 also an info, 3 also a trace. -/
  fails : Nat := 0
  /-- `-K` and `-R`, which change what is built. -/
  config : List String := []
  /-- Whether all of its options are known here, and its pass shows that the build passed. A facet, as in `Lib:docs`, is another
  build of the same files. -/
  known : Bool := true
  deriving BEq, Repr

private def levels : List (String × Nat) := [("error", 0), ("warning", 1), ("warn", 1), ("info", 2), ("information", 2), ("trace", 3)]

/-- From the words of one `lake` command. Of two levels Lake takes the last. -/
private def Strict.ofWords (s : Strict) : List String → Strict
  | [] | "--" :: _ => s
  -- Nothing after the name of a program is for Lake.
  | "exe" :: w :: _ => if w.startsWith "-" then { s with known := false } else s
  | "--fail-level" :: l :: ws => level l ws
  | "--log-level" :: _ :: ws | "--dir" :: _ :: ws | "-d" :: _ :: ws => s.ofWords ws
  | "-K" :: o :: ws => { s with config := s.config ++ ["-K" ++ o] }.ofWords ws
  | w :: ws =>
    -- These build nothing, or other modules than the targets of the package.
    if ["lint", "check-lint", "check-test", "check-build", "comparator"].contains w then { s with known := false }
    else if w == "--wfail" then level "warning" ws else if w == "--iofail" then level "info" ws
    else if w.startsWith "--fail-level=" then level (w.drop 13).copy ws
    else if ["-q", "--quiet", "-v", "--verbose", "--ansi", "--no-ansi"].contains w || w.startsWith "--log-level=" || w.startsWith "--dir=" then s.ofWords ws
    else if w == "-R" || w == "--reconfigure" then { s with config := s.config ++ ["-R"] }.ofWords ws
    else if w.startsWith "-K" && w != "-K" then { s with config := s.config ++ [w] }.ofWords ws
    else if w.startsWith "-" || w.contains ':' || w.contains '$' then { s with known := false }
    else s.ofWords ws
where
  level (l : String) (ws : List String) : Strict := match levels.lookup l with
    | some n => { s with fails := n }.ofWords ws
    | none => { s with known := false }

/-- Of several `lake` commands the weakest counts, since any of them can be the one that builds. -/
def strictOf (run : String) : Strict :=
  if !allPass run then { known := false } else
  match (shell run).filterMap fun c => match c.words.dropWhile (· != "lake") with
    | _ :: ws => some (({} : Strict).ofWords ws)
    | [] => none
  with
  | [] => {}
  | s :: ss => ss.foldl (init := s) fun a b => ⟨min a.fails b.fails, a.config, a.known && b.known && a.config == b.config⟩

/-- Whether a pass of `a` says all that a pass of `b` says, if it builds the same. -/
def Strict.covers (a b : Strict) : Bool := a.known && b.known && b.fails ≤ a.fails && a.config == b.config

#guard (strictOf "lake build --wfail").covers (strictOf "lake build -q --log-level=info A")
#guard !(strictOf "lake build A B").covers (strictOf "lake build --wfail")
#guard !(strictOf "lake build --wfail").covers (strictOf "lake build --iofail")
#guard (strictOf "lake build --iofail").covers (strictOf "lake --dir a build --fail-level warning")
#guard !(strictOf "lake build --wfail --fail-level=error").covers (strictOf "lake build --wfail")
#guard !(strictOf "lake -Kenv=dev build").covers (strictOf "lake build") && !(strictOf "lake build").covers (strictOf "lake -K env=dev build")
#guard (strictOf "lake build -R -K env=dev --wfail").covers (strictOf "lake build -R -Kenv=dev")
#guard !(strictOf "lake build --new").covers (strictOf "lake build") && !(strictOf "lake build").covers (strictOf "lake build --new")
#guard !(strictOf "lake build").covers (strictOf "lake build A:docs") && !(strictOf "lake build A:deps").covers (strictOf "lake build A")
#guard !(strictOf "lake build --wfail && lake test").covers (strictOf "lake build --wfail")
#guard !(strictOf "timeout 9 lake -Kenv=dev build").covers (strictOf "lake build")
#guard !(strictOf "lake lint").covers (strictOf "lake build") && !(strictOf "lake --dir a check-test").covers (strictOf "lake --dir a build t")
#guard !(strictOf "lake build --wfail || true").covers (strictOf "lake build") && !(strictOf "./build.sh | cat").covers (strictOf "lake build")
#guard strictOf "lake exe a --wfail" == {} && strictOf "lake test -- --wfail" == {} && strictOf "./build.sh --wfail" == {}

/-- Whether a pass of `m` also is one of `n`: it builds at least the same, reads at least the same changed files, such as a
lakefile, is at least as strict, and runs on each pull request that runs `n`. -/
private def Need.covers (m n : Need) : Bool :=
  (m.pr || !n.pr) && n.roots.all m.roots.contains && n.direct.all m.direct.contains && (strictOf m.run).covers (strictOf n.run)

/-- Each check, or the one that already does all of it. A nightly check does not stand in for one of a pull request. -/
def covered (needs : List Need) : List (Need × Option Need) :=
  needs.zipIdx.map fun (n, i) => (n, if !onlyBuilds n.run || n.roots.isEmpty then none else
    (needs.zipIdx.find? fun (m, j) => i != j && m.covers n &&
      -- Of two that say the same, the first one stays.
      (j < i || !onlyBuilds m.run || !n.covers m)).map (·.1))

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
  (if r.complete then "COMPLETE" ++ givenText r.given else "OPEN: there can be more checks than these.") ::
    cut limit (r.doubts.map ("  ? " ++ ·))

def Reply.unchecked (r : Reply) (limit : Nat) : List String :=
  let part (title : String) (fs : List String) := if fs.isEmpty then [] else title :: cut limit (fs.map ("  ! " ++ ·))
  part s!"NO CHECK BUILDS OR READS {many r.stuck.length "file"}:" r.stuck ++
    part s!"CHECKS ONLY READ {many r.onlyRead.length "Lean file"}, and none compiles it, so an error in it is not found:" r.onlyRead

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
  ("only_read", .arr (r.onlyRead.map Lean.Json.str).toArray),
  ("documents", .arr (r.told.map fun (f, s) => .mkObj [("names", f), ("at", s.text)]).toArray),
  ("checks", .arr (r.needs.map fun n => .mkObj [("run", n.run), ("when", n.when_), ("on_pull_request", n.pr), ("passed", n.passed),
    ("uses", .arr (n.using_.map Lean.Json.str).toArray), ("may_use", .arr (n.unsure.map Lean.Json.str).toArray),
    ("compiles", .arr (n.compiles.map Lean.Json.str).toArray), ("direct", .arr (n.direct.map Lean.Json.str).toArray)]).toArray)]

end Cli
