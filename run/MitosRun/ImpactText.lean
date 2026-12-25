module

public import MitosRun.Impact

public section

/-!
The words of `mitos impact` and `mitos path`. All of it is glue: the answers are those of
`MitosRun.Impact.replies`, and a line only counts or shows them. `--all` shows each import, gap and file
that the short text counts.
-/

namespace MitosRun.Impact

open Mitos
open Mitos.LeanProvider (Loc Context)
open Mitos.Modules (Step Affected Gap Coverage)

/-- The observations by their ids. -/
abbrev ById := Std.HashMap Nat Run.Placed

def count (n : Nat) (one many : String) : String := if n == 1 then s!"1 {one}" else s!"{n} {many}"

def confirmedOf (n : Nat) : String := if n == 0 then "none confirmed" else s!"{n} confirmed"

/-- An import as it stands in its file: the byte of its `import`, its flags and its name. -/
def written (p : Run.Placed) : String :=
  let flag (n : String) := if (p.obs.field? n).isSome then n ++ " " else ""
  let name := ((p.obs.field? "name").map (·.text)).getD "?"
  s!"byte {p.site.start} {flag "public"}{flag "meta"}import {flag "all"}{name}"

/-- A step with all of its evidence. -/
def stepText (byId : ById) (s : Step Loc) : String :=
  let via := (s.via.map fun a => "/".intercalate (a.key.param.drop 1)).dedup
  let evidence := match byId[s.imp]? with
    | none => s!"import {s.imp}"
    | some p => s!"{written p}, scope {(Lean.toJson p.scope).compress}, read by {match p.origin with
        | .extractor x => x
        | a => (Lean.toJson a).compress}"
  s!"{evidence} -> {Loc.show s.file} via {", ".intercalate via}, {statusText s.status}"

/-! ## What the answer could not see -/

def packagePrefix : String := "targets not all known: "

/-- The gaps in a few words, those of one kind together. -/
def gapSummary (gs : List Gap) : List String :=
  let whys := gs.filterMap fun | .context w => some w | _ => none
  let (packages, others) := whys.partition (·.startsWith packagePrefix)
  let some' (k : Nat) (one many : String) : List String := if k == 0 then [] else [count k one many]
  let n (p : Gap → Bool) := some' (gs.countP p)
  -- One import can have several reasons.
  let imports := Std.HashSet.ofList (gs.filterMap fun | .unresolved i _ => some i | _ => none)
  others ++
    (if packages.isEmpty then [] else
      [count packages.length "package whose targets are not all known" "packages whose targets are not all known"]) ++
    n (· matches .unread _) "file whose header was not read" "files whose header was not read" ++
    some' imports.size "import that is not settled" "imports that are not settled" ++
    n (· matches .outside _) "Lean file in no build" "Lean files in no build" ++
    n (· matches .unlisted _) "repository with a path that is not UTF-8" "repositories with a path that is not UTF-8"

def gapText (byId : ById) : Gap → String
  | .context w => w
  | .unread f => s!"the header of {Loc.show f}"
  | .unresolved i why => s!"{((byId[i]?).map importAt).getD s!"import {i}"}: {reasonText why}"
  | .outside f => s!"in no build: {Loc.show f}"
  | .unlisted r => s!"a path of {r} that is not UTF-8"

/-- The first two folders of a file, with its repository. -/
def folder (f : Loc) : String := "/".intercalate (f.repo :: f.path.dropLast.take 2)

/-- Each member once with how often it stands in the list, the most frequent first. -/
def tally (l : List String) : List (String × Nat) :=
  (l.foldl (fun m k => m.alter k fun n => some (n.getD 0 + 1)) ({} : Std.TreeMap String Nat)).toList.mergeSort
    fun a b => a.2 ≥ b.2

def coverageLines (byId : ById) (all : Bool) (c : Coverage) : List String :=
  let files := (((c.likely.filterMap (byId[·]?)).map Rules.LeanImport.fileOf).dedup).mergeSort
    (Loc.show · ≤ Loc.show ·)
  let folders := tally (files.map folder)
  let shown := folders.take 5
  let likely := if files.isEmpty then [] else
    [s!"  By name only: {count files.length "file" "files"} in no build may import one of these. " ++
      ", ".intercalate (shown.map fun (d, n) => s!"{d} {n}") ++
        if folders.length > shown.length then s!" and {count (folders.length - shown.length) "more folder" "more folders"}" else ""] ++
    if all then files.map fun f => s!"    {Loc.show f}" else []
  let seen := if c.gaps.isEmpty then ["  Not seen: nothing that this scan could show."] else
    [s!"  Not seen: {", ".intercalate (gapSummary c.gaps)}."] ++
    if all then (c.gaps.map (gapText byId)).mergeSort.map ("    " ++ ·) else []
  likely ++ seen

/-! ## The answers -/

/-- The steps out of each node, for the evidence below it. -/
def outOf {α : Type} [BEq α] [Hashable α] (key : Step Loc → α) (ss : List (Step Loc)) :
    Std.HashMap α (List (Step Loc)) :=
  ss.foldr (fun s m => m.insert (key s) (s :: m.getD (key s) [])) {}

/-- The steps of a node that are supports, whose files are among those that `into` takes. -/
def supportLines (byId : ById) (own : List (Step Loc)) (supports : List Nat) (into : Loc → Bool) :
    List String :=
  let ids := Std.HashSet.ofList supports
  (own.filter fun s => ids.contains s.imp && into s.file).map fun s => s!"      {stepText byId s}"

/-- The nearest first, and those of one distance by name. -/
def ordered {α : Type} (name : α → String) (l : List (Affected α)) : List (Affected α) :=
  l.mergeSort fun a b => a.distance < b.distance || a.distance == b.distance && name a.node ≤ name b.node

def fileLines (byId : ById) (all : Bool) (x : Loc) (l : List (Affected Loc)) (ss : List (Step Loc)) :
    List String :=
  let nodes := Std.HashSet.ofList (l.map (·.node))
  let own := if all then outOf (·.user) ss else {}
  (ordered Loc.show l).flatMap fun m =>
    let how := if m.distance == 1 && m.supports.length == 1 then "imports it"
      else (if m.distance == 1 then "imports it, " else "") ++ "by " ++ count m.supports.length "import" "imports"
    s!"  {m.distance} {Loc.show m.node} {how}{if m.status == .confirmed then ", confirmed" else ""}" ::
      if all then supportLines byId (own.getD m.node []) m.supports fun f => f == x || nodes.contains f
      else []

def repoLines (byId : ById) (all : Bool) (x : String) (l : List (Affected String))
    (ss : List (Step Loc)) : List String :=
  let nodes := Std.HashSet.ofList (l.map (·.node))
  let own := if all then outOf (·.user.repo) ss else {}
  (ordered id l).flatMap fun m =>
    s!"  {m.distance} {m.node} by {count m.supports.length "import" "imports"}\
      {if m.status == .confirmed then ", confirmed" else ""}" ::
      if all then supportLines byId (own.getD m.node []) m.supports fun f =>
        f.repo == x || f.repo != m.node && nodes.contains f.repo
      else []

def routeLines (byId : ById) (w : List (Step Loc)) (n : Nat) : List String :=
  let sure := w.all (·.status == .confirmed)
  s!"  Route {n}, {if sure then "confirmed" else "inferred"}" :: w.map fun s =>
    s!"    {Loc.show s.user} {((byId[s.imp]?).map written).getD s!"import {s.imp}"}"

def importOf (byId : ById) (i : Nat) : String :=
  match byId[i]? with
  | some p => s!"{p.repo}/{p.path} {written p}"
  | none => s!"import {i}"

def pathLines (byId : ById) (all : Bool) (a b : Loc) (steps : Option Nat) (n : Nat)
    (r : Modules.Routes Loc) : List String :=
  let between := (r.between.map (·.imp)).dedup
  let ends := s!"from {Loc.show a} to {Loc.show b}"
  if r.between.isEmpty then [s!"no route {ends}."] else
  let head := match r.listed with
    | none => [s!"more than {Modules.routeLimit} routes of at most {n} steps {ends}, so none is listed. " ++
        "Ask for fewer with --steps."]
    | some l =>
      let sure := l.routes.countP (·.all (·.status == .confirmed))
      let k := l.routes.length
      [(if steps.isNone then s!"{count k "shortest route" "shortest routes"} of " else s!"{count k "route" "routes"} of at most ") ++
        s!"{count n "step" "steps"} {ends}, {confirmedOf sure}." ++
        if l.longer then " There are longer ones, for a higher --steps." else " There is no longer one."] ++
      l.routes.zipIdx.flatMap fun (w, i) => routeLines byId w (i + 1)
  head ++
    (if r.sole.isEmpty then ["  No import is on every known route."] else
      "  On every known route:" :: r.sole.map fun i => s!"    {importOf byId i}") ++
    [s!"  In all, {count between.length "import leads" "imports lead"} from the one file towards the other."] ++
    if all then r.between.map fun s => s!"    {Loc.show s.user} {stepText byId s}" else []

/-- The lines of one context. The first says how much there is to inspect. -/
def replyLines (byId : ById) (all : Bool) (q : Request) (r : Reply) : List String :=
  let head (t : String) := s!"{r.context.name}: {t}"
  match q, r.found with
  | _, .unknown what =>
    [head s!"unknown. This context builds no file for {", ".intercalate what}."]
  | .file x, .file l =>
    (if l.isEmpty then head s!"no import in this build leads to {Loc.show x}."
      else head s!"{count l.length "module" "modules"} to inspect, {confirmedOf (l.countP (·.status == .confirmed))}. \
        This does not say that one breaks.") ::
      fileLines byId all x l r.steps ++ coverageLines byId all r.coverage
  | .repo x, .repo l =>
    (if l.isEmpty then head s!"no import in this build leads to {x}."
      else head s!"{count l.length "repository" "repositories"} to inspect, \
        {confirmedOf (l.countP (·.status == .confirmed))}. Each hop stands alone, so no single route has to join them.") ::
      repoLines byId all x l r.steps ++ coverageLines byId all r.coverage
  | .path a b steps, .path n x =>
    match pathLines byId all a b steps n x with
    | [] => []
    | h :: t => head h :: t ++ coverageLines byId all r.coverage
  | _, _ => []

def subjects : Request → String
  | .file x => s!"the file {Loc.show x}"
  | .repo r => s!"a file of the repository {r}"
  | .path a b _ => s!"both the file {Loc.show a} and the file {Loc.show b}"

/-- The whole text, or why there is none. -/
def lines (q : Request) (only : Option String) (all : Bool) (s : Snapshot) : Except String (List String) := do
  let rs ← replies s q only
  if rs.isEmpty then
    let names := (contexts s).map (·.name)
    return [s!"Unknown: no build of this snapshot holds {subjects q}. " ++
      if names.isEmpty then "It has no Lean build." else s!"Its builds are {", ".intercalate names}."]
  let byId : ById := .ofList (s.scan.placed.map fun p => (p.id, p))
  return rs.flatMap (replyLines byId all q)

/-! ## The arguments -/

/-- `repository/path`, or the name of a repository. An option is neither. -/
def subject (s : String) : Option Request :=
  if s.startsWith "--" then none else
  match s.splitOn "/" with
  | [r] => if r.isEmpty then none else some (.repo r)
  | r :: p => if (r :: p).any (·.isEmpty) then none else some (.file ⟨r, p⟩)
  | [] => none

def fileArg (s : String) : Option Loc :=
  match subject s with
  | some (.file x) => some x
  | _ => none

structure Options where
  report  : Option String := none
  context : Option String := none
  steps   : Option Nat := none
  all     : Bool := false

/-- The flags, each at most once, in any order. -/
def options : List String → Options → Option Options
  | [], o => some o
  | "--all" :: rest, o => if o.all then none else options rest { o with all := true }
  | "--report" :: v :: rest, o =>
    if o.report.isSome || v.isEmpty || v.startsWith "--" then none else options rest { o with report := some v }
  | "--context" :: v :: rest, o =>
    if o.context.isSome || v.isEmpty || v.startsWith "--" then none
    else options rest { o with context := some v }
  | "--steps" :: v :: rest, o =>
    match v.toNat? with
    | some n => if o.steps.isSome then none else options rest { o with steps := some n }
    | none => none
  | _, _ => none

/-- The request, its options and the file, or `none` for arguments that are not understood. -/
def parse : List String → Option (Request × Options × String)
  | "impact" :: x :: rest => do
    let o ← options rest {}
    if o.steps.isSome then none
    return (← subject x, o, ← o.report)
  | "path" :: a :: b :: rest => do
    let o ← options rest {}
    return (.path (← fileArg a) (← fileArg b) o.steps, o, ← o.report)
  | _ => none

def usage : String :=
  "mitos impact <repository>[/<path>] --report <snapshot.jsonl> [--context <name>] [--all] | " ++
  "mitos path <repository>/<path> <repository>/<path> --report <snapshot.jsonl> [--context <name>] " ++
  "[--steps <n>] [--all]"

end MitosRun.Impact
