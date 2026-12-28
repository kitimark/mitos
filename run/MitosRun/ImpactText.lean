module

public import MitosRun.Impact
public import Std.Data.HashMap
public import Std.Data.HashSet

public section

/-!
The words of `mitos impact` and `mitos path`. All of it is glue: it reads the result that the JSON holds too
(`Mitos.Query.Imports` and its evidence), and a line only counts or shows it. `--all` shows each import, gap
and file that the short text counts.
-/

namespace MitosRun.Impact

open Mitos
open Mitos.LeanProvider (Loc)
open Mitos.Modules (Affected)
open Mitos.Query (FileRef Subject ImportStep ImportGap ImportAnswer Imports)

/-- The observations by their ids. -/
abbrev ById := Std.HashMap Nat Run.Placed

def count (n : Nat) (one many : String) : String := if n == 1 then s!"1 {one}" else s!"{n} {many}"

def confirmedOf (n : Nat) : String := if n == 0 then "none confirmed" else s!"{n} confirmed"

/-- An import as it stands in its file: the byte of its `import`, its flags and its name. -/
def written (p : Run.Placed) : String :=
  let flag (n : String) := if (p.obs.field? n).isSome then n ++ " " else ""
  let name := ((p.obs.field? "name").map (·.text)).getD "?"
  s!"byte {p.site.start} {flag "public"}{flag "meta"}import {flag "all"}{name}"

/-- The file that holds the import. -/
def userOf (byId : ById) (s : ImportStep) : FileRef :=
  match byId[s.imp]? with
  | some p => ⟨p.repo, p.path⟩
  | none => ⟨"?", "?"⟩

/-- The witnesses of a step have one status, and there is one or more. -/
def stepStatus (s : ImportStep) : Status :=
  if s.witnesses.any (·.status == .confirmed) then .confirmed else .inferred

/-- A step with all of its evidence. -/
def stepText (byId : ById) (s : ImportStep) : String :=
  let via := (s.witnesses.map fun a => "/".intercalate (a.key.param.drop 1)).dedup
  let evidence := match byId[s.imp]? with
    | none => s!"import {s.imp}"
    | some p => s!"{written p}, scope {(Lean.toJson p.scope).compress}, read by {match p.origin with
        | .extractor x => x
        | a => (Lean.toJson a).compress}"
  s!"{evidence} -> {FileRef.show s.file} via {", ".intercalate via}, {statusText (stepStatus s)}"

/-! ## What the answer could not see -/

def packagePrefix : String := "targets not all known: "

/-- The gaps in a few words, those of one kind together. -/
def gapSummary (gs : List ImportGap) : List String :=
  let whys := gs.filterMap fun | .context w => some w | _ => none
  let (packages, others) := whys.partition (·.startsWith packagePrefix)
  let some' (k : Nat) (one many : String) : List String := if k == 0 then [] else [count k one many]
  let n (p : ImportGap → Bool) := some' (gs.countP p)
  -- One import can have several reasons.
  let imports := Std.HashSet.ofList (gs.filterMap fun | .unresolved i _ => some i | _ => none)
  others ++
    (if packages.isEmpty then [] else
      [count packages.length "package whose targets are not all known" "packages whose targets are not all known"]) ++
    n (· matches .unread _) "file whose header was not read" "files whose header was not read" ++
    some' imports.size "import that is not settled" "imports that are not settled" ++
    n (· matches .outside _) "Lean file in no build" "Lean files in no build" ++
    n (· matches .unlisted _) "repository with a path that is not UTF-8" "repositories with a path that is not UTF-8"

def gapText (byId : ById) : ImportGap → String
  | .context w => w
  | .unread f => s!"the header of {FileRef.show f}"
  | .unresolved i why => s!"{((byId[i]?).map importAt).getD s!"import {i}"}: {reasonText why}"
  | .outside f => s!"in no build: {FileRef.show f}"
  | .unlisted r => s!"a path of {r} that is not UTF-8"

/-- The first two folders of a file, with its repository. -/
def folder (f : Loc) : String := "/".intercalate (f.repo :: f.path.dropLast.take 2)

def coverageLines (byId : ById) (all : Bool) (c : ImportAnswer) : List String :=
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

/-- The steps out of each node, for the evidence below it. Each leads into the subject or another node. -/
def outOf {α : Type} [BEq α] [Hashable α] (key : ImportStep → α) (ss : List ImportStep) :
    Std.HashMap α (List ImportStep) :=
  ss.foldr (fun s m => m.insert (key s) (s :: m.getD (key s) [])) {}

/-- The steps of a node that are supports. -/
def supportLines (byId : ById) (own : List ImportStep) (supports : List Nat) : List String :=
  let ids := Std.HashSet.ofList supports
  (own.filter (ids.contains ·.imp)).map fun s => s!"      {stepText byId s}"

/-- The nearest first, and those of one distance by name. -/
def ordered {α : Type} (name : α → String) (l : List (Affected α)) : List (Affected α) :=
  l.mergeSort fun a b => a.distance < b.distance || a.distance == b.distance && name a.node ≤ name b.node

def fileLines (byId : ById) (all : Bool) (l : List (Affected FileRef)) (ss : List ImportStep) :
    List String :=
  let own := if all then outOf (FileRef.show ∘ userOf byId) ss else {}
  (ordered FileRef.show l).flatMap fun m =>
    let how := if m.distance == 1 && m.supports.length == 1 then "imports it"
      else (if m.distance == 1 then "imports it, " else "") ++ "by " ++ count m.supports.length "import" "imports"
    s!"  {m.distance} {FileRef.show m.node} {how}{if m.status == .confirmed then ", confirmed" else ""}" ::
      if all then supportLines byId (own.getD (FileRef.show m.node) []) m.supports else []

def repoLines (byId : ById) (all : Bool) (l : List (Affected String)) (ss : List ImportStep) : List String :=
  let own := if all then outOf (fun s => (userOf byId s).repo) ss else {}
  (ordered id l).flatMap fun m =>
    s!"  {m.distance} {m.node} by {count m.supports.length "import" "imports"}\
      {if m.status == .confirmed then ", confirmed" else ""}" ::
      if all then supportLines byId (own.getD m.node []) m.supports else []

/-- A route from the positions of its steps. -/
def routeSteps (ss : Array ImportStep) (w : List Nat) : List ImportStep := w.filterMap (ss[·]?)

def routeLines (byId : ById) (w : List ImportStep) (n : Nat) : List String :=
  let sure := w.all (stepStatus · == .confirmed)
  s!"  Route {n}, {if sure then "confirmed" else "inferred"}" :: w.map fun s =>
    s!"    {FileRef.show (userOf byId s)} {((byId[s.imp]?).map written).getD s!"import {s.imp}"}"

def importOf (byId : ById) (i : Nat) : String :=
  match byId[i]? with
  | some p => s!"{p.repo}/{p.path} {written p}"
  | none => s!"import {i}"

def pathLines (byId : ById) (all : Bool) (a b : FileRef) (steps : Option Nat) (n : Nat)
    (listed : Option Query.RouteList) (sole : List Nat) (between : List ImportStep) : List String :=
  let imports := (between.map (·.imp)).dedup
  let ends := s!"from {FileRef.show a} to {FileRef.show b}"
  if between.isEmpty then [s!"no route {ends}."] else
  let head := match listed with
    | none => [s!"more than {Modules.routeLimit} routes of at most {n} steps {ends}, so none is listed. " ++
        "Ask for fewer with --steps."]
    | some l =>
      let ss := between.toArray
      let routes := l.routes.map (routeSteps ss)
      let sure := routes.countP (·.all (stepStatus · == .confirmed))
      let k := l.routes.length
      [(if steps.isNone then s!"{count k "shortest route" "shortest routes"} of " else s!"{count k "route" "routes"} of at most ") ++
        s!"{count n "step" "steps"} {ends}, {confirmedOf sure}." ++
        if l.longer then " There are longer ones, for a higher --steps." else " There is no longer one."] ++
      routes.zipIdx.flatMap fun (w, i) => routeLines byId w (i + 1)
  head ++
    (if sole.isEmpty then ["  No import is on every known route."] else
      "  On every known route:" :: sole.map fun i => s!"    {importOf byId i}") ++
    [s!"  In all, {count imports.length "import leads" "imports lead"} from the one file towards the other."] ++
    if all then between.map fun s => s!"    {FileRef.show (userOf byId s)} {stepText byId s}" else []

/-- The lines of one context. The first says how much there is to inspect. -/
def answerLines (byId : ById) (all : Bool) (q : Query.Query) (x : ImportAnswer) : List String :=
  let head (t : String) := s!"{x.context}: {t}"
  match q, x.found with
  | _, .unknown what =>
    [head s!"unknown. This context builds no file for {", ".intercalate what}."]
  | .impact (.file f) _, .files l =>
    (if l.isEmpty then head s!"no import in this build leads to {FileRef.show f}."
      else head s!"{count l.length "module" "modules"} to inspect, {confirmedOf (l.countP (·.status == .confirmed))}. \
        This does not say that one breaks.") ::
      fileLines byId all l x.steps ++ coverageLines byId all x
  | .impact (.repository r) _, .repositories l =>
    (if l.isEmpty then head s!"no import in this build leads to {r}."
      else head s!"{count l.length "repository" "repositories"} to inspect, \
        {confirmedOf (l.countP (·.status == .confirmed))}. Each hop stands alone, so no single route has to join them.") ::
      repoLines byId all l x.steps ++ coverageLines byId all x
  | .path a b steps _, .routes n listed sole =>
    match pathLines byId all a b steps n listed sole x.steps with
    | [] => []
    | h :: t => head h :: t ++ coverageLines byId all x
  | _, _ => []

def subjects : Query.Query → String
  | .impact (.file x) _ => s!"the file {FileRef.show x}"
  | .impact (.repository r) _ => s!"a file of the repository {r}"
  | .path a b _ _ => s!"both the file {FileRef.show a} and the file {FileRef.show b}"
  | _ => "it"

/-- The whole text of an answer. `byId` is the evidence of its result. -/
def lines (byId : ById) (all : Bool) (q : Query.Query) (x : Imports) : List String :=
  if x.answers.isEmpty then
    [s!"Unknown: no build of this snapshot holds {subjects q}. " ++
      if x.contexts.isEmpty then "It has no Lean build."
      else s!"Its builds are {", ".intercalate x.contexts}."]
  else x.answers.flatMap (answerLines byId all q)

/-! ## The arguments -/

/-- `repository/path`, or the name of a repository. An option is neither. -/
def subject (s : String) : Option Subject :=
  if s.startsWith "--" then none else
  match s.splitOn "/" with
  | [r] => if r.isEmpty then none else some (.repository r)
  | r :: p => if (r :: p).any (·.isEmpty) then none else some (.file ⟨r, "/".intercalate p⟩)
  | [] => none

def fileArg (s : String) : Option FileRef :=
  match subject s with
  | some (.file x) => some x
  | _ => none

end MitosRun.Impact
