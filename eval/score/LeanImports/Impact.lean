module

public import LeanImports
public import MitosRun.ImpactAnswer
public import MitosRun.ImpactText
public import MitosRun.Pipeline

public section

/-!
`lean-imports impact` compares `mitos impact` and `mitos path` with the hand labels of
`eval/oracle/leanimpact/` (#1419), as `core/Mitos/Core/Spec/Modules.lean` maps their words.

Each view of a fixture becomes a snapshot of its own, written and read back as a scan's is, and
`MitosRun.Impact.replies` answers it, as it does for the commands. The files, the folders of
`contexts.tsv`, the packages, the places of the imports, the views and the questions come from the fixture.
`targets.tsv` and the flags of `imports.tsv` are not read: `lean-imports admitted` compares such labels.
The rest of its tables is only compared.

A gap that the labels do not name is listed, and allowed only for a reason that the spec gives. Every
other difference from a column of the labels fails, but for the order of the rows. This is glue apart from `LeanImports.diff`.
-/

namespace LeanImports.Impact

open Mitos (Snapshot)
open Mitos.LeanProvider MitosRun MitosRun.LeanPilot MitosTable
open Mitos.Modules (Step Gap)

def headerOf : String → String
  | "contexts" => "# context\trepository\tdir\tsteps"
  | "packages" => "# context\tpackage\trepository\tdir\tinventory"
  | "views" => "# context\tview\twithdraw\tunpinned"
  | "coverage" => "# context\tview\tcoverage\tgaps"
  | "imports" => "# id\trepository\tpath\tflags\tname"
  | "steps" => "# context\timport\trepository\tpath\tunique"
  | "outcomes" => "# context\tview\tquestion\tof\tfrom\tfound"
  | "impact" => "# context\tview\tof\trepository\tpath\tmodule\tsteps\tsupports\tsure"
  | "paths" => "# context\tview\tof\tfrom\timports"
  | "bounds" => "# context\tview\tof\tfrom\tbound\tlisted\tmore"
  | "repositories" => "# context\tview\trepository\taffected"
  | _ => ""

def rows (dir : System.FilePath) (name : String) : IO (List (List String)) := do
  let head := headerOf name
  match table head (splitStr '\t' head).length (← IO.FS.readFile (dir / s!"{name}.tsv")) with
  | .ok rs => return rs
  | .error e => throw <| .userError s!"{dir}/{name}.tsv: {e}"

def cells (s : String) : List String := if s == "-" then [] else splitStr ',' s

def line (r : List String) : String := "\t".intercalate r

def yes (b : Bool) : String := if b then "yes" else "no"

def orThrow {α : Type} (what : String) : Option α → IO α
  | some a => pure a
  | none => throw <| .userError what

/-! ## The fixture and its views -/

structure Labels where
  fixture  : Fixture
  packages : List (List String)
  /-- An import's id, its file and the `byte:text` of its name. -/
  imports  : List (String × Loc × String)
  tables   : List (String × List (List String))

def Labels.table (l : Labels) (name : String) : List (List String) := (l.tables.lookup name).getD []

def load (dir : System.FilePath) : IO Labels := do
  let packages ← rows dir "packages"
  let pins ← LeanImports.rows dir "pins"
  let files ← match pins with
    | some ps => pure (ps.map fun r => locOf r[0]! r[3]!)
    | none => diskFiles (dir / "repos")
  let checkouts := match pins with
    | some ps => (ps.map fun r => (⟨r[0]!, some r[1]!, some r[2]!⟩ : Checkout)).dedup
    | none => (files.map (·.repo)).dedup.map ({ name := · })
  let questions := (← rows dir "contexts").map fun r =>
    { context := r[0]!, dir := locOf r[1]! r[2]!, asks := []
      complete := !packages.any fun p => p[0]! == r[0]! && p[4]! == "part" : Question }
  let imports := (← rows dir "imports").map fun r => (r[0]!, locOf r[1]! r[2]!, r[4]!)
  let names := ["contexts", "views", "coverage", "steps", "outcomes", "impact", "paths", "bounds", "repositories"]
  return { fixture := { dir, checkouts, files, questions }, packages, imports
           tables := ← names.mapM fun n => return (n, ← rows dir n) }

structure View where
  context  : String
  name     : String
  withdraw : List String
  /-- The files, and the repositories, that are not pinned. -/
  files    : List Loc
  repos    : List String

def viewOf (r : List String) : View :=
  let (files, repos) := (cells r[3]!).partition (·.contains '/')
  { context := r[0]!, name := r[1]!, withdraw := cells r[2]!, files := files.filterMap locOfText, repos }

def View.gone (v : View) (l : Loc) : Bool := v.files.contains l || v.repos.contains l.repo

/-- An import of a snapshot by its file and the byte and text of its name. -/
def placeOf (f : Loc) (o : Mitos.Observation) : Option (Loc × String) :=
  if o.type == "lean.import" then (o.field? "name").map fun x => (f, s!"{x.span.start}:{x.text}") else none

/-- The snapshot without the imports that `drop` takes and without what the view does not pin. -/
def View.apply (v : View) (built : List Built) (drop : Loc × String → Bool) (s : Snapshot) : Snapshot :=
  let kept := s.files.filter fun f => !v.gone (locOf f.repo f.path)
  let (files, _) := kept.foldl (init := (#[], 0)) fun (out, next) f =>
    match f.outcome with
    | .read role blob es =>
      let es := es.filter fun e => !(placeOf (locOf f.repo f.path) e.obs).any drop
      let es := es.zipIdx.map fun (e, i) => { e with id := next + i }
      (out.push { f with outcome := .read role blob es }, next + es.length)
    | _ => (out.push f, next)
  let builds := s.builds.map fun b =>
    let dirs := ((built.find? (·.name == b.context.name)).map (·.packages)).getD []
    let packages := (b.context.packages.zip dirs).map fun (p, e) =>
      if e.dir.any fun d => v.repos.contains d.repo then { p with mapping := .unexamined, targets := [], requires := [] }
      else p
    { b with context := { b.context with packages, files := b.context.files.filter (!v.gone ·) } }
  { s with files := files.toList, builds, repos := s.repos.filter (!v.repos.contains ·.name) }

/-- What a scan would write and a command would read. -/
def saved (s : Snapshot) : IO Snapshot := do
  let bytes ← orThrow "the fixture gives no snapshot that its reader accepts" (encode s)
  match readSnapshot bytes with
  | .ok s => return s
  | .error e => throw <| .userError e

/-! ## Answers in the form of the labels -/

/-- What is wrong with the gaps of a reply by the definition of the spec: one that is none, one that is
left out, or a repeated one. -/
def untrue (s : Snapshot) (r : MitosRun.Impact.Reply) : List String :=
  let gaps := r.coverage.gaps
  let spec := Mitos.Modules.gapsOf (contexts s) s.scan (Mitos.Modules.leanFiles s) r.context
  (gaps.filter (!spec.contains ·)).map (s!"not a gap: {reprStr ·}") ++
    (spec.filter (!gaps.contains ·)).map (s!"left out: {reprStr ·}") ++
    if gaps.Nodup then [] else ["a gap is repeated"]

/-- The one reply of a context. One of another context, or whose gaps are not those of the spec, ends the
comparison. -/
def ask (s : Snapshot) (context : String) (q : MitosRun.Impact.Request) : IO MitosRun.Impact.Reply := do
  match MitosRun.Impact.replies s q (some context) with
  | .ok [r] =>
    unless r.context.name == context && (contexts s).contains r.context do
      throw <| .userError s!"{context}: a reply of {r.context.name}"
    let fits := match q, r.found with
      | _, .unknown what => what == MitosRun.Impact.unknown r.context q
      | .file _, .file _ | .repo _, .repo _ | .path .., .path .. => true
      | _, _ => false
    unless fits do throw <| .userError s!"{context}: a reply to another question"
    let bad := untrue s r
    unless bad.isEmpty do
      throw <| .userError s!"{context}: {bad.length} wrong gaps: {"; ".intercalate (bad.take 5)}"
    return r
  | .ok _ => throw <| .userError s!"{context}: not one reply"
  | .error e => throw <| .userError e.message

/-- The labels' ids of the imports, or the place of one where the labels name no such import. -/
def Labels.idsOf (l : Labels) (s : Snapshot) : Std.HashMap Nat String :=
  .ofList (s.scan.placed.filterMap fun p =>
    let f := Mitos.Rules.LeanImport.fileOf p
    (placeOf f p.obs).map fun k =>
      (p.id, ((l.imports.find? fun i => (i.2.1, i.2.2) == k).map (·.1)).getD s!"unlabelled {Loc.show f} {k.2}"))

def idIn (ids : Std.HashMap Nat String) (i : Nat) : String := (ids[i]?).getD s!"unknown {i}"

def found (r : MitosRun.Impact.Reply) (n : Nat) : String :=
  match r.found with
  | .unknown _ => "unknown"
  | _ => if n == 0 then "none" else "yes"

def moduleOf (c : Context) (f : Loc) : String :=
  ((c.targets.findSome? (·.moduleOf f)).map (".".intercalate ·)).getD "?"

/-- What the labels say of the gaps of an answer, and the gaps that they do not name, each with the
reason that allows it. -/
structure GapRows where
  named   : List String
  allowed : List String
  wrong   : List String

/-- `part` and `unexamined` say why a context is open. One label can stand for several texts of
`Gap.context`, and each text needs one. -/
def openRows (labels : List String) (whys : List String) : GapRows :=
  let package (kind : String) := labels.filterMap fun g =>
    if g.startsWith (kind ++ ":") then some (g, String.ofList (g.toList.drop (kind.length + 1))) else none
  let unexamined := package "unexamined"
  let part := package "part"
  let targets (p : String) := s!"targets not all known: {p}"
  let named := (unexamined.filter fun g => whys.contains (targets g.2)) ++
    part.filter fun _ => whys.contains "not every file is known"
  let lake := "the packages are not those that Lake loads"
  { named := named.map (·.1)
    allowed := if whys.contains lake then (unexamined ++ part).take 1 |>.map fun g => s!"{lake}, beside {g.1}" else []
    wrong := whys.filter fun w =>
      !((unexamined ++ part).any fun g => w == targets g.2) &&
        !(w == "not every file is known" && !part.isEmpty) &&
        !(w == lake && !(unexamined ++ part).isEmpty) }

def Labels.gapRows (l : Labels) (v : View) (s : Snapshot) (r : MitosRun.Impact.Reply) (labels : List String) :
    GapRows :=
  let id := idIn (l.idsOf s)
  let c := r.context
  let pinnedRepo (repo : String) : Bool := !v.repos.contains repo &&
    l.packages.any fun p => p[0]! == v.context && p[2]! == repo && p[4]! != "none"
  let opened := openRows labels (r.coverage.gaps.filterMap fun | .context w => some w | _ => none)
  let missing : Reason → Option Loc
    | .noFile f | .notPinned f => some f
    | _ => none
  let start : GapRows := { opened with
    named := opened.named ++ v.files.map (s!"unpinned:{Loc.show ·}") }
  r.coverage.gaps.foldl (init := start)
    fun out g =>
      match g with
      | .context _ => out
      | .unread f => { out with named := out.named ++ [s!"unreadable:{Loc.show f}"] }
      | .unresolved i why =>
        let row := s!"no-provider:{id i}"
        if !c.closed then { out with allowed := out.allowed ++ [s!"{row}, in an open context"] }
        else if (missing why).any v.gone then { out with allowed := out.allowed ++ [s!"{row}, of a file that is not pinned"] }
        else { out with named := out.named ++ [row] }
      | .outside f =>
        let row := s!"outside:{Loc.show f}"
        if pinnedRepo f.repo then { out with named := out.named ++ [row] }
        else { out with allowed := out.allowed ++ [s!"{row}, of a repository with no pinned package here"] }
      | .unlisted repo => { out with wrong := out.wrong ++ [s!"unlisted:{repo}"] }

/-- The rows of one table for one view, labelled and derived. -/
structure Compared where
  table    : String
  labelled : List String
  derived  : List String

/-- Everything of one view. The last list holds the gaps that no label names and the spec allows. -/
def Labels.compare (l : Labels) (built : List Built) (base : Snapshot) (v : View) :
    IO (List Compared × List String) := do
  let mine (t : String) := (l.table t).filter fun r => r[0]! == v.context && r[1]! == v.name
  let withdrawn := l.imports.filter (v.withdraw.contains ·.1)
  let drop (k : Loc × String) : Bool := withdrawn.any fun i => (i.2.1, i.2.2) == k
  let s ← saved (v.apply built drop base)
  let id := idIn (l.idsOf s)
  let labelledSteps := (l.table "steps").filter (·[0]! == v.context)
  let whole := (l.table "contexts").any fun r => r[0]! == v.context && r[3]! == "all"
  let mut out : List Compared := []
  let step (id : String) (user file : Loc) (sure : Bool) := line [id, Loc.show user, Loc.show file, yes sure]
  -- The labelled steps that the view leaves. No step is sure where a package's repository is not pinned.
  let pinned := !l.packages.any fun p => p[0]! == v.context && v.repos.contains p[2]!
  let left := labelledSteps.filterMap fun r => do
    let i ← l.imports.find? (·.1 == r[1]!)
    let file := locOf r[2]! r[3]!
    if v.withdraw.contains i.1 || v.gone i.2.1 || v.gone file then none
    else some (step i.1 i.2.1 file (r[4]! == "yes" && pinned))
  -- Each reply has these steps, and no other one is confirmed in a context that is open.
  let asked (s : Snapshot) (q : MitosRun.Impact.Request) : IO MitosRun.Impact.Reply := do
    let r ← ask s v.context q
    let id := idIn (l.idsOf s)
    let (mine, others) := r.steps.partition fun t => whole || labelledSteps.any (·[1]! == id t.imp)
    let d := diff left (mine.map fun t => step (id t.imp) t.user t.file (t.status == .confirmed))
    let bad := d.missed.map ("missed " ++ ·) ++ d.extra.map ("extra " ++ ·) ++
      if mine.length != left.length then ["not each step once"] else [] ++
      if !r.context.closed && others.any (·.status == .confirmed) then ["a confirmed step in an open context"] else []
    unless bad.isEmpty do
      throw <| .userError s!"{v.context}/{v.name}: wrong steps: {"; ".intercalate (bad.take 5)}"
    return r
  let questions := mine "outcomes"
  for q in questions do
    let key := [v.context, v.name] ++ q.extract 2 5
    let of := q[3]!
    match q[2]! with
    | "impact" =>
      let x ← orThrow of (locOfText of)
      let r ← asked s (.file x)
      let ls := match r.found with | .file ls => ls | _ => []
      out := out ++ [
        ⟨"outcomes", [line q], [line (key ++ [found r ls.length])]⟩,
        ⟨"impact", ((mine "impact").filter (·[2]! == of)).map line, ls.map fun m =>
          line [v.context, v.name, of, m.node.repo, "/".intercalate m.node.path, moduleOf r.context m.node,
            toString m.distance, ",".intercalate ((m.supports.mergeSort (· ≤ ·)).map id),
            yes (m.status == .confirmed)]⟩]
    | "paths" =>
      let b ← orThrow of (locOfText of)
      let a ← orThrow q[4]! (locOfText q[4]!)
      let ids (w : List (Step Loc)) := ",".intercalate (w.map fun t => id t.imp)
      let labelled := (mine "paths").filter fun p => p[2]! == of && p[3]! == q[4]!
      let all := labelled.map (cells ·[4]!)
      let outcome (r : MitosRun.Impact.Reply) (n : Nat) : Compared :=
        ⟨"outcomes", [line q], [line (key ++ [found r n])]⟩
      -- The routes up to a bound, each a route of the steps of the reply.
      let ways (steps : Option Nat) : IO (MitosRun.Impact.Reply × Nat × Mitos.Modules.Listed Loc) := do
        let r ← asked s (.path a b steps)
        match r.found with
        | .path n x =>
          let ls ← orThrow "too many routes" x.listed
          unless ls.routes.all fun w => decide (Mitos.Modules.IsRoute r.steps a b w) do
            throw <| .userError s!"{v.context}/{v.name}: not a route from {q[4]!} to {of}"
          return (r, n, ls)
        | _ => return (r, steps.getD 0, ⟨[], false⟩)
      -- What the labelled routes say of those of at most `n` steps.
      let upTo (n : Nat) := [s!"bound: {n}", s!"longer: {yes (all.any (·.length > n))}"] ++
        (all.filter (·.length ≤ n)).map (",".intercalate ·)
      let told (n : Nat) (ls : Mitos.Modules.Listed Loc) :=
        [s!"bound: {n}", s!"longer: {yes ls.longer}"] ++ ls.routes.map ids
      let (r, n, ls) ← ways (some l.fixture.files.length)
      out := out ++ [outcome r ls.routes.length,
        ⟨"paths", labelled.map line, ls.routes.map fun w => line [v.context, v.name, of, q[4]!, ids w]⟩]
      if ls.longer || n != l.fixture.files.length then
        throw <| .userError s!"{of}: a route is longer than the number of files"
      -- Without `--steps` the bound is the length of the shortest route.
      let (r, n, ls) ← ways none
      out := out ++ [outcome r ls.routes.length,
        ⟨"shortest", upTo (((all.map (·.length)).min?).getD 0), told n ls⟩]
      for w in mine "bounds" do
        unless w[2]! == of && w[3]! == q[4]! do continue
        let (r, n, ls) ← ways (some (← orThrow "bad bound" w[4]!.toNat?))
        out := out ++ [outcome r all.length,
          ⟨"bounds", line w :: upTo (w[4]!.toNat?.getD 0),
            line (w.take 5 ++ [toString ls.routes.length, yes ls.longer]) :: told n ls⟩]
    | "repositories" =>
      -- A context that labels only some of its steps is compared on those alone.
      let known := l.imports.filter fun i => labelledSteps.any (·[1]! == i.1)
      let s ← if whole then pure s else
        saved (v.apply built (fun k => drop k || !known.any fun i => (i.2.1, i.2.2) == k) base)
      let r ← asked s (.repo of)
      let ls := match r.found with | .repo ls => ls | _ => []
      out := out ++ [
        ⟨"outcomes", [line q], [line (key ++ [found r ls.length])]⟩,
        ⟨"repositories", ((mine "repositories").filter (·[2]! == of)).map line,
          ls.map fun m => line [v.context, v.name, of, m.node]⟩]
    | other => throw <| .userError s!"no question {other}"
  -- Every gap counts for every question, so one answer gives those of the view.
  let some q := questions.head? | throw <| .userError s!"{v.context}/{v.name}: no question"
  let subject ← orThrow q[3]! (MitosRun.Impact.subject q[3]!)
  let r ← asked s (← orThrow q[3]! ((MitosRun.Impact.question (.impact subject none)).map (·.1)))
  if v.name == "base" then
    let steps := r.steps.map fun t => (id t.imp, t)
    let kept := if whole then steps else steps.filter fun t => labelledSteps.any (·[1]! == t.1)
    out := out ++ [⟨"steps", labelledSteps.map line, kept.map fun (i, t) =>
      line [v.context, i, t.file.repo, "/".intercalate t.file.path, yes (t.status == .confirmed)]⟩]
  let coverage := mine "coverage"
  let g := l.gapRows v s r (coverage.flatMap fun c => cells c[3]!)
  -- An import can have several reasons, and the labels name it once.
  let named := g.named.dedup ++ g.wrong.map (s!"unexplained {·}")
  let row (x : String) := line [v.context, v.name, x]
  out := out ++ [⟨"coverage", coverage.flatMap fun c => (c[2]! :: cells c[3]!).map row,
    ((if named.isEmpty then "complete" else "partial") :: named).map row⟩]
  return (out, g.allowed.dedup.map (s!"{v.context}/{v.name}: {·}"))

/-! ## The report -/

/-- Rows that say `confirmed` where the labels do not. The last cell of these tables is `sure` or `unique`. -/
def falseConfirmed (c : Compared) : List String :=
  if ["impact", "steps"].contains c.table then
    c.derived.filter fun r => r.endsWith "\tyes" && !c.labelled.contains r
  else []

def tableNames : List String :=
  ["outcomes", "steps", "impact", "paths", "shortest", "bounds", "repositories", "coverage"]

/-- Compare every view of a fixture and print what differs. A row counts as often as it stands in a list. -/
def compareFixture (dir : System.FilePath) : IO Bool := do
  let l ← load dir
  let built := (← l.fixture.run).built
  let base ← l.fixture.snapshot built
  let views := (l.table "views").map viewOf
  let mut all : List Compared := []
  let mut allowed := []
  for v in views do
    let (cs, more) ← l.compare built base v
    all := all ++ cs
    allowed := allowed ++ more
  IO.println s!"### {dir}, impact and paths in {views.length} views\n"
  IO.println "| Table | Labelled | Matched | Missed | Extra |\n|---|---|---|---|---|"
  let mut same := true
  let mut lines := []
  for name in tableNames do
    let ds := (all.filter (·.table == name)).map fun c => (c, diff c.labelled c.derived)
    let sum (f : Compared × Diff → Nat) := (ds.map f).sum
    IO.println s!"| {name} | {sum (·.1.labelled.length)} | {sum (·.2.matched.length)} | {sum (·.2.missed.length)} | {sum (·.2.extra.length)} |"
    for (c, d) in ds do
      unless d.missed.isEmpty && d.extra.isEmpty && c.labelled.length == c.derived.length do same := false
      lines := lines ++ d.missed.map (s!"missed {name}: {·}") ++ d.extra.map (s!"extra {name}: {·}")
      if d.missed.isEmpty && d.extra.isEmpty && c.labelled.length != c.derived.length then
        lines := lines ++ [s!"repeated {name}: {c.derived.length} rows for {c.labelled.length} labels"]
  -- A label that no view compares would be lost in silence.
  for name in ["outcomes", "steps", "impact", "paths", "bounds", "repositories"] do
    let seen := (all.filter (·.table == name)).flatMap (·.labelled)
    for r in l.table name do
      unless seen.contains (line r) do
        same := false
        lines := lines ++ [s!"not compared {name}: {line r}"]
  for r in l.table "coverage" do
    unless views.any fun v => v.context == r[0]! && v.name == r[1]! do
      same := false
      lines := lines ++ [s!"not compared coverage: {line r}"]
  let wrong := all.flatMap falseConfirmed
  IO.println s!"\nFalse confirmed: {wrong.length}. Gaps that the labels do not name, each for a reason that the spec allows: {allowed.length}.\n"
  for x in lines ++ wrong.map (s!"false confirmed: {·}") ++ allowed.map (s!"allowed gap: {·}") do IO.println s!"- {x}"
  return same && wrong.isEmpty

end LeanImports.Impact
