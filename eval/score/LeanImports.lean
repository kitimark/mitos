module

public import MitosRun.LeanPilot.Header
public import MitosRun.LeanPilot.Lakefile
public import MitosRun.LeanPilot.Role
public import MitosRun.View
public import Models.LeanFiles
public import Plugins.LeanImport

public section

/-!
`lean-imports` runs the Lean import reader and the Lake provider rule of #1390 on a fixture of
`eval/oracle/leanimport/`.

* `compare` sets every row that they derive against the hand labels, and counts matched, missed and
  extra rows and false unique answers. Exit 0 means that all agree, 1 that a row differs and 2 that
  a fixture does not read. A difference is reported as an issue, and the labels are not edited here
  (`eval/oracle/leanimport/README.md`, Authorship).
* `admitted` sets the admitted relation against the same labels: the `LeanImport` plugin reads each
  file, the model's policy gives its role, and the answers are those that `mitos` gives from a
  snapshot (`MitosRun.leanView`), by the proved resolver over `Mitos.Rules.LeanImport.table`. The
  contexts are the pilot's, as `compare` derives them, and not a scan's.
* `show` prints what a maintainer can check about the imports of one file: the bytes, the build
  contexts, the candidate providers and the evidence that is missing.
* `differential` needs no fixture. It compares the scan's `LeanImport` plugin with the pilot's reader
  and with the parsers of Lean and Lake on the generated headers of the runner's `LeanHeader` suite
  (`LeanImports.Differential`).

The questions come from the fixture: its files, the folders of `contexts.tsv` and the files that
each context is asked about. Every other table is read only by `compare`.
-/

namespace LeanImports

open Mitos.LeanProvider MitosRun.LeanPilot MitosTable

/-! ## Reading a fixture -/

def Loc.show (l : Loc) : String := "/".intercalate (l.repo :: l.path)

def locOf (repo path : String) : Loc := ⟨repo, (splitStr '/' path).filter (· != ".")⟩

/-- `repo/path` as one text. -/
def locOfText (s : String) : Option Loc :=
  match splitStr '/' s with
  | r :: p => some ⟨r, p⟩
  | [] => none

def headerOf (name : String) : String := match name with
  | "contexts" => "# context\trepository\tdir\tinventory\tasks"
  | "pins" => "# repository\turl\tcommit\tpath\tblob\tlicence (SPDX)"
  | "files" => "# repository\tpath\trole\tstate\tmodule\tprelude\timplicit\tend"
  | "imports" => "# id\trepository\tpath\tpublic\tmeta\timport\tall\tname\tmodule"
  | "targets" => "# id\trepository\tconfig\tkind\tname\tsrcDir\troots\tglobs"
  | "packages" => "# context\tpackage\trepository\tdir\tconfig\tmapping"
  | "modules" => "# context\ttarget\trepository\tpath\tmodule"
  | "answers" => "# context\timport\ttarget\trepository\tpath"
  | "outcomes" => "# context\timport\toutcome\tunique\treasons"
  | _ => ""

/-- The rows of `<name>.tsv`, or `none` when the fixture has no such table. -/
def rows (dir : System.FilePath) (name : String) : IO (Option (List (List String))) := do
  let file := dir / s!"{name}.tsv"
  unless ← file.pathExists do return none
  let head := headerOf name
  match table head (splitStr '\t' head).length (← IO.FS.readFile file) with
  | .ok rs => return some rs
  | .error e => throw <| .userError s!"{file}: {e}"

/-- One build context of `contexts.tsv`, and the files that it is asked about. -/
structure Question where
  context : String
  dir : Loc
  complete : Bool
  asks : List Loc

structure Fixture where
  dir : System.FilePath
  checkouts : List Checkout
  files : List Loc
  questions : List Question

def Fixture.onDisk (f : Fixture) (l : Loc) : IO System.FilePath := do
  let p := l.path.foldl (· / ·) (f.dir / "repos" / l.repo)
  let stored := System.FilePath.mk (p.toString ++ ".fixture")
  return if ← p.pathExists then p else stored

def refuseLink (p : System.FilePath) : IO Unit := do
  if (← p.symlinkMetadata).type == .symlink then throw <| .userError s!"{p} is a link"

/-- A repository of a fixture without pins is every file under its folder. A Lake file is stored as
`<name>.fixture` there. -/
def diskFiles (root : System.FilePath) : IO (List Loc) := do
  let mut out := []
  for repo in ← root.readDir do
    refuseLink repo.path
    for p in ← repo.path.walkDir do
      refuseLink p
      if ← p.isDir then continue
      let rel := (p.toString.toList.drop (repo.path.toString.length + 1))
      out := locOf repo.fileName (dropSuffix ".fixture" (String.ofList rel)) :: out
  return out.mergeSort (Loc.show · ≤ Loc.show ·)

def Fixture.load (dir : System.FilePath) : IO Fixture := do
  let (checkouts, files) ← match ← rows dir "pins" with
    | some pins =>
      let cs := (pins.map fun r => (⟨r[0]!, some r[1]!, some r[2]!⟩ : Checkout)).dedup
      pure (cs, pins.map fun r => locOf r[0]! r[3]!)
    | none =>
      let files ← diskFiles (dir / "repos")
      pure ((files.map (·.repo)).dedup.map ({ name := · }), files)
  let questions ← ((← rows dir "contexts").getD []).mapM fun r => do
    let some asks := (splitStr ',' r[4]!).mapM locOfText | throw <| .userError "bad asks"
    return { context := r[0]!, dir := locOf r[1]! r[2]!, complete := r[3]! == "complete", asks }
  let f : Fixture := { dir, checkouts, files, questions }
  for l in files do
    unless ← (← f.onDisk l).pathExists do
      throw <| .userError s!"{Loc.show l} is missing; fetch the pins first (eval/oracle/trace/fetch-pins.sh)"
  return f

/-! ## Running the reader and the rule -/

/-- The declarations that a person read in a `lakefile.lean`, by the file's Git blob. Each is shown
to stand in that file: its name is at the given byte. -/
def reviewedFile : System.FilePath := "eval/score/lean-imports-reviewed.tsv"

def reviewed (package : String) (dir : Loc) (text : String) : IO (List Declared) := do
  let git ← IO.Process.output { cmd := "git", args := #["hash-object", "--no-filters", "--stdin"] } (some text)
  unless git.exitCode == 0 do throw <| .userError s!"git hash-object: {git.stderr}"
  let blob := git.stdout.trimAscii.toString
  match table "# blob\tkind\tbyte\tname" 4 (← IO.FS.readFile reviewedFile) with
  | .error e => throw <| .userError s!"{reviewedFile}: {e}"
  | .ok rs => (rs.filter (·[0]! == blob)).mapM fun r => do
    let some at_ := r[2]!.toNat? | throw <| .userError s!"{reviewedFile}: bad byte"
    let name := r[3]!
    unless (⟨at_, name.utf8ByteSize⟩ : Mitos.Span).text text.toList == some name.toList && r[1]! == "lib" do
      throw <| .userError s!"{reviewedFile}: {name} is not at byte {at_}"
    return { target := ⟨package, name, dir, .lib [[name]] [.one [name]]⟩, name := some ⟨at_, name⟩ }

/-- One Lean file: its role and its header. -/
structure Read where
  loc : Loc
  role : FileRole
  header : Except Problem Header

structure Asked where
  file : Loc
  index : Nat
  written : Import
  answer : Answer

structure Built where
  name : String
  context : Context
  packages : List Examined
  asked : List Asked

structure Result where
  reads : List Read
  built : List Built
  /-- The imports of files that no context builds. -/
  orphans : List Asked

def isLeanSource (l : Loc) : Bool :=
  match l.path.getLast? with
  | some f => ".lean".toList.isSuffixOf f.toList && f != "lakefile.lean"
  | none => false

def importsOf (reads : List Read) (l : Loc) : List (Nat × Import) :=
  match reads.find? (·.loc == l) with
  | some { header := .ok h, .. } => h.imports.zipIdx.map fun (i, n) => (n + 1, i)
  | _ => []

def Fixture.run (f : Fixture) : IO Result := do
  let reads ← (f.files.filter isLeanSource).mapM fun loc => do
    let bytes ← IO.FS.readBinFile (← f.onDisk loc)
    let text := ((String.fromUTF8? bytes).getD "").toList
    return { loc, role := fileRole loc.path text, header := readHeader bytes : Read }
  let built ← f.questions.mapM fun q => do
    let inputs : Inputs := { checkouts := f.checkouts, files := f.files, complete := q.complete, reviewed,
                             read := fun l => do IO.FS.readFile (← f.onDisk l) }
    let (context, packages) ← inputs.context q.context q.dir
    let asked := q.asks.flatMap fun file => (importsOf reads file).map fun (index, written) =>
      { file, index, written, answer := context.answer written.module : Asked }
    return { name := q.context, context, packages, asked : Built }
  let mapped := built.flatMap fun b => b.context.providers.map (·.2.1)
  let orphans := if f.questions.isEmpty then [] else
    (reads.filter fun r => !mapped.contains r.loc).flatMap fun r =>
      (importsOf reads r.loc).map fun (index, written) =>
        { file := r.loc, index, written, answer := noContextAnswer written.module : Asked }
  return { reads, built, orphans }

/-! ## Rows -/

def orDash (s : String) : String := if s.isEmpty then "-" else s

def Token.show (t : Token) : String := s!"{t.start}:{String.ofList t.text}"

def tokenCell (t? : Option Token) : String := (t?.map Token.show).getD "-"

def writtenCell (w? : Option Written) : String := (w?.map fun w => s!"{w.start}:{w.text}").getD "-"

def moduleCell (m : Module) : String := "|".intercalate m

def Implicit.show (i : Implicit) : String := (if i.isMeta then "meta " else "") ++ moduleCell i.module

def reasonCell : Reason → String
  | .notPinned f => s!"not-pinned:{Loc.show f}"
  | .noFile f => s!"no-file:{Loc.show f}"
  | .noTarget => "no-target"
  | .executableRoot p t => s!"executable-root:{p}/exe:{t}"
  | .toolchain => "toolchain"
  | .unsupportedPart => "unsupported-component"
  | .noContext => "no-context"

def outcomeCell : Outcome → String
  | .one => "one"
  | .conflict => "conflict"
  | .unresolved => "unresolved"

def mappingCell : Mapping → String
  | .toml => "toml"
  | .code => "code"
  | .unexamined => "unexamined"

def targetKey (t : Target) : String := s!"{t.package}/{if t.isLib then "lib" else "exe"}:{t.name}"

def pathCell (p : List String) : String := if p.isEmpty then "." else "/".intercalate p

def sorted (xs : List String) : List String := xs.mergeSort (· ≤ ·)

/-- An import is named by its file and its place in the file, so ids do not have to agree. -/
def importKey (l : Loc) (index : Nat) : String := s!"{Loc.show l}#{index}"

/-- The derived rows of each table, each as one text. -/
def Result.rows (r : Result) : List (String × List String) :=
  let line := "\t".intercalate
  let files := r.reads.map fun x =>
    let start := [x.loc.repo, "/".intercalate x.loc.path, x.role.label]
    match x.header with
    | .error e => line (start ++ [e.kind.label, "-", "-", "-", toString e.at_])
    | .ok h => line (start ++ ["ok", tokenCell h.isModule, tokenCell h.isPrelude,
        orDash (",".intercalate (h.implicit.map Implicit.show)), toString h.stop])
  let imports := r.reads.flatMap fun x => (importsOf [x] x.loc).map fun (n, i) =>
    line [importKey x.loc n, tokenCell i.isPublic, tokenCell i.isMeta, Token.show i.keyword,
      tokenCell i.isAll, Token.show i.name, moduleCell i.module]
  let targets := (r.built.flatMap fun b => b.packages.flatMap fun p => p.declared.map fun d =>
    line [targetKey d.target, (p.dir.map Loc.show).getD "-", p.config, writtenCell d.name,
      writtenCell d.srcDir, writtenCell d.root, writtenCell d.globs]).dedup
  let packages := r.built.flatMap fun b => b.packages.zipIdx.map fun (p, n) =>
    let at_ := match p.dir with
      | some d => [d.repo, pathCell d.path]
      | none => ["-", "-"]
    line ([b.name, toString (n + 1), p.package.name] ++ at_ ++ [p.config, mappingCell p.package.mapping])
  let modules := r.built.flatMap fun b => b.context.providers.map fun (t, f, m) =>
    line [b.name, targetKey t, Loc.show f, moduleCell m]
  let asked := r.built.flatMap (fun b => b.asked.map (b.name, ·)) ++ r.orphans.map ("-", ·)
  let answers := asked.flatMap fun (c, a) => a.answer.witnesses.map fun (t, f) =>
    line [c, importKey a.file a.index, targetKey t, Loc.show f]
  let outcomes := asked.map fun (c, a) =>
    line [c, importKey a.file a.index, outcomeCell a.answer.outcome,
      if a.answer.unique then "yes" else "no",
      orDash (",".intercalate (sorted (a.answer.reasons.map reasonCell)))]
  [("files", files), ("imports", imports), ("targets", targets), ("packages", packages),
    ("modules", modules), ("answers", answers), ("outcomes", outcomes)]

/-! ## The labels, in the same form -/

/-- Without the `byte:` in front, and without the quotes of a TOML string. -/
def bareName (cell : String) : String :=
  let cs := (cell.toList.dropWhile (· != ':')).drop 1
  String.ofList (if cs.head? == some '"' then (cs.drop 1).dropLast else cs)

/-- The label tables, with a target and an import named as `Result.rows` names them. -/
def labelRows (dir : System.FilePath) : IO (List (String × List String)) := do
  let line := "\t".intercalate
  let get (n : String) := return (← rows dir n).getD []
  let imports ← get "imports"
  let keyed := imports.zipIdx.map fun (r, n) =>
    let before := (imports.take n).countP fun q => q[1]! == r[1]! && q[2]! == r[2]!
    (r[0]!, importKey (locOf r[1]! r[2]!) (before + 1), r)
  let importOf (id : String) := ((keyed.find? (·.1 == id)).map (·.2.1)).getD s!"unknown import {id}"
  let targets ← get "targets"
  let keyOf (r : List String) := s!"{(splitStr '/' r[0]!).headD ""}/{r[3]!}:{bareName r[4]!}"
  let targetOf (id : String) := ((targets.find? (·[0]! == id)).map keyOf).getD s!"unknown target {id}"
  let packages ← get "packages"
  let reason (s : String) :=
    let kind := "executable-root:"
    if kind.toList.isPrefixOf s.toList then kind ++ targetOf (String.ofList (s.toList.drop kind.length)) else s
  return [
    ("files", (← get "files").map line),
    ("imports", keyed.map fun (_, k, r) => line (k :: r.drop 3)),
    ("targets", targets.map fun r =>
      let folder := (splitStr '/' r[2]!).dropLast
      line [keyOf r, Loc.show ⟨r[1]!, folder⟩, ((splitStr '/' r[2]!).getLast?).getD "", r[4]!, r[5]!, r[6]!, r[7]!]),
    ("packages", packages.zipIdx.map fun (r, n) =>
      line ([r[0]!, toString ((packages.take n).countP (·[0]! == r[0]!) + 1)] ++ r.drop 1)),
    ("modules", (← get "modules").map fun r =>
      line [r[0]!, targetOf r[1]!, Loc.show (locOf r[2]! r[3]!), r[4]!]),
    ("answers", (← get "answers").map fun r =>
      line [r[0]!, importOf r[1]!, targetOf r[2]!, Loc.show (locOf r[3]! r[4]!)]),
    ("outcomes", (← get "outcomes").map fun r =>
      line [r[0]!, importOf r[1]!, r[2]!, r[3]!,
        orDash (",".intercalate (sorted ((splitStr ',' r[4]!).map reason |>.filter (· != "-"))))])]

/-! ## The comparison -/

structure Diff where
  matched : List String
  missed : List String
  extra : List String

/-- The rows on both sides, those only labelled and those only derived. -/
def diff (labelled derived : List String) : Diff where
  matched := labelled.filter derived.contains
  missed := labelled.filter (!derived.contains ·)
  extra := derived.filter (!labelled.contains ·)

theorem mem_diff {labelled derived : List String} {r : String} :
    (r ∈ (diff labelled derived).matched ↔ r ∈ labelled ∧ r ∈ derived) ∧
      (r ∈ (diff labelled derived).missed ↔ r ∈ labelled ∧ r ∉ derived) ∧
      (r ∈ (diff labelled derived).extra ↔ r ∈ derived ∧ r ∉ labelled) := by
  simp [diff]

/-- No row is lost: each label is matched or missed. -/
theorem diff_length (labelled derived : List String) :
    (diff labelled derived).matched.length + (diff labelled derived).missed.length =
      labelled.length := by
  simp only [diff, ← List.countP_eq_length_filter]
  exact (List.length_eq_countP_add_countP _).symm

/-- The context and import of an `outcomes` row that says `unique`. -/
def uniqueKey (row : String) : Option (List String) :=
  match splitStr '\t' row with
  | [c, i, _, "yes", _] => some [c, i]
  | _ => none

/-- Derived unique answers whose label is not unique. -/
def falseUnique (labelled derived : List String) : List (List String) :=
  (derived.filterMap uniqueKey).filter fun k => !(labelled.filterMap uniqueKey).contains k

theorem mem_falseUnique {labelled derived : List String} {k : List String} :
    k ∈ falseUnique labelled derived ↔
      k ∈ derived.filterMap uniqueKey ∧ k ∉ labelled.filterMap uniqueKey := by
  simp [falseUnique]

/-! ## The admitted relation -/

/-- A snapshot of the fixture: each Lean file as the `LeanImport` plugin reads it, in the role that the
model's policy gives its path, and the fixture's build contexts as the pilot derives them from
`contexts.tsv`, with its `complete` column and the reviewed declarations of `lean-imports-reviewed.tsv`.
A scan derives its contexts with `MitosRun.Builds.derive` instead, which this does not run. -/
def Fixture.snapshot (f : Fixture) (built : List Built) : IO Mitos.Snapshot := do
  let mut files := #[]
  let mut next := 0
  for loc in f.files do
    let path := "/".intercalate loc.path
    match Models.LeanFiles.classify path with
    | .read role =>
      let bytes ← IO.FS.readBinFile (← f.onDisk loc)
      let text := (String.fromUTF8? bytes).getD ""
      let obs := LeanImport.extractor.run text
      let found := obs.zipIdx.map fun (o, i) => ({ id := next + i, obs := o } : Mitos.Snapshot.Entry)
      next := next + obs.length
      let record : Mitos.Snapshot.File :=
        { extractor := some "LeanImport", repo := loc.repo, path := path, outcome := .read role "" found }
      files := files.push record
    | .excluded why =>
      let record : Mitos.Snapshot.File :=
        { extractor := some "LeanImport", repo := loc.repo, path := path, outcome := .excluded why }
      files := files.push record
    | .other => pure ()
  let repos := (f.files.map (·.repo)).dedup.map fun r =>
    let c := f.checkouts.find? (·.name == r)
    ({ name := r, url := ((c.bind (·.url)).getD ""), commit := ((c.bind (·.commit)).getD ""),
       licence := "", unnamed := 0 } : Mitos.Snapshot.Repo)
  return { rules := Mitos.Rules.version, repos
           extractors := [⟨"LeanImport", "", Models.LeanImport.types⟩]
           builds := built.map fun b => { toolchain := "", context := b.context, inputs := [] }
           files := files.toList }

def fieldCell (p : Mitos.Run.Placed) (name : String) : String :=
  match p.obs.field? name with
  | some x => s!"{x.span.start}:{x.text}"
  | none => "-"

/-- The place of an import among the imports of its file, from 1. -/
def indexIn (ps : List Mitos.Run.Placed) (p : Mitos.Run.Placed) : Nat :=
  (ps.filter fun q => Mitos.Rules.LeanImport.isImport q && q.repo == p.repo && q.path == p.path &&
    q.site.start < p.site.start).length + 1

def keyOfPlaced (ps : List Mitos.Run.Placed) (p : Mitos.Run.Placed) : String :=
  importKey (Mitos.Rules.LeanImport.fileOf p) (indexIn ps p)

/-- The rows that the admitted relation gives for the tables `imports`, `answers` and `outcomes`, for the
questions that the fixture asks. Glue: it writes each answer of `MitosRun.view` in the labels' form, and
`diff` compares the rows. -/
def admittedRows (f : Fixture) : IO (Except String (List (String × List String))) := do
  let r ← f.run
  let s ← f.snapshot r.built
  let v := MitosRun.view s
  match v.lean with
  | .error why => return .error why
  | .ok lv =>
    let line := "\t".intercalate
    let ps := v.observations
    let imports := (ps.filter Mitos.Rules.LeanImport.isImport).map fun p =>
      line [keyOfPlaced ps p, fieldCell p "public", fieldCell p "meta", fieldCell p "import",
        fieldCell p "all", fieldCell p "name",
        (((Mitos.Rules.LeanImport.moduleOf p).map moduleCell).getD "-")]
    let asked (c : Context) (p : Mitos.Run.Placed) : Bool :=
      f.questions.any fun q => q.context == c.name && q.asks.contains (Mitos.Rules.LeanImport.fileOf p)
    let found := lv.found.flatMap fun (c, fs) => fs.filterMap fun x =>
      (ps.find? (·.id == x.subject)).bind fun p => if asked c p then some (c, x, p) else none
    let answers := found.flatMap fun (c, x, p) => x.answers.map fun a =>
      let target := match a.key.param with
        | [_, package, name] => s!"{package}/lib:{name}"
        | _ => "?"
      let file := match a.value with
        | .file repo path => s!"{repo}/{path}"
        | _ => "?"
      line [c.name, keyOfPlaced ps p, target, file]
    let outcomes := found.map fun (c, x, p) =>
      let files := (x.answers.map (·.value)).dedup.length
      line [c.name, keyOfPlaced ps p,
        if files == 0 then "unresolved" else if files == 1 then "one" else "conflict",
        if x.answers.any (·.status == .confirmed) then "yes" else "no",
        orDash (",".intercalate (sorted ((Mitos.Rules.LeanImport.reasons c p).map reasonCell)))]
    let none' := if f.questions.isEmpty then [] else lv.noContext.map fun p =>
      let rs := match Mitos.Rules.LeanImport.moduleOf p with
        | some m => (noContextAnswer m).reasons
        | none => [.noContext, .unsupportedPart]
      line ["-", keyOfPlaced ps p, "unresolved", "no", orDash (",".intercalate (sorted (rs.map reasonCell)))]
    return .ok [("imports", imports), ("answers", answers), ("outcomes", outcomes ++ none')]

end LeanImports
