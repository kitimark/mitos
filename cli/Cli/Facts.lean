module

public import Mitos.Question
public import Cli.Imports
public import Cli.Table

public section

/-!
# The question "what do I have to check?", and its ledger

Every relation has one report in each package, so what a reader could not read opens the answer.
-/

set_option autoImplicit false

namespace Cli
open Mitos

/-- "I changed these files. What has to build or run, and when does CI do it?" A changed file can be read as
text by a check. A file that only imports it is compiled again, and its text is the same. -/
def checksQuestion : Question where
  name := "checks"
  says := "can be affected by this change"
  ends := ["runs"]
  mustLead := ["changed", "file"]
  steps := [
    ⟨"change", "changes", .src, [.lit "change"], "changed", [.far 0]⟩,
    ⟨"changed", "reads", .dst, [.var 0], "check", [.far 0]⟩,
    ⟨"changed", "builds", .dst, [.var 0], "check", [.far 0]⟩,
    ⟨"changed", "imports", .dst, [.var 0], "file", [.far 0]⟩,
    ⟨"file", "builds", .dst, [.var 0], "check", [.far 0]⟩,
    ⟨"file", "imports", .dst, [.var 0], "file", [.far 0]⟩,
    ⟨"check", "runs", .src, [.var 0], "runs", [.var 0, .far 0]⟩]

def start : State := ⟨"change", []⟩

/-- What the readers found, before the question. -/
structure Facts where
  root : String
  table : Table
  packages : List Package
  headers : List Header
  /-- Whether the project has a `mitos.toml`. -/
  written : Bool
  missing : List Use
  /-- Changed files that need a check. -/
  changed : List String
  skipped : Nat
  ledger : Ledger

def unitOf (p : Package) : String := if p.dir == "" then "." else p.dir

/-- `asked` is the changed files. A deleted one still counts as a module, since its users still name it. -/
def gather (root : String) (asked : List String) : IO Facts := do
  let onDisk ← files root
  let all := (onDisk ++ asked).eraseDupsBy (· == ·)
  let has : FileSet := Std.HashSet.ofList all
  let packages ← readPackages root onDisk
  let uses ← scanCi root onDisk packages
  let table ← if onDisk.contains "mitos.toml" then Table.parse (← IO.FS.readFile s!"{root}/mitos.toml")
    else pure (Table.drafted packages uses)
  let missing := table.missing uses
  let changed := asked.filter fun f => !table.skip.any (globMatch · f)
  -- What each check starts from.
  let work := table.checks.map fun c =>
    let p? := packages.find? (·.dir == c.package)
    let b : Build := match p? with
      | some p => buildOf packages all has p c.targets
      | none => if c.targets.isEmpty then {} else ⟨[], [], [s!"a Lake package in {c.package}"]⟩
    let extra := all.filter fun f => f.endsWith ".lean" && c.builds.any (globMatch · f)
    let configs := if c.targets.isEmpty then [] else (closure packages c.package).flatMap fun p =>
      ["lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain"].map (join p.dir)
    (c, { b with roots := (b.roots ++ extra).eraseDups, reads := b.reads ++ configs ++ c.reads ++ c.builds })
  -- Lean reads each file that some build could compile.
  let srcs := sources packages
  let extra := Std.HashSet.ofList (work.flatMap (·.2.roots))
  let lean := onDisk.filter fun f => f.endsWith ".lean" && (f.splitOn "/").getLast? != some "lakefile.lean" &&
    (srcs.any (below · f) || extra.contains f || changed.contains f)
  let headers ← readHeaders root lean
  let resolve := resolver packages has
  let unit (f : String) := ((owner? packages f).map unitOf).getD "no package"
  let link (unit rel : String) (s d : String) (at_ : String) (reader : String) : Link := ⟨unit, rel, [s], [d], ⟨at_, 0⟩, reader⟩
  let imports := headers.flatMap fun h => (h.imports.flatMap (resolve h.file)).eraseDups.map fun d =>
    link (unit h.file) "imports" h.file d h.file "Lean"
  let builds := work.flatMap fun (c, b) => b.roots.map fun f => link "checks" "builds" c.run f "mitos.toml" "Lake"
  let reads := work.flatMap fun (c, b) => (changed.filter fun f => b.reads.any (globMatch · f)).map fun f =>
    link "checks" "reads" c.run f "mitos.toml" "mitos.toml"
  let runs := table.checks.map fun c => link "checks" "runs" c.run c.when_ "mitos.toml" "mitos.toml"
  let changes := changed.map fun f => link "checks" "changes" "change" f f "Git"
  let units := (packages.map unitOf ++ ["no package", "checks"]).eraseDups
  let written := onDisk.contains "mitos.toml"
  let importHoles (u : String) : List Hole :=
    headers.filterMap fun h => if unit h.file == u then h.bad.map (⟨some [h.file], none, s!"Lean could not read the imports of {h.file}: {·}"⟩) else none
  let buildHoles : List Hole :=
    (if table.draft then [⟨none, none, "the list of checks is a draft that nobody has read. " ++
      if written then "Read mitos.toml, then delete `draft = true`" else "`mitos setup` writes it to mitos.toml"⟩] else []) ++
    packages.filterMap (fun p => p.bad.map fun e => ⟨none, none, s!"Lake could not read {p.label}: {e}"⟩) ++
    work.flatMap (fun (c, b) => b.unknown.map fun n => ⟨some [c.run], none, s!"`{c.run}` names {n}, which no lakefile defines"⟩) ++
    missing.map fun u => ⟨some [u.command.show], none, s!"{u.file}:{u.line} runs `{u.command.show}`, which mitos.toml does not list"⟩
  let reports := units.flatMap fun u => ["changes", "imports", "builds", "reads", "runs"].map fun r =>
    if u == "checks" then
      match r with
      | "changes" => ⟨u, r, ["Git"], .tool, []⟩
      | "builds" => ⟨u, r, ["Lake", "mitos.toml"], .tool, buildHoles⟩
      | "imports" => ⟨u, r, [], .tool, []⟩
      | _ => ⟨u, r, ["mitos.toml"], .person, []⟩
    else if r == "imports" then ⟨u, r, ["Lean"], .tool, importHoles u⟩
    else (⟨u, r, [], .tool, []⟩ : Report)
  return { root, table, packages, headers, written, missing, changed, skipped := asked.length - changed.length
           ledger := ⟨units, reports, imports ++ builds ++ reads ++ runs ++ changes⟩ }

end Cli
