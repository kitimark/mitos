module

public import Mitos.Views
public import Cli.Imports
public import Cli.Table
meta import Cli.Package

public section

/-!
# The question "what do I have to check?", and its ledger

What a reader could not read opens the answer.
-/

namespace Cli
open Mitos

/-- "I changed these files. What has to build or run?" A changed file can be read as text by a check. A file that only
imports it is compiled again, and its text is the same. -/
def checksQuery : Query where
  wires := [
    { source := "changed", rel := "reads", back := true, target := "check" },
    { source := "changed", rel := "builds", back := true, target := "check" },
    { source := "changed", rel := "imports", back := true, target := "file" },
    { source := "file", rel := "builds", back := true, target := "check" },
    { source := "file", rel := "imports", back := true, target := "file" }]

/-- What the readers found, before the question. -/
structure Facts where
  root : String
  table : Table
  packages : List Package
  headers : List Header
  /-- Whether the project has a `mitos.toml`. -/
  written : Bool
  missing : List Call
  /-- Changed files that a document names, with the place. No check follows from that. -/
  told : List (String × Spot)
  /-- Changed files that need a check. -/
  changed : List String
  skipped : Nat
  ledger : Ledger

def unitOf (p : Package) : String := if p.dir == "" then "." else p.dir

-- The parts of the code that are no package. No folder of the repository has a name that starts like these.
def noPackage : String := "/no package"
def theChecks : String := "/checks"

/-- The files that say how Lake builds a package. `elan` takes the `lean-toolchain` of the folder that a command runs in, or the
next one above it. -/
def configsOf (p : Package) : List String :=
  let up := (p.dir.splitOn "/").foldl (init := [""]) fun out d => join (out.headD "") d :: out
  ["lakefile.toml", "lakefile.lean", "lake-manifest.json"].map (join p.dir) ++ (unique up).map (join · "lean-toolchain")

#guard (configsOf { dir := "a/b" }).drop 3 == ["a/b/lean-toolchain", "a/lean-toolchain", "lean-toolchain"]
#guard (configsOf { dir := "" }).drop 2 == ["lake-manifest.json", "lean-toolchain"]

/-- Where documents name these files. -/
def toldOf (root : String) (skip fs : List String) : IO (List (String × Spot)) := do
  if fs.isEmpty then return []
  let out ← IO.FS.withTempDir fun tmp => do
    IO.FS.writeFile (tmp / "paths") ("\n".intercalate fs ++ "\n")
    IO.Process.output { cmd := "git", cwd := some root, args := #["-c", "core.quotePath=false", "grep", "--untracked", "-InF", "-f", (tmp / "paths").toString, "--", "*.md"] }
  -- Git ends with 1 if it found nothing.
  if out.exitCode > 1 then throw (.userError s!"git grep failed: {out.stderr}")
  let wanted := Std.HashSet.ofList fs
  return (lines out.stdout).flatMap fun l => match l.splitOn ":" with
    | f :: n :: rest => if skip.any (globMatch · f) then [] else
      ((pathsIn (":".intercalate rest)).filter fun (p, _) => wanted.contains p && p != f).map fun (p, _) => (p, ⟨f, n.toNat?.getD 0⟩)
    | _ => []

/-- `asked` is the changed files. A deleted one still counts as a module, since its users still name it. -/
def gather (root : String) (asked : List String) : IO Facts := do
  let onDisk ← files root
  let all := (onDisk ++ asked).eraseDupsBy (· == ·)
  let has : FileSet := Std.HashSet.ofList all
  let packages ← readPackages root onDisk
  let uses ← callsOfCi root onDisk packages
  let tracked := Files.of onDisk
  let workflows := onDisk.filter ofCi
  let ci ← follow root tracked [] workflows
  let uses := uses ++ ci.uses
  let table ← if onDisk.contains "mitos.toml" then Table.parse (← IO.FS.readFile s!"{root}/mitos.toml")
    else pure (Table.drafted packages uses ci)
  let missing := table.missing uses
  -- What the scripts of each check name counts as read by it.
  let named ← follow root tracked (table.checks.flatMap fun c => (c.scripts tracked).map (·, ⟨"mitos.toml", 0⟩)) []
  let reach := table.checks.map fun c => let own := c.scripts tracked; own.map (·, ⟨"mitos.toml", 0⟩) ++ named.reach own
  let known := Std.HashSet.ofList (reach.flatten.map (·.1))
  let changed := asked.filter fun f => !table.skip.any (globMatch · f)
  -- What each check starts from.
  let work := table.checks.map fun c =>
    let b : Build := c.packages.foldl (init := {}) fun b (dir, targets) => b.add <| match packages.find? (·.dir == dir) with
      | some p => buildOf packages all has p targets
      | none => if targets.isEmpty then {} else ⟨[], [], [s!"a Lake package in {dir}"]⟩
    let extra := all.filter fun f => f.endsWith ".lean" && c.builds.any (globMatch · f)
    let configs := (c.packages.filter (!·.2.isEmpty)).flatMap fun (dir, _) => (closure packages dir).flatMap configsOf
    (c, { b with roots := (b.roots ++ extra).eraseDups, reads := b.reads ++ configs ++ c.reads ++ c.builds })
  -- Lean reads each file that some build could compile.
  let srcs := sources packages
  let extra := Std.HashSet.ofList (work.flatMap (·.2.roots))
  let lean := onDisk.filter fun f => f.endsWith ".lean" && (f.splitOn "/").getLast? != some "lakefile.lean" &&
    (srcs.any (below · f) || extra.contains f || changed.contains f)
  let headers ← readHeaders root lean
  let resolve := resolver packages has
  let unit (f : String) := ((owner? packages f).map unitOf).getD noPackage
  let imports := headers.foldl (init := (∅ : Std.HashMap String (Array Link))) fun m h =>
    let ls := (h.imports.flatMap (resolve h.file)).eraseDups.map fun d => (⟨"imports", h.file, d, h.file⟩ : Link)
    m.alter (unit h.file) fun o => some (o.getD #[] ++ ls)
  let builds := work.flatMap fun (c, b) => b.roots.map fun f => (⟨"builds", c.run, f, "mitos.toml"⟩ : Link)
  let reads := work.flatMap fun (c, b) => (changed.filter fun f => b.reads.any (globMatch · f)).map fun f =>
    (⟨"reads", c.run, f, "mitos.toml"⟩ : Link)
  let mentions := (table.checks.zip reach).flatMap fun (c, fs) => (fs.filter fun (f, _) => changed.contains f).map fun (f, at_) =>
    (⟨"reads", c.run, f, at_.text⟩ : Link)
  let units := (packages.map unitOf ++ [noPackage, theChecks]).eraseDups
  let written := onDisk.contains "mitos.toml"
  let importHoles (u : String) : List Hole := headers.filterMap fun h => if unit h.file == u then
    h.bad.map fun e => { rel := "imports", src := .name h.file, why := s!"Lean could not read the imports of {h.file}: {e}" } else none
  let hole (why : String) : Hole := { rel := "builds", why }
  let holeOf (check why : String) : Hole := { rel := "builds", src := .name check, why }
  let buildHoles : List Hole :=
    (if table.draft then [hole <| "the list of checks is a draft that nobody has read. " ++
      if written then "Read mitos.toml, then delete `draft = true`" else "`mitos setup` writes it to mitos.toml"] else []) ++
    packages.filterMap (fun p => p.bad.map fun e => hole s!"Lake could not read {p.label}: {e}") ++
    work.flatMap (fun (c, b) => b.unknown.map fun n => holeOf c.run s!"`{c.run}` names {n}, which no lakefile defines") ++
    missing.map (fun u => holeOf u.command.show s!"{u.file}:{u.line} runs `{u.command.show}`, which mitos.toml does not list") ++
    -- A person who reads the draft has to see what it lacks.
    (if table.draft then (({} : Table).missing (uses.filter (·.text.isNone))).filter (fun u => !missing.any (·.command == u.command)) else []).map (fun u =>
      holeOf u.command.show s!"{u.file}:{u.line} runs `{u.command.show}` in a way that `mitos setup` cannot draft") ++
    (table.unknown ci known).map (fun (f, at_) => holeOf f s!"{at_.text} names the script {f}, which no check in mitos.toml runs or reads") ++
    (table.unread ci).map fun (at_, c) => hole s!"{at_.text} runs `{(c.take 60).copy}`, which cannot be read"
  let parts : List Part := units.flatMap fun u =>
    if u == theChecks then [
      { unit := u, who := ["Lake", "mitos.toml"], read := ["builds"], links := builds, holes := buildHoles },
      { unit := u, who := ["mitos.toml", "scripts"], read := ["reads"], links := reads ++ mentions },
      { unit := u, read := ["imports"] }]
    else [
      { unit := u, who := ["Lean"], read := ["imports"], links := (imports.getD u #[]).toList, holes := importHoles u },
      { unit := u, read := ["builds", "reads"] }]
  return { root, table, packages, headers, written, missing, told := ← toldOf root table.skip changed, changed, skipped := asked.length - changed.length
           ledger := { units, parts } }

end Cli
