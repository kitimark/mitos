module

public import Cli.Links
public import Cli.Table
meta import Cli.Package

public section

/-!
# Read all that an answer needs
-/

namespace Cli
open Mitos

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
  /-- Commands of CI for other tools that no row has, with the place. -/
  others : List (String × Spot)
  /-- Changed files that need a check. -/
  changed : List String
  skipped : Nat
  /-- What each check builds besides modules. -/
  makes : List (String × List String) := []
  ledger : Ledger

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

/-- The links in the repository that lead to one of these files, or to a folder around one. Who reads such a link reads the file. -/
def linksTo (root : String) (fs : List String) : IO (List String) := do
  let all := (← sh "git" #["ls-files", "-s", "-z"] root).splitOn "\x00"
  let links := all.filterMap fun l => if l.startsWith "120000 " then some ("\t".intercalate ((l.splitOn "\t").drop 1)) else none
  if links.isEmpty then return []
  let here := (← IO.FS.realPath root).toString ++ "/"
  links.filterM fun l => do
    let to ← (toString <$> IO.FS.realPath s!"{root}/{l}") <|> pure ""
    return !fs.contains l && match to.dropPrefix? here with
      | some to => fs.any fun f => f == to.copy || below to.copy f
      | none => false

/-- `asked` is the changed files. A deleted one still counts as a module, since its users still name it. -/
def gather (root : String) (asked : List String) : IO Facts := do
  let onDisk ← files root
  let asked ← (asked ++ ·) <$> linksTo root asked
  let all := (onDisk ++ asked).eraseDupsBy (· == ·)
  let has : FileSet := Std.HashSet.ofList all
  let packages ← readPackages root onDisk
  let workflows ← workflowsOf root onDisk
  let uses ← callsOfCi root onDisk workflows packages
  let tracked := Files.of onDisk
  let ci ← follow root tracked [] workflows
  let ci := { ci with steps := ci.steps ++ (onDisk.filter otherCi).map fun f => (⟨f, 1⟩, ["all", "of", f]) }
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
      | none => if targets.isEmpty then {} else { unknown := [s!"a Lake package in {dir}"] }
    let extra := all.filter fun f => f.endsWith ".lean" && c.builds.any (globMatch · f)
    let configs := (c.packages.filter (!·.2.isEmpty)).flatMap fun (dir, _) => (closure packages dir).flatMap configsOf
    (c, { b with roots := (b.roots ++ extra).eraseDups, reads := b.reads ++ configs ++ c.reads ++ c.builds })
  -- Lean reads each file that some build could compile.
  let srcs := sources packages
  let extra := Std.HashSet.ofList (work.flatMap (·.2.roots))
  let lean := onDisk.filter fun f => f.endsWith ".lean" && (f.splitOn "/").getLast? != some "lakefile.lean" &&
    (srcs.any (below · f) || extra.contains f || changed.contains f)
  let headers ← readHeaders root lean
  let builds := work.flatMap fun (c, b) => b.roots.map fun f => (⟨"builds", c.run, f, "mitos.toml"⟩ : Link)
  let reads := work.flatMap fun (c, b) => (changed.filter fun f => b.reads.any (globMatch · f)).map fun f =>
    (⟨"reads", c.run, f, "mitos.toml"⟩ : Link)
  let mentions := (table.checks.zip reach).flatMap fun (c, fs) => (fs.filter fun (f, _) => changed.contains f).map fun (f, at_) =>
    (⟨"reads", c.run, f, at_.text⟩ : Link)
  let written := onDisk.contains "mitos.toml"
  let hole (why : String) : Hole := { rel := "builds", why }
  let holeOf (check why : String) : Hole := { rel := "builds", src := .name check, why }
  let buildHoles : List Hole :=
    (if table.draft then [hole <| "the list of checks is a draft that nobody has read. " ++
      if written then "Read mitos.toml, then delete `draft = true`" else "`mitos setup` writes it to mitos.toml"] else []) ++
    packages.filterMap (fun p => p.bad.map fun e => hole s!"Lake could not read {p.label}: {e}") ++
    work.flatMap (fun (c, b) => (b.unknown.filter (!table.ignore.contains ·)).map fun n => holeOf c.run s!"`{c.run}` names {n}, which no lakefile defines, or only in Lean code") ++
    missing.map (fun u => holeOf u.command.show s!"{u.file}:{u.line} runs `{u.command.show}`, which mitos.toml does not list") ++
    -- A person who reads the draft has to see what it lacks.
    (if table.draft then (({} : Table).missing (uses.filter (·.text.isNone))).filter (fun u => !missing.any (·.command == u.command)) else []).map (fun u =>
      holeOf u.command.show s!"{u.file}:{u.line} runs `{u.command.show}` in a way that `mitos setup` cannot draft") ++
    (table.unknown ci known).map (fun (f, at_) => holeOf f s!"{at_.text} names the script {f}, which no check in mitos.toml runs or reads") ++
    (table.unread ci).map fun (at_, c) => hole s!"{at_.text} runs `{(c.take 60).copy}`, which cannot be read"
  let read : Read := { packages, resolve := resolver packages has, headers, builds, reads := reads ++ mentions
                       buildHoles
                       -- What nobody knows here can also read a changed file.
                       readHoles := buildHoles.map ({ · with rel := "reads" }) }
  return { root, table, packages, headers, written, missing, told := ← toldOf root table.skip changed, others := table.others ci, changed, skipped := asked.length - changed.length
           makes := work.map fun (c, b) => (c.run, b.makes)
           ledger := read.ledger }

end Cli
