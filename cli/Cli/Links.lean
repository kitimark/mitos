module

public import Mitos.Views
public import Cli.Imports

public section

/-!
# The question "what do I have to check?", and its ledger

What a reader could not read opens the answer. `Cli.Accounted` proves that no step from the readers to here drops a fact.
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

def unitOf (p : Package) : String := if p.dir == "" then "." else p.dir

-- The parts of the code that are no package. No folder of the repository has a name that starts like these.
def noPackage : String := "/no package"
def theChecks : String := "/checks"

/-- All that was read before the ledger is made. -/
structure Read where
  packages : List Package
  /-- What a module in the header of a file can mean here. -/
  resolve : String → String → List String
  headers : List Header
  builds : List Link
  reads : List Link
  /-- What can hide a build, and what can hide that a check reads a file. -/
  buildHoles : List Hole
  readHoles : List Hole

def Read.unit (r : Read) (f : String) : String := ((owner? r.packages f).map unitOf).getD noPackage

def Read.units (r : Read) : List String := (r.packages.map unitOf ++ [noPackage]).eraseDups

def Read.importsOf (r : Read) (h : Header) : List Link :=
  (h.imports.flatMap (r.resolve h.file)).eraseDups.map fun d => ⟨"imports", h.file, d, h.file⟩

def Read.holeOf (h : Header) : Option Hole := h.bad.map fun e =>
  { rel := "imports", src := .name h.file, why := s!"Lean could not read the imports of {h.file}: {e}" }

def Read.ledger (r : Read) : Ledger where
  units := r.units ++ [theChecks]
  parts := r.units.flatMap (fun u =>
      let hs := r.headers.filter (r.unit ·.file == u)
      [{ unit := u, who := ["Lean"], read := ["imports"], links := hs.flatMap r.importsOf, holes := hs.filterMap Read.holeOf },
       { unit := u, read := ["builds", "reads"] }]) ++
    [{ unit := theChecks, who := ["Lake", "mitos.toml"], read := ["builds"], links := r.builds, holes := r.buildHoles },
     { unit := theChecks, who := ["mitos.toml", "scripts"], read := ["reads"], links := r.reads, holes := r.readHoles },
     { unit := theChecks, read := ["imports"] }]

end Cli
