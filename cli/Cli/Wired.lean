module

public import Cli.Assemble

public section

/-!
# All that a question needs from outside: `mitos.toml`, the files, and what the readers and the extensions print

`Cli/Assemble.lean` makes one ledger of it, with no IO.
-/

namespace Cli
open Mitos

/-- What `mitos.toml` asks for, read. `direct` is for a question about who has to change, so the tests count. A walk from a program must not come to one. `names` is for
one about who names what, in which nothing runs. `only` are the languages to read, and with `others` there are more that have nothing to do with the question. -/
def readAll (root : String) (use : List String) (direct : Bool := false) (names : Bool := direct) (only : List String := []) (others : Bool := false) (home : Option Asker := none) : IO Gathered := do
  let file := s!"{root}/mitos.toml"
  let text ← if ← System.FilePath.pathExists file then IO.FS.readFile file else pure ""
  let c ← Config.load "mitos.toml" text use only
  if c.wires.isEmpty then
    throw (.userError "mitos.toml has no [[wire]], so nothing says what its extensions lead to")
  let onDisk ← files root
  let rels := (c.wires.map (·.rel)).eraseDups
  -- An extension can read every file.
  let tree ← if c.extensions.isEmpty then pure "" else treeOf root
  let own ← c.extensions.mapM fun d => do
    let w ← extension root tree d
    for r in w.rels do
      unless rels.contains r do throw (.userError s!"the extension {w.name} reports `{r}`, which no wire follows")
    pure w
  -- The groups of a source start with its name, and so does its unit.
  for w in own do
    if readers.any (·.name == w.name) || (own.filter (·.name == w.name)).length > 1 then
      throw (.userError s!"the extension {w.name} has the name of {if readers.any (·.name == w.name) then "a reader" else "another one"}")
  let calls := (own.flatMap (·.calls)).eraseDups
  let some rs := c.readers.mapM fun name => readers.find? (·.name == name)
    | throw (.userError s!"no reader is named {", ".intercalate (c.readers.filter fun n => readers.all (·.name != n))}")
  let rs := rs.filter fun r => onDisk.any (named r)
  let read := (← if rs.isEmpty then pure [] else readCore rs root onDisk calls direct names others home).map fun (rels, found) => (⟨rels, found⟩ : Said)
  -- Nothing runs in a question about names.
  let c := if rs.isEmpty || names then c else c.withLibrary
  let read := (read.zip (apartFrom (read.map (·.found)))).map fun (s, found) => { s with found }
  let given := read.flatMap (·.found.calls)
  let wrote ← own.mapM fun w => do return (w, ← w.read root tree onDisk given (hash (given.map (·.compress))))
  return { config := c, read, wrote, files := onDisk }

/-- The readers that the wiring needs and the links of the file, as one ledger. -/
def wired (root : String) (use : List String) (direct : Bool := false) (names : Bool := direct) (only : List String := []) (others : Bool := false) (home : Option Asker := none) : IO Wired :=
  return (← readAll root use direct names only others home).assemble

end Cli
