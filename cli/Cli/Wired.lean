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
one about who names what, in which nothing runs. -/
def readAll (root : String) (use : List String) (direct : Bool := false) (names : Bool := direct) : IO Gathered := do
  let file := s!"{root}/mitos.toml"
  let text ← if ← System.FilePath.pathExists file then IO.FS.readFile file else pure ""
  let c ← Config.load "mitos.toml" text use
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
  -- Each language is read by a program of its own, so they run side by side.
  let (core, rs) := (← (rs.filter fun r => onDisk.any (named r)).mapM fun r => return (r, ← r.core names)).partition (·.2.isSome)
  let solved ← if core.isEmpty then pure [] else do
    let (rels, found) ← readCore (core.filterMap fun (r, p) => p.map (r, ·)) root onDisk direct names
    pure [(⟨rels, found⟩ : Said)]
  -- Nothing runs in a question about names.
  let c := if core.isEmpty || names then c else c.withLibrary
  let running ← (rs.map (·.1)).mapM fun r => return (r, ← IO.asTask (r.read root onDisk calls direct) .dedicated)
  let mut read := solved
  for (r, t) in running do read := ⟨r.rels, ← IO.ofExcept (← IO.wait t)⟩ :: read
  read := (read.zip (apartFrom (read.map (·.found)))).map fun (s, found) => { s with found }
  let given := read.flatMap (·.found.calls)
  let wrote ← own.mapM fun w => do return (w, ← w.read root tree onDisk given (hash (given.map (·.compress))))
  return { config := c, read, wrote, files := onDisk }

/-- The readers that the wiring needs and the links of the file, as one ledger. -/
def wired (root : String) (use : List String) (direct : Bool := false) (names : Bool := direct) : IO Wired := return (← readAll root use direct names).assemble

end Cli
