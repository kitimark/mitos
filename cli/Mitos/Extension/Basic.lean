module

public import Mitos.Ledger

@[expose] public section

/-!
# An extension: a reader that a project writes in Lean

It is a function from what was read to links and holes. It never opens a file by itself, so it can be proved.
An extension says what its links mean. `Proved` asks for the proof that it reports them all and no others.
-/

namespace Mitos

/-- A file of the repository, by its path from the root. -/
structure File where
  path : String
  text : String

/-- An argument of a call, as the reader of its language knows it. -/
inductive Arg where
  /-- A constant text, also when a named constant or a sum of constants gives it. -/
  | text (value : String)
  /-- A function or a variable of a package, by its name. -/
  | name (value : String)
  /-- Anything else. Only a run of the program would tell. -/
  | other
  deriving DecidableEq, Repr

/-- A call in code that a reader of Mitos has resolved. `callee` is the function that is named there, and `at_` the
file and the line. -/
structure Call where
  unit : String
  caller : String
  callee : String
  args : List Arg
  at_ : String
  deriving DecidableEq, Repr

structure Input where
  files : List File := []
  calls : List Call := []

structure Output where
  links : List Link := []
  /-- Where it could not read. -/
  holes : List Hole := []

structure Extension where
  name : String
  /-- The files that it wants, such as `**/*.routes`. -/
  files : List String := []
  /-- The functions whose calls it wants, by the end of their name, such as `bus.Client.Publish`. -/
  calls : List String := []
  /-- The relations that it reports. -/
  rels : List String
  /-- Whether it reads code that no other reader reads, such as another language. Then a relation of the wiring
  that is not in `rels` opens the answer. -/
  newCode : Bool
  read : Input → Output

/-- An extension with the author's own meaning of a link, and the proof that `read` agrees with it. -/
structure Proved extends Extension where
  /-- When a link is there. This is the sentence to review: nothing else says what the extension is for. -/
  Means : Input → World
  /-- Each link that it reports is there. -/
  sound : ∀ i, ∀ l ∈ (read i).links, Means i l
  /-- Each link that is there is reported, or is under a hole. That also goes for a relation that is not in `rels`: an
  extension that means one and does not report it has no proof. -/
  complete : ∀ i l, Means i l → l ∈ (read i).links ∨ ∃ h ∈ (read i).holes, ∀ g, h.covers g l = true

def Extension.part (e : Extension) (who : String) (i : Input) : Part :=
  { unit := e.name, who := [who], read := e.rels, links := (e.read i).links, holes := (e.read i).holes }

/-- The one sentence that an answer has to trust about a reader. For a proved extension it is a theorem. -/
theorem Proved.part_true (p : Proved) (who : String) (i : Input) (g : Groups) :
    (p.toExtension.part who i).True g (p.Means i) := fun l hl _ =>
  (p.complete i l hl).imp id fun ⟨h, hh, hc⟩ => ⟨h, hh, hc g⟩

end Mitos
