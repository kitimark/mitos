module

public import Cli.Commands.Ask
public import Cli.Commands.Show.Window

public section

/-!
# The declarations of the text, and the names that the readers give them

`unused` and `impact` ask about many names at once. The text says where each declaration is, and the readers say who uses it.
-/

namespace Cli.Commands
open Mitos

structure Known where
  w : Wired
  /-- Each thing by the name of the whole that it is a part of. -/
  listed : Std.HashMap String (List State)
  spans : Std.HashMap (String × String) (List Span)
  whole : String → String

def Known.of (w : Wired) : Known :=
  let code := w.written
  { w, whole := code.whole
    listed := w.spots.foldl (init := ∅) fun m (k, n) => m.insert (code.whole n) (⟨k, n⟩ :: m.getD (code.whole n) [])
    spans := w.spans.foldl (init := ∅) fun m s => let k := (s.file, lastPart ((s.name.splitOn "/").getLastD s.name)); m.insert k (s :: m.getD k []) }

/-- A reader tells two things of one name apart, such as `a/Main.lean/main`, so a declaration is found by its place. -/
def Known.nameOf (k : Known) (d : Decl) : String := if k.listed.contains d.name then d.name else
  ((k.spans.getD (d.file, lastPart (Decl.plain d.name)) []).find? fun s => d.first ≤ s.first && s.first ≤ d.last && k.listed.contains (k.whole s.name)).elim d.name (k.whole ·.name)

def Known.states (k : Known) (names : List String) : List State := names.flatMap (k.listed.getD · [])

/-- The wirings of these readers. -/
def wiringsOf (readers : List String) : List String := ((spoken.filter (readers.contains ·.1)).map (·.2.2)).eraseDups

end Cli.Commands
