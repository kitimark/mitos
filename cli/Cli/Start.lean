module

public import Cli.Config

public section

/-!
# Two points for one thing: where a question starts, and what people see
-/

namespace Cli
open Mitos

/-! A wire from `code at the start` is followed only from the `code` that a question is about, and not from code that the walk
came to. So a question starts at both points, and `--back` can end at the second one. It is one thing with one name, so
nobody sees the second point. -/

def mark := " at the start"

/-- What is behind a point while the walk is in the program of its start. See `Mitos/Programs.lean`. -/
def own := " in its program"

def cutOff (suffix point : String) : String := ((point.dropSuffix? suffix).map (·.copy)).getD point

def onePoint (point : String) : String := cutOff mark (cutOff own point)

def shownState (s : State) : State := { s with point := onePoint s.point }

/-- Each point where a question about these things starts. -/
def Config.begin (c : Config) (ss : List State) : List State :=
  let marked := (c.wires.map (·.source)).filter fun p => p != onePoint p
  ss ++ (ss.map fun s => { s with point := s.point ++ mark }).filter (marked.contains ·.point)

end Cli
