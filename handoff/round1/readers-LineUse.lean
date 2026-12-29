module
public import LineProto
public import Mitos.Extension
public import Cli.Found
import all LineProto
public section
namespace Mitos
open Lean (Json)

/-- What an extension prints, as lines. -/
def Part.toLines (p : Part) : List Line :=
  p.links.map (fun l => .link p.unit l.rel l.src l.dst l.at_) ++ p.holes.map (fun h => .hole p.unit h.rel h.why h.src h.dst) ++
    p.read.map fun r => .read p.unit r (some (", ".intercalate p.who))

/-- **The real writer of `Mitos/Extension.lean`, as it is today, and `Line.ofJson` agree.** So what is read back from an extension is the
part that `Proved.part_true` speaks of. -/
theorem Part.read_back (p : Part) : p.lines.map Line.ofJson = p.toLines.map .ok := by
  simp only [Part.lines, Part.toLines, List.map_append, List.map_map]
  refine congr (congrArg _ ?_) (List.map_congr_left fun r _ => ?_)
  · refine congr (congrArg _ (List.map_congr_left fun l _ => ?_)) (List.map_congr_left fun ⟨rel, src, dst, why⟩ _ => ?_)
    · simp [Line.ofJson, Line.isOn, Line.text?, Line.getObjVal?_mkObj, List.lookup]; rfl
    · cases src <;> cases dst <;>
        simp [Line.ofJson, Line.isOn, Line.text?, Line.getObjVal?_mkObj, Line.region, Region.fields, List.lookup] <;> rfl
  · simp [Line.ofJson, Line.isOn, Line.text?, Line.getObjVal?_mkObj, List.lookup]; rfl

/-- info: 'Mitos.Part.read_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Part.read_back
end Mitos
