module

public import Mitos.Core.Spec.Rules.Grpc
public import Mitos.Impl.Rules.Lookup

@[expose] public section

/-! What the `go.mod` lines of a scan say about replaced modules, for a scan with many lines. The rules ask it
for each line that they try, and `Mitos.Rules.Grpc.Inputs.withLines` reads every observation each time. This looks
up the lines of the one file. -/

namespace Mitos.Impl.Rules.Grpc

open Mitos.Rules.Grpc (Inputs ModFile modOf replaced applied)
open Mitos.Run (Placed)

deriving instance Hashable for ModFile

/-- The file of a line that `replaced` and `applied` read. -/
def lineKey (p : Placed) : Option ModFile :=
  if ["go.replace", "go.requirement"].contains p.obs.type then some (modOf p) else none

def withLines (I : Inputs) (ps : List Placed) : Inputs :=
  let lines := lookup lineKey (ps.filter (!·.origin.isAI))
  { I with
    replaces := fun m => replaced (lines.get m) m
    applies  := fun m => applied (lines.get m) m }

end Mitos.Impl.Rules.Grpc
