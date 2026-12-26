module

public import Mitos.Core.Respond.Trace
public import Mitos.Impl.Rules.Grpc

@[expose] public section

/-! The view of a trace that looks up the `go.mod` lines, for a snapshot with many. It is the view of the
spec (`quick_eq` in `run/MitosRun/Answer.lean`). -/

namespace Mitos.Impl.Respond

open Mitos.Respond (View)

def Trace.view : View :=
  Mitos.Respond.Trace.over fun s => Rules.Grpc.withLines (Mitos.Respond.Trace.reviewed s) s.placed

end Mitos.Impl.Respond
