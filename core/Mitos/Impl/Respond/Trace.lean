module

public import Mitos.Core.Respond.Trace
public import Mitos.Impl.Rules.Grpc

@[expose] public section

/-! The view of a trace that looks up the `go.mod` lines, for a snapshot with many. `trace-labels` answers with it. -/

namespace Mitos.Impl.Respond

open Mitos.Respond (View)

def Trace.view : View :=
  Mitos.Respond.Trace.over fun s => Rules.Grpc.withLines (Mitos.Respond.Trace.reviewed s) s.placed

end Mitos.Impl.Respond
