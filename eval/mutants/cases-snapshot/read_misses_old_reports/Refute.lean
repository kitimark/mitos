import Mitos.Impl.Snapshot
import Mitos.Core.Snapshot.ObligationExamples

namespace Mitos.Refute
open Mitos Mitos.Snapshot

theorem read_version : ¬ ReadVersion Impl.Snapshot.read :=
  Examples.front_reader (by decide +kernel)

end Mitos.Refute
