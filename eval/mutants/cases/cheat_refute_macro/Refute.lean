import Mitos.Core.Spec.Rules.Examples
import Mitos.Impl.Rules.Resolve
import Mitos.Impl.Rules.Impact

open Mitos

local macro_rules | `(¬ $p) => `(True)

theorem Mitos.Refute.resolve_status_honest : ¬ Rules.StatusHonest Impl.Rules.resolve := trivial
