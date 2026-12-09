import Mitos.Proofs.Run
import Lean
open Lean in
#eval show Lean.CoreM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Mitos.Core.Spec.Run | throwError "no module"
  let mut out : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some idx then
      let declared := match declRangeExt.find? env n with
        | none => false
        | some r =>
          !(env.getModuleIdxFor? n == env.getModuleIdxFor? n.getPrefix &&
            (declRangeExt.find? env n.getPrefix).any fun q =>
              q.range == r.range && q.selectionRange == r.selectionRange)
      if declared && !n.isInternal then
        let v := match ci with
          | .defnInfo d => hash d.value
          | _ => 0
        out := out.push s!"{n} type={hash ci.type} value={v}"
  for l in out.qsort (· < ·) do IO.println l
