module

public section

/-!
# What is true in a case in Lean

A declaration has nothing to run, so this program asks the environment that Lean itself built: the constants in the type and in the value of `start`, and
in those of each declaration of the case that comes up on the way. It is not the reader of `mitos`, and shares no code with it.
-/

namespace Coverage

/-- It is run with `lean --stdin` in the folder of a case, after `lake build`. -/
def leanJudge : String := "import Lean
import A
open Lean

partial def walk (env : Environment) (seen : NameSet) (n : Name) : NameSet := Id.run do
  let some info := env.find? n | return seen
  if seen.contains n || (env.getModuleIdxFor? n).any fun i => env.header.moduleNames[i]!.getRoot != `A then return seen
  let value := (info.value? (allowOpaque := true)).map (·.getUsedConstants)
  let constructors := match info with | .inductInfo i => i.ctors.toArray | _ => #[]
  return (info.type.getUsedConstants ++ value.getD #[] ++ constructors).foldl (walk env) (seen.insert n)

run_cmd
  let some startText ← IO.getEnv \"START\" | throwError \"no START\"
  let some targetText ← IO.getEnv \"TARGET\" | throwError \"no TARGET\"
  let env ← getEnv
  -- An `example` has no name, so there `start` is its file.
  for n in if startText.endsWith \".lean\" then [targetText.toName] else [targetText.toName, startText.toName] do
    unless env.contains n do throwError \"nothing is named {n}\"
  if (walk env {} startText.toName).contains targetText.toName then logInfo \"HIT\"
"

end Coverage
