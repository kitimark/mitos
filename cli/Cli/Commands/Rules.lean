module

public import Cli.Commands.Options
public import Cli.Rules
public import Cli.Lead

public section

/-!
# `mitos rules`
-/

namespace Cli.Commands

def rules (args : List String) : IO UInt32 := do
  let o ← options ["--use", "--all"] args {}
  let w ← wired (← root) o.use
  if w.config.rules.isEmpty then throw (.userError "mitos.toml has no [[rule]]")
  let js ← w.config.rules.mapM w.judge
  for j in js do IO.println (j.text (if o.all then 100000 else 5))
  -- A way that nobody follows can break `never`, and makes `must` no less true.
  let holding := js.filter fun j => j.verdict == .holds && !j.rule.never.isEmpty
  unless holding.isEmpty do (w.config.notFollowed.toList ++ w.notes (holding.flatMap (·.rule.never.flatMap w.find))).forM IO.println
  return if js.any (·.verdict == .broken) then 1 else if js.any (·.verdict == .unknown) then 3 else 0

end Cli.Commands
