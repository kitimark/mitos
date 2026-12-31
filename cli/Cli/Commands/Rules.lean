module

public import Cli.Commands.Options
public import Cli.Unread
public import Cli.Rules
public import Cli.Lead

public section

/-!
# `mitos rules`
-/

namespace Cli.Commands

def rules (args : List String) : IO UInt32 := do
  let o ← options "rules" args
  let root ← root
  -- A rule is about all of the project, so nothing that is here stays out.
  let took := (← tookAt root o.use).map (·.all)
  let w ← wired root (took.elim o.use (·.uses))
  if w.config.rules.isEmpty then throw (.userError "mitos.toml has no [[rule]]")
  if let some t := took then IO.eprintln s!"mitos: {t.said w}"
  else unless w.lost.isEmpty do IO.eprintln s!"mitos: Not read: {reasons (w.lost.map (·.2))}"
  let js ← w.config.rules.mapM w.judge
  for j in js do IO.println (j.text (if o.all then 100000 else 5))
  -- A way that nobody follows can break `never`, and makes `must` no less true.
  let holding := js.filter fun j => j.verdict == .holds && !j.rule.never.isEmpty
  unless holding.isEmpty do (w.config.notFollowed.toList ++ w.notes (holding.flatMap (·.rule.never.flatMap w.find))).forM IO.println
  return if js.any (·.verdict == .broken) then 1 else if js.any (·.verdict == .unknown) then 3 else 0

end Cli.Commands
