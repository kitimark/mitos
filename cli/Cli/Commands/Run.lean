module

public import Cli.Commands.Checks
public import Cli.Before
public import Cli.Run

public section

/-!
# `mitos run`
-/

namespace Cli.Commands

def run (args : List String) : IO UInt32 := do
  let o ← options ["--base", "--wait", "--stop", "--before"] args {}
  let root ← root
  if o.stop then
    IO.println (if (← stopRuns root) > 0 then "Stopped." else "Nothing runs.")
    dropBefore root
    return 0
  if let some c := o.before then
    unless o.names.isEmpty do throw (.userError "--before takes one command, in quotes")
    if runsNothing c then IO.println s!"NOTHING RAN for `{c}`, because it has no command."; return 3
    return match ← runBefore root (← o.base.getDM (defaultBase root)) c (o.wait * 60000) with | .passed => 0 | .failed => 1 | .unknown => 3
  let (commands, reply) ← if o.names.isEmpty then do
      let base ← o.base.getDM (defaultBase root)
      let fs ← changed root base
      if fs.isEmpty then IO.println (unchanged base); return 0
      let r ← answer root base fs
      pure (r.plan.all.map (·.run), some r)
    else pure (o.names, none)
  let more := reply.elim [] fun r => (if r.complete then [] else r.verdict 5) ++ r.unchecked 5 ++ r.notAbout
  if commands.isEmpty then
    let stuck := reply.any (!·.stuck.isEmpty)
    IO.println (if stuck then "NOTHING RAN, so nothing is known about these files." else "Nothing ran, because no check of mitos.toml needs these files.")
    for l in more do IO.println l
    return if !stuck && reply.all (·.complete) then 0 else 3
  let (nothing, some_) := commands.eraseDups.partition runsNothing
  let v := (← if some_.isEmpty then pure .unknown else runChecks root some_ (o.wait * 60000)).with nothing
  for c in nothing do IO.println s!"NOTHING RAN for `{c}`, because it has no command."
  if v == .passed then IO.println s!"PASSED on exactly these files: {commands.eraseDups.length} of {commands.eraseDups.length}."
  for l in more do IO.println l
  return match v with | .passed => if reply.all (·.complete) then 0 else 3 | .failed => 1 | .unknown => 3

end Cli.Commands
