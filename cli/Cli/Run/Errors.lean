module

public import Init.Data.String

public section

/-!
# The first errors of a log
-/

namespace Cli

private def plain (s : String) : String := Id.run do
  let mut out := ""
  let mut inside := false
  for c in s.toList do
    if c == '\x1b' then inside := true
    else if inside then inside := !c.isAlpha
    else out := out.push c
  return out

private def marks (l : String) : Bool :=
  let has (p : String) := (l.splitOn p).length > 1
  let t := l.trimAscii.copy
  has "error:" || has "error[" || has "Error:" || has "panic:" || has "PANIC" || has "fatal:" || t.startsWith "FAIL" || t.startsWith "--- FAIL" || t.startsWith "Traceback"

/-- What a build tool says after the errors themselves. -/
private def echoes (l : String) : Bool :=
  ["error: build failed", "error: Lean exited", "error: some build steps failed", "error: recipe for target"].any (l.trimAscii.copy.startsWith ·)

/-- What went well, and what only a program reads. -/
private def noise (l : String) : Bool := ["trace:", "ok ", "✔", "::group::", "::endgroup::"].any (l.startsWith ·)

/-- The first errors of a log with the lines below them. If none is found, its last lines, because those are something. -/
def firstErrors (log : String) (room : Nat := 12) : List String := Id.run do
  let all := ((log.splitOn "\n").map plain).filter fun l => !l.trimAscii.isEmpty && !noise l
  let hits := all.filter marks
  let real := hits.filter (!echoes ·)
  let short (l : String) := if l.length > 200 then (l.take 200).copy ++ " …" else l
  if hits.isEmpty then
    return if all.isEmpty then ["it printed nothing"] else "no line looks like an error; the last ones are:" :: (all.drop (all.length - (room - 2))).map short
  if real.isEmpty then return (all.drop (all.length - room)).map short
  let mut out := #[]
  let mut shown := 0
  let mut below := 0
  for l in all do
    if out.size ≥ room then break
    if marks l && !echoes l then
      out := out.push (short l); shown := shown + 1; below := 4
    else if below > 0 && !echoes l then
      out := out.push (short l); below := below - 1
  return out.toList ++ if real.length > shown then [s!"… and {real.length - shown} more"] else []

#guard firstErrors "✔ a\nerror: x.lean:1:2: bad\n  got 1\ntrace: long\nerror: Lean exited with code 1\nerror: build failed" == ["error: x.lean:1:2: bad", "  got 1"]
#guard firstErrors "\x1b[31mFAIL\x1b[0m a" == ["FAIL a"]
#guard firstErrors "FAIL b\n  got 1\nok   c" == ["FAIL b", "  got 1"]
#guard firstErrors "" == ["it printed nothing"]
#guard firstErrors "one\ntwo" == ["no line looks like an error; the last ones are:", "one", "two"]
#guard (firstErrors ("\n".intercalate ((List.range 40).map fun i => s!"error: {i}"))).getLast? == some "… and 28 more"

end Cli
