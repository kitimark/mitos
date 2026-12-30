import Copies
import Unfolded
import Ran
import Quiet
import Settings
import Runs

/-!
# What the compiled files of a Lean project say about who uses what

The compiled files (`.olean`) have every name in every type, value and proof, also those that a tactic put there. The
index (`.ilean`) has the names that the source writes, also those that the compiled files do not keep. A file without a
fresh build of either is a hole.

`mitos` builds this with the Lean of the project, because another Lean cannot read its compiled files.

This prints one line of JSON for each link, hole and name, as every reader does.
-/

set_option autoImplicit false

open Lean

def main (args : List String) : IO Unit := do
  let p ← Project.load (args.headD ".")
  for rel in rels do say [("rel", rel), ("read", true)]
  let groups ← IO.mkRef ∅
  let acts := p.acts
  -- The known words of each file that is not built.
  let written := p.texts.map fun _ text => (Std.HashSet.ofList (wordsIn text)).toList.filter p.byLast.contains
  for ((f, e), i) in p.bad.zipIdx p.reads.size do
    -- It can use the names that its text has, and those that act there. A file without a text can use every name.
    let near ← match p.texts[f]? with
      | some text =>
        let words := written.getD f []
        -- It also gets to what the other files write that are not built, and it can import some of them.
        let others := (reachOf p.imports i).toList.filterMap fun j => (p.nodes[j]?).bind fun n => written[n.1]?
        let start := (Std.HashSet.ofList (words ++ others.flatten)).toList.flatMap fun w => p.byLast.getD w []
        p.acted acts groups i start ((commandsOf ((bare text).splitOn "\n").toArray).toList.map (·.2)) words
      | none => p.among groups i
    for rel in rels do say ([("rel", (rel : Json)), ("from", (f : Json)), ("hole", s!"{f} {e}")] ++ near)
  let registered := acts.registered
  let unfolds := p.unfolds
  let parsers := p.parsers
  let runners := p.runners parsers
  let running := p.running runners
  let files := p.ordered.map fun (r, i) => let u := p.file r i; (u, p.usages u)
  p.sayRuns (args.headD ".") (files.map (·.1))
  let settings := p.settings
  let silents := p.silents files
  for (u, w) in files do
    let (r, i) := (u.r, u.i)
    p.sayNames u registered acts.noted
    p.sayQuiet silents u
    if w.hidden then
      let commands := u.commands.map (·.2)
      let near ← p.acted acts groups i (w.loose.toList.map (fun (n, _) => p.known.owner n.toName) ++ p.untold u w (commands.flatMap wordsOf)) commands
      for rel in rels do
        say ([("rel", (rel : Json)), ("from", (r.path : Json)),
          ("hole", s!"{r.path} has an example or a command, and it can use this without a name")] ++ near)
      for n in p.untold u w (wordsIn r.text checksOnly) do
        say [("rel", "names"), ("from", r.path), ("to", p.shown u n), ("hole", s!"{r.path} has the word {(n.components.getLast?.map toString).getD ""} in an example or a command, and Lean does not say what it is")]
    p.sayUnfolded acts unfolds u w
    p.saySettings settings u w
    p.sayRan acts runners running u
    let seen ← p.sayLinks u w
    p.sayWritten parsers runners running u seen
    p.sayCopies u w seen
