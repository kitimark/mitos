import Copies
import Unfolded
import Ran
import Outside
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
  let root := args.headD "."
  let p ← Project.load root
  for rel in rels do say [("rel", rel), ("read", true)]
  -- `sayNames` says each declaration, private and generated ones too. What has no name of its own, or is in a file that is not built, counts as its file.
  say [("listed", true)]
  let groups ← IO.mkRef ∅
  -- These do not need each other, and each looks at the whole project.
  let acts := Task.spawn fun _ => p.acts
  let unfolds := Task.spawn fun _ => p.unfolds
  let settings := Task.spawn fun _ => p.settings
  let ran := Task.spawn fun _ => let parsers := p.parsers; let runners := p.runners parsers; (parsers, runners, p.running runners)
  let files := (p.ordered.map fun (r, i) => Task.spawn fun _ => let u := p.file r i; (u, p.usages u)).map (·.get)
  let inLakefile ← gitFinds root #["grep", "--untracked", "-qF", useBackward, "--", "*lakefile.toml", "*lakefile.lean"]
  let silents := Task.spawn fun _ => p.silents files inLakefile
  let runs ← apart (p.sayRuns root (files.map (·.1)))
  -- The known words of each file that is not built.
  let written := p.texts.map fun _ code => (Std.HashSet.ofList (wordsIn code)).toList.filter p.byLast.contains
  let acts := acts.get
  -- The groups of files are said first and once, and after this nobody adds one.
  for i in [p.reads.size:p.nodes.size] do discard <| p.among groups i
  for (u, w) in files do if w.hidden then discard <| p.among groups u.i
  let broken ← (p.bad.zipIdx p.reads.size).mapM fun ((f, e), i) => apart do
    -- It can use the names that its text has, and those that act there. A file without a text can use every name.
    let near ← match p.texts[f]? with
      | some code =>
        let words := written.getD f []
        -- It also gets to what the other files write that are not built, and it can import some of them.
        let others := (reachOf p.imports i).toList.filterMap fun j => (p.nodes[j]?).bind fun n => written[n.1]?
        let start := (Std.HashSet.ofList (words ++ others.flatten)).toList.flatMap fun w => p.byLast.getD w []
        p.acted acts groups i start ((commandsOf (code.splitOn "\n").toArray).toList.map (·.2)) words
      | none => p.among groups i
    for rel in rels do say ([("rel", (rel : Json)), ("from", (f : Json)), ("hole", s!"{f} {e}")] ++ near)
  for t in broken do tell t
  tell runs
  let registered := acts.registered
  let (parsers, runners, running) := ran.get
  let signs := byStart (parsers.toList.flatMap (·.2) ++ tokensOfLeanText.splitOn "\n").eraseDups
  let (unfolds, settings, silents) := (unfolds.get, settings.get, silents.get)
  let given := p.given parsers signs (files.map (·.1))
  let (outside, takes) := (p.outside, p.takesOutside)
  let said ← files.mapM fun (u, w) => apart do
    let r := u.r
    p.sayNames u registered acts.noted
    p.sayQuiet silents u
    if w.hidden then
      let commands := u.commands.map (·.2)
      let near ← p.acted acts groups u.i (w.loose.toList.map (fun (n, _) => p.known.owner n.toName) ++ p.untold u w (commands.flatMap wordsOf)) commands
      for rel in rels do
        say ([("rel", (rel : Json)), ("from", (r.path : Json)),
          ("hole", s!"{r.path} has an example or a command, and it can use this without a name")] ++ near)
      for n in p.untold u w (wordsIn r.code checksOnly) do
        say [("rel", "names"), ("from", r.path), ("to", p.shown u n), ("hole", s!"{r.path} has the word {(n.components.getLast?.map toString).getD ""} in an example or a command, and Lean does not say what it is")]
    p.sayUnfolded acts unfolds u w
    p.saySettings settings u w
    p.sayRan acts runners running u
    p.sayOutside outside takes u
    let seen ← p.sayLinks u w
    p.sayGiven given u
    p.sayWritten parsers runners running signs u seen
    p.sayCopies u w seen
  for t in said do tell t
