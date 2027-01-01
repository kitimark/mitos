module

public import Ir.Run

public section

/-!
# A small reader for the tests, which speaks the contract

`mitos-cli-test --reader hides <the real reader> <root>` hands each question on and leaves out what the real one says that it does not know.
-/

namespace CliTest.Speak
open Ir Std
open Cli.Codec (encode decode writeNat)

/-- The next question, or `none` at the end. -/
private partial def next (h : IO.FS.Stream) : IO (Option Ask) := do
  let rec size (n k : Nat) : IO (Option Nat) := do
    let b ← h.read 1
    if b.size == 0 then return none
    let x := b[0]!.toNat
    if x < 128 then return some (n + x * k) else size (n + (x - 128) * k) (k * 128)
  let some n ← size 0 1 | return none
  let rec all (b : ByteArray) : IO ByteArray := do
    if b.size ≥ n then return b
    let c ← h.read (n - b.size).toUSize
    if c.size == 0 then throw (.userError "the question is cut") else all (b ++ c)
  return decode ask (← all .empty)

/-- Answer until nobody asks any more. -/
partial def serve (answer : Ask → IO Say) : IO _root_.Unit := do
  let (i, o) := (← IO.getStdin, ← IO.getStdout)
  let rec go : IO _root_.Unit := do
    match ← next i with
    | none | some .stop => return
    | some q =>
      let b := encode say (← try answer q catch e => pure (.failed (toString e)))
      o.write (writeNat b.size .empty ++ b); o.flush
      go
  go

/-- The unit without what its reader does not know. -/
def hide (u : Ir.Unit) : Ir.Unit :=
  { u with gaps := [], steps := u.steps.filter fun | .dark .. | .is _ .any => false | _ => true }

def hides (real root : String) : IO _root_.Unit := do
  let p ← start real [root] root
  try serve fun q => do return match ← p.send q with | .read us => .read (us.map hide) | s => s
  finally p.stop

/-- Somebody saves the text in `.git/less` as `a.go` right before the reader starts, and what was there again before `mitos` hears what it read. -/
def edits (real root : String) : IO _root_.Unit := do
  let (file, less) := (System.FilePath.mk root / "a.go", System.FilePath.mk root / ".git" / "less")
  let whole ← IO.FS.readFile file
  let first ← less.pathExists
  if first then IO.FS.rename less file
  let p ← start real [root] root
  try serve fun q => do
    let s ← p.send q
    if first && q matches .read _ then IO.FS.writeFile file whole
    return s
  finally p.stop

/-- A reader that says only the first of the questions that each unit rests on. -/
def forgets (real root : String) : IO _root_.Unit := do
  let p ← start real [root] root
  try serve fun q => do return match ← p.send q with | .read us => .read (us.map fun u => { u with asked := u.asked.take 1 }) | s => s
  finally p.stop

end CliTest.Speak
