module

import all Plugins.GoImport

/-! Optional diagnostic child for GoImportProfile.lean. Keep the normal worker small:
no general JSON library in this executable either. -/

private def tokenize (s : String) : Array Models.GoLex.Token :=
  (Models.GoLex.tokens s.toList).toArray

private def extract (ts : Array Models.GoLex.Token) : List Mitos.Observation :=
  (GoImport.scan ts 0 false).map Models.GoImport.observation

private theorem split_run (s : String) :
    extract (tokenize s) = GoImport.extractor.run s := rfl

-- Keep each pure computation on its own side of the clock read, even when inlining.
@[noinline] private def timed {α β : Type} (f : α → β) (x : α) : IO (β × Nat) := do
  let y := f x
  let t ← IO.monoNanosNow
  return (y, t)

-- IO glue for GoImport's fixed go.import wire shape, whose names need no escape. The parent
-- compares every byte with the real worker and refuses a mismatch.
private def printMark (o : Mitos.Observation) : IO Unit :=
  IO.println ("{\"fields\":[" ++ ",".intercalate (o.fields.map fun f =>
    "{\"len\":" ++ toString f.span.len ++ ",\"name\":\"" ++ f.name ++ "\",\"start\":" ++
      toString f.span.start ++ "}") ++ "],\"type\":\"go.import\"}")

public def main : IO UInt32 := do
  let entered ← IO.monoNanosNow
  let bytes ← (← IO.getStdin).readBinToEnd
  let received ← IO.monoNanosNow
  let some s := String.fromUTF8? bytes | return 3
  let decoded ← IO.monoNanosNow
  let (ts, lexed) ← timed tokenize s
  let (observations, scanned) ← timed extract ts
  for o in observations do printMark o
  (← IO.getStdout).flush
  let sent ← IO.monoNanosNow
  IO.eprintln s!"[{entered},{received},{decoded},{lexed},{scanned},{sent}]"
  return 0
