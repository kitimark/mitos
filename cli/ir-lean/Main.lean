import Run
import Lines

/-!
# What the compiled files of a Lean project say about who uses what

The compiled files have each name in each type, value and proof, also those that a tactic put there. The index has the names that the source writes. Lean parses each source
again, so the syntax of a declaration is known. A file without a fresh build is a gap. `mitos` builds this with the Lean of the project, because another Lean cannot read its files.
-/

set_option autoImplicit false

open Lean

/-- The signs of each syntax of the project, to find it in a source that is not built. -/
partial def signsIn (e : Expr) : List String := match e with
  | .app f a =>
    if e.getAppFn.constName?.any fun n => ["symbol", "nonReservedSymbol", "unicodeSymbol"].contains (lastOf n) then
      (e.getAppArgs.toList.filterMap fun x => match x.cleanupAnnotations with | .lit (.strVal s) => some s.trimAscii.copy | _ => none).filter (· != "")
    else signsIn f ++ signsIn a
  | .lam _ _ b _ | .mdata _ b => signsIn b
  | _ => []

def signsOf (p : Project) : List (Name × List String) := p.mods.toList.flatMap fun m => m.data.constants.toList.filterMap fun c =>
  if !isParserType c.type then none else (c.value? (allowOpaque := true)).map fun v => (c.name, signsIn v)

def useBackward : String := "useBackward"

unsafe def main (args : List String) : IO Unit := do
  let root := (← IO.FS.realPath (args.headD ".")).toString
  let timed := (← IO.getEnv "IR_TIME").isSome
  let last ← IO.mkRef (← IO.monoMsNow)
  let step (what : String) : IO Unit := do
    let now ← IO.monoMsNow
    if timed then IO.eprintln s!"{what}: {now - (← last.get)} ms"
    last.set now
  -- Lean without a module: its own signs are there.
  let bare ← mkEmptyEnvironment
  let l ← load root step
  step "sources"
  -- Each core looks at the same things. Lean counts who has them, and the cores would wait for each other, so it stops to count.
  let p ← Runtime.markPersistent (← Project.of bare root l)
  step "project"
  let mut always := false
  for f in l.files do if f.endsWith "lakefile.toml" || f.endsWith "lakefile.lean" then always := always || ((← textOf root f).getD "" |>.splitOn useBackward).length > 1
  let weak := p.mods.map fun m => always || (m.text.splitOn useBackward).length > 1
  let r ← Runtime.markPersistent (p.registry fun i => weak.getD i false)
  step s!"registry, {r.entries.size} entries"
  let registered := Std.HashSet.ofArray (r.entries.map (·.name))
  let runs ← Runtime.markPersistent (p.runs (← nativeWords root))
  step "runs"
  let signs ← Runtime.markPersistent (if p.bad.isEmpty then [] else signsOf p)
  let out ← IO.getStdout
  out.putStr (Lines.start (Std.HashSet.ofList (← asked.get)).toList)
  -- A few files at a time, so that what is said of one is gone when the next ones come.
  let all := (Array.range p.mods.size).map (Sum.inl ·) ++ (Array.range p.bad.size).map (Sum.inr ·)
  for k in [0:all.size:64] do
    let tasks ← (all.extract k (k + 64)).mapM fun x => IO.asTask do match x with
      | .inl i => return Lines.unit (← p.said r registered p.mods[i]! runs[i]!)
      | .inr k => return Lines.unit (p.saidBad r signs k)
    for t in tasks do out.putStr (← IO.ofExcept t.get)
  step "said"
  out.flush
  -- The environments are never freed, so there is nothing to wait for.
  IO.Process.exit 0
