import Steps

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

/-- All that the answers need. It stays for as long as the reader runs. What is said of one file goes as soon as it is written. -/
structure Ready where
  p : Project
  r : Registry
  registered : Std.HashSet Name
  runs : Array (Array Ir.Ref × Array Ir.Gap)
  signs : List (Name × List String)
  /-- What is said of one file rests on all others: another file can have the same name, or register something. So each unit asks for the text of its file, and this. -/
  all : List Ir.Question
  /-- A source in another language has a C name of something in the project. Only then a value can go to code in another language, and the steps say which. -/
  meets : Bool

/-- What everything here rests on. Sources and what Lake says of each build are many, so one number stands for their names and texts. Each other
question of this run is asked as it is, also about a file that Git ignores, such as a manifest. -/
def allOf (l : Loaded) (known : List String) (asked : List Ir.Question) : List Ir.Question :=
  let quoted (s : String) : String := "'" ++ s.replace "'" "'\\''" ++ "'"
  let builds := " ".intercalate <| l.packages.map fun p => quoted (if p == "" then ".lake/build/lib/lean" else s!"{p}/.lake/build/lib/lean")
  -- Git does not list a source that it ignores and that another one imports.
  let more := (l.files.filter (!(Std.HashSet.ofList known).contains ·)).map quoted
  let sources := " ".intercalate (("lean" :: native).map fun e => quoted s!"*.{e}")
  let list := s!"git ls-files -z --cached --others --exclude-standard -- {sources}; find {builds} -name '*.trace' -print0" ++
    if more.isEmpty then "" else s!"; printf '%s\\0' {" ".intercalate more}"
  let counted := Std.HashSet.ofList l.files
  let many (q : Ir.Question) : Bool := match q with
    | .file f => counted.contains f || f.endsWith ".trace" || native.any fun e => f.endsWith s!".{e}"
    | .there f => counted.contains f || (f.splitOn ".lake/build/lib/lean/").length > 1
    | _ => false
  .command ["sh", "-c", s!"\{ \{ {list}; } | sort -zu | xargs -0 cksum; find {builds} | sort; } 2>/dev/null | cksum"] :: (Std.HashSet.ofList (asked.filter (!many ·))).toList

unsafe def Ready.of (root : String) : IO Ready := do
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
  let p ← Project.of bare root l
  step "project"
  let mut always := false
  for f in l.files do if f.endsWith "lakefile.toml" || f.endsWith "lakefile.lean" then always := always || ((← textOf root f).getD "" |>.splitOn useBackward).length > 1
  let weak := p.mods.map fun m => always || (m.text.splitOn useBackward).length > 1
  -- Each core looks at the same things. Lean counts who has them, and the cores would wait for each other, so it stops to count.
  let p ← Runtime.markPersistent p
  let r := p.registry fun i => weak.getD i false
  let words ← nativeWords root
  let out : Ready := {
    p, r, all := allOf l (← listed root #["*.lean", "lakefile.toml", "*/lakefile.toml"]) (← asked.get), registered := .ofArray (r.entries.map (·.name)), runs := p.runs words, signs := if p.bad.isEmpty then [] else signsOf p
    meets := p.mods.any fun m => let t := tiedIn m; (t.externs.flatMap (·.2) ++ t.exports.map (·.1)).any fun c => words.any fun (_, ws) => ws.contains c }
  let out ← Runtime.markPersistent out
  step s!"registry, {r.entries.size} entries, and what runs"
  return out

def Ready.names (x : Ready) : Array String := x.p.mods.map (·.path) ++ x.p.bad.map (·.1)

def Ready.unit (x : Ready) (i : Nat) : IO Ir.Unit := do
  let some m := x.p.mods[i]? | return (x.p.saidBad x.r x.signs (i - x.p.mods.size)).packed
  let u ← x.p.said x.r x.registered m (x.runs.getD i default)
  return if x.meets then x.p.ran m u.packed else u.packed

/-- Each of these on a core, a few at a time. -/
def inParts {α β : Type} [Inhabited α] (xs : Array α) (f : α → IO β) (act : β → IO Unit) : IO Unit := do
  for k in [0:xs.size:64] do
    let tasks ← (xs.extract k (k + 64)).mapM fun x => IO.asTask (f x)
    for t in tasks do act (← IO.ofExcept t.get)

/-- A word that a unit has: the last part of each name that it writes or uses. -/
def Ready.words (x : Ready) (i : Nat) : IO (Std.HashSet String) := do
  let u ← x.unit i
  return .ofArray (u.decls.map (·.name.word) ++ u.refs.map (·.dst.word))

unsafe def main (args : List String) : IO Unit := do
  let root ← wholeOf (args.headD ".")
  let (input, output) := (← IO.getStdin, ← IO.getStdout)
  let say (x : Ir.Say) : IO Unit := do output.write (Ir.message x); output.flush
  let ready ← IO.mkRef (none : Option Ready)
  let get : IO Ready := do
    if let some x ← ready.get then return x
    let x ← Ready.of root
    ready.set (some x)
    return x
  repeat
    let some ask ← Ir.receive input | break
    if ask matches .stop then break
    try
      let x ← get
      let place := Std.HashMap.ofList x.names.toList.zipIdx
      match ask with
      | .index => say (.units x.names.toList (Std.HashSet.ofList (← asked.get)).toList)
      | .having words =>
        let mut rows := #[]
        for i in Array.range x.names.size do rows := rows.push (x.names[i]!, ← IO.asTask (x.words i))
        let found ← rows.mapM fun (n, t) => return (n, ← IO.ofExcept t.get)
        say (.having (found.toList.map fun (n, all) => (n, words.filter all.contains)))
      | .read units =>
        let out ← IO.mkRef #[]
        inParts ((units.filterMap (place[·]?)).toArray) (fun i => x.unit i) fun u => out.modify (·.push (u, .file u.name :: x.all))
        say (.read (← out.get).toList)
      | .stop => pure ()
    catch e => say (.failed (toString e))
  output.flush
  -- The environments are never freed, so there is nothing to wait for.
  IO.Process.exit 0
