import Lean
/-! What the compiled code runs, from the files of the compiler alone: IR, and the attributes export, extern, init.
runs <file with one base path for each module, without the ending> <from> <to>...   (or --stats) -/
open Lean IR
unsafe def entriesU {α β σ : Type} (ext : PersistentEnvExtension α β σ) (m : ModuleData) : Array α :=
  match m.entries.find? (·.1 == ext.name) with | some (_, xs) => unsafeCast xs | none => #[]
@[implemented_by entriesU] opaque entriesOf {α β σ : Type} (ext : PersistentEnvExtension α β σ) (m : ModuleData) : Array α
partial def uses (b : FnBody) (s : Array Name) : Array Name :=
  match b with
  | .vdecl _ _ (.fap c _) b | .vdecl _ _ (.pap c _) b => uses b (s.push c)
  | .vdecl _ _ _ b | .set _ _ _ b | .setTag _ _ b | .uset _ _ _ b | .sset _ _ _ _ _ b | .inc _ _ _ _ b | .dec _ _ _ _ b | .del _ b => uses b s
  | .jdecl _ _ v b => uses b (uses v s)
  | .case _ _ _ alts => alts.foldl (fun s a => uses a.body s) s
  | .ret _ | .jmp .. | .unreachable => s
def plain (n : Name) : Name := (privateToUserName? n).getD n
/-- the source function that a compiled name is a part of -/
def isPart (n t : Name) : Bool := t.isPrefixOf n || t.isPrefixOf (plain n)
def main (args : List String) : IO Unit := do
  let list :: from_ :: goals := args | throw (.userError "usage")
  let t0 ← IO.monoMsNow
  let mut g : Std.HashMap Name (Array (Name × String)) := {}
  let mut exports : Std.HashMap String Name := {}
  let mut externs : Array (Name × String) := #[]
  let mut inits : Array Name := #[]
  let mut n := 0
  let read (fs : List System.FilePath) : IO (Option ModuleData) := do
    let fs ← fs.filterM (·.pathExists)
    if fs.isEmpty then return none
    return (← readModuleDataParts fs.toArray).back?.map (·.1)
  for l in ← IO.FS.lines list do
    let some o ← read [l ++ ".olean", l ++ ".olean.server", l ++ ".olean.private"] | continue
    let i := (← read [l ++ ".ir.sig", l ++ ".ir"]).getD o
    n := n + 1
    for d in entriesOf declMapExt i do
      match d with
      | .fdecl f _ _ b _ => g := g.insert f ((uses b #[]).map (·, "runs"))
      | .extern f _ _ e => if let some s := (getExternEntryFor e `c).bind fun | .standard _ s => some s | _ => none then externs := externs.push (f, s)
    for (f, s) in entriesOf exportAttr.ext o do exports := exports.insert (toString s) f
    for a in [builtinInitAttr, regularInitAttr] do for (d, f) in entriesOf a.ext o do
      if f.isAnonymous then inits := inits.push d else
        g := g.insert d ((g.getD d #[]).push (f, "is made by its initializer")); inits := inits.push f
  let mut pairs := 0; let mut inC := 0
  for (f, s) in externs do
    match exports[s]? with
    | some t => pairs := pairs + 1; g := g.insert f ((g.getD f #[]).push (t, s!"has the C name {s}, which is"))
    | none => inC := inC + 1
  -- what an initializer puts into a reference: each global that it uses can lead to all that it uses
  let isRef : Std.HashSet Name := inits.foldl (init := {}) fun s f => s.insert f
  for f in inits do
    let us := g.getD f #[]
    if us.any fun (u, _) => (`ST.Prim.Ref).isPrefixOf u then
      for (u, _) in us do
        if (g.getD u #[]).any fun (_, w) => w == "is made by its initializer" then
          g := g.insert u ((g.getD u #[]).push (f, "can hold what this initializer puts there"))
  let _ := isRef
  -- a program runs each initializer of what it imports, before main
  g := g.insert `«before main» (inits.map (·, "runs before main"))
  let t1 ← IO.monoMsNow
  IO.eprintln s!"{n} modules, {g.size} compiled functions, {g.fold (fun s _ v => s + v.size) 0} edges, {pairs} extern with an export, {inC} extern in C only, {inits.size} initializers: {t1 - t0} ms"
  if from_ == "--stats" then return
  let starts := (g.toList.map (·.1)).filter (isPart · from_.toName)
  if starts.isEmpty then IO.println s!"nothing compiled is named {from_}"
  for goal in goals do
    let mut seen : Std.HashMap Name (Name × String) := {}
    let mut front := if goals.length > 0 && from_ == "main" then `«before main» :: starts else starts
    for s in front do seen := seen.insert s (.anonymous, "")
    let mut hit := none
    let mut cHoles := 0
    while !front.isEmpty && hit.isNone do
      let mut next := []
      for x in front do
        if isPart x goal.toName then hit := some x; break
        if !(g.contains x) then cHoles := cHoles + 1
        for (y, w) in g.getD x #[] do unless seen.contains y do seen := seen.insert y (x, w); next := y :: next
      front := next
    match hit with
    | none => IO.println s!"NO {from_} -> {goal} ({seen.size} compiled names reached, {cHoles} without a body here: C code or another module)"
    | some h =>
      let mut way := []; let mut x := h
      while x != .anonymous do
        let (p, w) := seen.getD x (.anonymous, ""); way := s!"{if w == "" then "" else w ++ " "}{plain x}" :: way; x := p
      IO.println s!"YES {from_} -> {goal}: {" / ".intercalate way}"
  IO.eprintln s!"questions: {(← IO.monoMsNow) - t1} ms"
