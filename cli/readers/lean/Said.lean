import Left

/-! # What this reader says of one file, but for what runs -/

set_option autoImplicit false

open Lean Registered

/-- Whether something other than Lean's own code can run for this syntax, and not only write other syntax. -/
def Project.isForeign (p : Project) (r : Registry) (m : Source) (k : Name) : Bool :=
  if p.own k then r.computing.contains k else
  r.taken.contains k || (r.byKind.getD k #[]).any (fun e => (p.below.getD m.i {}).contains e.file && e.ext != Elab.macroAttribute.ext.ext.name) ||
    !(`Lean).isPrefixOf k && (m.env.getModuleIdxFor? k).any fun i => !isOfLean (m.env.header.moduleNames.getD i .anonymous)

structure Saying where
  refs : Array Ir.Ref := #[]
  gaps : Array Ir.Gap := #[]
  seen : Std.HashSet (Name × Name) := {}
  deriving Inhabited

abbrev Say := StateM Saying

def place (p : Project) (m : Source) (n : Name) (line : Option Nat := none) : String :=
  match line, m.spans[n]?, p.known[n]? with
  | some l, _, _ => s!"{m.path}:{l}"
  | none, some d, _ => s!"{m.path}:{d.range.pos.line}"
  | none, none, some (f, l) => s!"{f}:{l}"
  | none, none, none => m.path

def link (p : Project) (m : Source) (how : String) (a b : Name) (line : Option Nat := none) (again : Bool := false) : Say Unit := do
  let (a, b) := (p.owner a, p.owner b)
  if a == b || !p.own b || !again && (← get).seen.contains (a, b) then return
  modify fun s => { s with seen := s.seen.insert (a, b), refs := s.refs.push ⟨p.name m.i a, p.name m.i b, how, place p m a line⟩ }

/-- With no name in `to` nothing is missing. -/
def gap (p : Project) (m : Source) (src : Ir.Name) (to : List Name) (why : String) (inAll : String := "") : Say Unit := do
  unless to.isEmpty do modify fun s => { s with gaps := s.gaps.push { src, dst := (Std.HashSet.ofList to).toList.map (p.name m.i), why, inAll := if inAll == "" then "" else s!"{m.path} {inAll}" } }

def unfolds : String := "can have an instance that Lean unfolds, and then nothing says so"

/-- Whether `a` stands above `b`. Nothing uses what stands below it in its file. -/
def isAbove (m : Source) (a b : Name) : Bool := match m.spans[a]?, m.spans[b]? with
  | some x, some y => x.range.pos.lt y.range.pos
  | _, _ => true

section
variable (p : Project) (r : Registry) (h : Here)

def sayUses : Say Unit := do
  let mut linked : Std.HashSet (Name × Name × String) := {}
  for c in h.m.data.constants do
    let src := p.owner c.name
    for (rel, d) in p.usesOf c do
      if p.own d then
        let dst := p.owner d
        if dst != src && !linked.contains (src, dst, rel) then
          linked := linked.insert (src, dst, rel)
          link p h.m rel src dst ((h.uses.inside[(src, d)]?).orElse fun _ => h.uses.inside[(src, dst)]?) true
  -- What the source names and the compiled files do not keep.
  for ((src, d), l) in h.uses.inside do link p h.m "names" src d (some l)
  let mut once : Std.HashSet Name := {}
  let spans := h.m.spans.toList.filter fun (n, _) => p.known.contains n
  for (d, at_) in h.uses.loose do
    let dst := p.owner d
    -- What stands in a declaration is its own, as a name in a comment of Verso.
    for (n, s) in spans do if !at_.lt s.range.pos && at_.lt s.range.endPos && !(plain n).isPrefixOf (plain dst) then link p h.m "names" n dst (some at_.line)
    if p.own d && !once.contains dst then
      once := once.insert dst
      modify fun s => { s with refs := s.refs.push ⟨fileName h.m.path, p.name h.m.i dst, "names", s!"{h.m.path}:{at_.line}"⟩ }

/-- The attributes that a piece of a source gives: the name in `@[mine]`, or the first word of a syntax such as `@[mine 3]`. -/
partial def attributesIn (stx : Syntax) : List Name :=
  if stx.isOfKind ``Parser.Term.attrInstance then
    if stx[1].isOfKind ``Parser.Attr.simple then [stx[1][0].getId.eraseMacroScopes] else
      (stx[1].getArgs.toList.head?.bind fun x => match x with | .atom _ a => some (a.trimAscii.copy.toName) | .ident _ _ n _ => some n.eraseMacroScopes | _ => none).toList
  else stx.getArgs.toList.flatMap attributesIn

/-- Whoever has an attribute of the project runs what registers it. -/
def sayAttributes : Say Unit := do
  if r.attributes.isEmpty then return
  let mut held : Std.HashSet (Nat × Nat) := {}
  for (n, c) in h.within.toList do
    held := held.insert (c.first.line, c.first.column)
    for a in attributesIn c.stx do for f in r.attributes.getD a [] do if p.can h.m.i f then link p h.m "runs" n f
  for c in h.cmds do unless held.contains (c.first.line, c.first.column) do
    for a in attributesIn c.stx do for f in r.attributes.getD a [] do if p.can h.m.i f then
      modify fun s => { s with refs := s.refs.push ⟨fileName h.m.path, p.name h.m.i f, "runs", s!"{h.m.path}:{c.first.line}"⟩ }

/-- A declaration `names` each syntax that it is written with, a syntax `runs` its programs, and a program `names` what it quotes. -/
def saySyntax : Say Unit := do
  let i := h.m.i
  for n in h.named do
    let w : Wrote := (h.wrote[n]?).getD {}
    for k in w.kinds do
      if p.own k && !(h.within[n]?.any fun c => (h.m.spans[p.owner k]?).any fun s => p.home i k == i && c.holds s.range.pos) then link p h.m "names" n k
  -- A command that declares nothing belongs to the file.
  let mine := Std.HashSet.ofList (h.within.toList.map fun (_, c) => (c.first.line, c.first.column))
  let mut once : NameSet := {}
  for c in h.cmds do unless mine.contains (c.first.line, c.first.column) do
    for k in (wroteIn h.map (p.isForeign r h.m) c.stx).kinds do if p.own k && !once.contains k then
      once := once.insert k
      modify fun s => { s with refs := s.refs.push ⟨fileName h.m.path, p.name i (p.owner k), "names", s!"{h.m.path}:{c.first.line}"⟩ }
  for e in r.byFile.getD i #[] do for k in e.kinds do if p.own k then link p h.m "runs" k e.name
  for c in h.m.data.constants do
    let n := p.owner c.name
    if n == c.name then
      for q in r.quotes.getD n [] do if p.own q then link p h.m "names" n q
      gap p h.m (p.name i n) ((r.texts.getD n []).filter (· != n)) s!"{p.shown i n} can look up a name that it has as a text"

/-- Whether a tactic can have run for it. A definition can have a proof inside, and an argument can have a tactic as its default. -/
def canProve (w : Wrote) (terms : Std.HashSet Name) (foreign : Bool) : Bool :=
  foreign || w.kinds.any r.proving.contains || w.kinds.contains ``Parser.Term.byTactic || w.kinds.contains ``Parser.Term.byTactic' || terms.any fun t =>
    t == ``GetElem.getElem || t == ``WellFounded.fix || (lastOf t).startsWith "_proof_" || if p.own t then r.auto.contains t else (h.m.env.find? t).any fun c => hasAuto c.type

/-- Names with an attribute for one file or section, or with one that Lean does not have: it can keep them where only this file finds them. No compiled file says that. -/
def localNames : List (Name × Cmd) := Id.run do
  let mut out := []
  for c in h.cmds do
    let isForeign (x : Syntax) : Bool := x.isOfKind ``Parser.Term.attrInstance && !(`Lean).isPrefixOf x[1].getKind
    if (c.stx.find? fun x => x.isOfKind ``Parser.Term.local || isForeign x).isNone then continue
    for (n, at_) in h.uses.loose do if c.holds at_ && p.own n then out := (p.owner n, c) :: out
    for (n, s) in h.m.spans do if c.holds s.range.pos && p.known.contains n then out := (n, c) :: out
  return out

/-- The instances of them, each with whether it is a coercion. -/
def localInstances : List (Name × Bool) :=
  let isCoercion (n : Name) : Bool := r.instances.getD n false || ((h.m.find? n).bind fun c => goalOf h.m.env c.type).any fun (c, _) => coercions.contains c
  ((localNames p h).filter fun (_, c) => (c.stx.find? fun x => x.isOfKind ``Parser.Command.instance || x.isOfKind ``Parser.Attr.instance).isSome).map fun (n, _) => (n, isCoercion n)

def sayHidden (around : Around) : Say Unit := do
  let i := h.m.i
  let locals := localInstances p r h
  let coercions := around.coercions ++ (locals.filter (·.2)).map (·.1)
  -- What an attribute gives to this file or section alone is in no compiled file, as `attribute [local simp] f_eq`. Each acts from its command on.
  let alone := (localNames p h).filterMap fun (n, c) =>
    let program := (h.m.find? n).any fun i => (headsOf h.m.env i.type 0).any fun x => (lastOf x).endsWith "improc"
    if r.byRfl.contains n then some (n, c, "a simp theorem that holds by rfl") else if program then some (n, c, "a simproc") else none
  let types := h.m.data.constants.toList.filterMap fun c => if c matches .inductInfo _ then (h.m.spans[c.name]?).map (·.range) else none
  let left := Std.HashMap.ofList (coercions.map fun n => (n, leftOf h.m n))
  let places : Thunk (NameMap (List Position)) := .mk fun _ => h.m.written (left.fold (fun s _ l => l.all.foldl (·.insert ·) s) {})
  let parts : Thunk (Std.HashMap Name (List ConstantInfo)) := .mk fun _ => h.m.data.constants.foldl (init := {}) fun s c => s.alter (p.owner c.name) fun l => some (c :: l.getD [])
  for d in h.named do
    -- A later file can have a part of `f` that Lean made there, such as `f.eq_1`. What was hidden in `f` is said where `f` is.
    unless h.m.spans.contains d do continue
    let w := (h.wrote[d]?).getD {}
    let src := p.name i d
    let terms := h.terms.getD d {}
    let foreign := w.kinds.any (p.isForeign r h.m)
    let prove := canProve p r h w terms foreign
    -- An option that is set for it, or for all below.
    for c in (h.within[d]?).toList do
      let isOption (o : Name) : Bool := p.own o && (h.m.find? o).any (·.type.getAppFn.isConstOf ``Lean.Option)
      for (o, _) in c.options do if isOption o then gap p h.m src [o] s!"{h.m.path} sets the option {p.shown i o} above it, and Lean does not say if that changes something"
      for x in c.stx.topDown do if (lastOf x.getKind) == "set_option" && isOption x[1].getId then link p h.m "names" d x[1].getId
    if foreign then
      gap p h.m src ((p.untold h w).filter (· != d)) s!"{p.shown i d} can run an elaborator or a macro of the project, and Lean does not say which name that looked up"
      if w.here.any r.searching.contains then gap p h.m src ((p.near i).filter (· != d)) s!"{p.shown i d} can run an elaborator or a macro of the project, and Lean does not say which declarations that looked through"
    -- It can have run each name that Lean finds by itself, and not only put it into a term.
    if w.kinds.any fun k => r.evaluating.contains k || !p.own k && p.isForeign r h.m k then
      let start := terms.toList.filter p.own ++ w.kinds.toList.filter p.own
      let acting := (r.always.get ++ actsIn (r.also (start.map p.owner) [])).filter fun n => n != d && !terms.contains n && p.can i n && isAbove h.m n d
      gap p h.m src acting s!"{p.shown i d} can run an elaborator or a macro of the project, and Lean does not say which code that ran"
    -- An instance that a type derives has all that it uses. For a definition it is a copy of the one of another type.
    let ofType := (h.m.spans[d]?).any fun s => types.any fun t => t.pos.lt s.range.pos && !t.endPos.lt s.range.endPos
    let derived := r.instances.contains d && (h.within[d]?).any fun c => (c.stx.find? (·.isToken "deriving")).isSome
    let isCopy := derived && !ofType || w.words.contains "inferInstanceAs"
    -- A syntax of Lean for which the project has a program too. One of its own leads there by itself.
    let called := r.called p i (w.kinds.toList.filter fun k => !p.own k) []
    for e in called do if e.silent && e.name != d then gap p h.m src [e.name] s!"{p.shown i e.name} is registered in {plain e.ext}, and Lean does not say for which declaration something took it from there"
    let quiet := around.quiet.filter fun e => e.name != d && isAbove h.m e.name d && (!e.byTactic || prove) && (!e.foreign || foreign || prove && around.library) &&
      (e.ext != derivesBy || derived)
    let instances := ((if isCopy then around.copied ++ locals.map (·.1) else []) ++ coercions).filter fun n => n != d && isAbove h.m n d
    if prove then for (n, c, what) in alone do
      if n != d && h.m.spans[d]?.any fun s => c.first.lt s.range.pos then gap p h.m src [n] s!"{p.shown i n} is {what}, and simp leaves no trace of it" s!"can use {what}, and simp leaves no trace of it"
    if quiet.isEmpty && instances.isEmpty then continue
    let start := terms.toList.filter p.own |>.map p.owner |>.filter (· != d)
    let written := (h.uses.inside.toList.filter fun ((a, _), _) => a == d).map fun ((_, n), _) => p.owner n
    let also := r.also (start ++ written) []
    let acts (n : Name) : Bool := r.before.get.known.contains (.act n) || also.contains (.act n)
    -- Only the project can have a handler for a class of its own. If it has one registration, and that names this class and no other one, it made the instance.
    let cls := r.classOf.getD d .anonymous
    let handler : Option Name := match (quiet.filter (·.ext == derivesBy)).toList with
      | [e] => if derived && p.own cls && e.classes == [cls] then some e.name else none
      | _ => none
    if let some f := handler then link p h.m "runs" d f
    let outer := ((h.within[d]?).map fun c => if derived then wroteIn h.map (p.isForeign r h.m) c.stx else w).getD w
    for e in quiet do
      if some e.name != handler && (acts e.name || e.words.any outer.words.contains) then
        let t := p.shown i e.name
        let (why, inAll) := if e.ext == derivesBy then (s!"{p.shown i d} can be made by a deriving handler of the project, and Lean does not say by which", "")
          else if e.byTactic then
            let what := if e.isProof then "a simp theorem that holds by rfl" else "a simproc"
            (s!"{t} is {what}, and simp leaves no trace of it", s!"can use {what}, and simp leaves no trace of it")
          else if e.ext == `Lean.Meta.unificationHintExtension then (s!"{p.shown i d} {unfolds}", unfolds)
          else (s!"{t} is registered in {plain e.ext}, and Lean does not say for which declaration something took it from there",
            s!"can use what is registered in {plain e.ext}, and Lean does not say for which declaration something took it from there")
        gap p h.m src [e.name] why inAll
    -- What a coercion leaves can only get lost in a proof, or in a type that is written for a term, as in `(x : t)`.
    let keeps := ![``Parser.Term.byTactic, ``Parser.Term.show, ``Parser.Term.typeAscription, `Lean.calc].any w.kinds.contains
    let leftBy (n : Name) := (left.getD n {}).all
    let isGone (n : Name) : Bool := keeps && !isCopy && !(leftBy n).isEmpty && !(leftBy n).any terms.contains
    let names := instances.filter fun n => !isGone n && (acts n || locals.any (·.1 == n))
    -- In a plain declaration what they leave can be counted.
    let text := (h.within[d]?).bind fun c => let s := Cmd.inner c.stx; if s.isOfKind ``Parser.Command.declaration && keeps && !isCopy && !derived && !foreign && !w.kinds.any p.own then some s else none
    let used (n : Name) : Used := match text with
      | some stx => if (leftBy n).isEmpty then .unknown else
        usedIn p ((parts.get[d]?).getD []) h.map places.get r.defaults.get d stx (left.getD n {}) (coercions.all fun m => m == n || let l := leftBy m; !l.isEmpty && !l.any (leftBy n).contains)
      | none => .unknown
    let judged := names.map fun n => (n, used n)
    for (n, u) in judged do if u == .yes then link p h.m "computes" d n
    let names := (judged.filter (·.2 != .no)).map (·.1)
    unless names.isEmpty do
      -- What an instance asks for can be unfolded with it.
      let mut asks := Std.HashSet.ofList (names.flatMap fun n => r.spare.getD n [])
      let mut more := !asks.isEmpty
      while more do
        let next := around.copied.foldl (init := asks) fun s n => if s.contains (r.classOf.getD n .anonymous) then s.insertMany (r.spare.getD n []) else s
        (asks, more) := (next, next.size > asks.size)
      let asked := if asks.isEmpty then [] else around.copied.filter fun n => asks.contains (r.classOf.getD n .anonymous) && n != d && acts n && !names.contains n
      gap p h.m src ((judged.filter (·.2 == .unknown)).map (·.1) ++ asked) s!"{p.shown i d} {unfolds}" unfolds

/-- Code that Lean checked and forgot. -/
def sayForgotten : Say Unit := do
  let i := h.m.i
  if h.silent.isEmpty then return
  -- Nothing of such a command is kept, so each name in it counts that the index does not have.
  let w := h.silent.foldl (fun w c => w.add (wroteIn h.map (fun _ => true) c.stx)) {}
  let inside (at_ : Position) : Bool := h.silent.any (·.holds at_)
  let told := (h.uses.loose.toList.filter fun (n, at_) => inside at_ && p.own n).map fun (n, _) => p.owner n
  let untold := p.untold h w
  let src := fileName h.m.path
  gap p h.m src (((localNames p h).map (·.1)) ++ p.acting r i (told ++ untold) w.kinds.toList w.words.toList) s!"{h.m.path} has an example or a command, and it can use this without a name"
  if (w.here.any fun k => r.searching.contains k || h.m.looksThrough k) || told.any r.looking.contains then gap p h.m src (p.near i) s!"{h.m.path} has a command that looks through all declarations"
  for n in untold do gap p h.m src [n] s!"{h.m.path} has the word {lastOf n} in an example or a command, and Lean does not say what it is"

/-- An attribute such as `@[to_additive b]` on `a` makes `b` a copy of `a`, and nothing in `b` says so. But Lean gives `b` the place of the attribute. So a declaration that is
written inside of another one depends on it, and one that is written in a command depends on what that command names. One that says nothing of its origin could come from each
one of its file. -/
def sayCopies : Say Unit := do
  let placed := h.m.spans.toList.filterMap fun (n, d) => if p.known.contains n then some (n, d.range.pos, d.range.endPos) else none
  let sorted := (placed.toArray.qsort fun (_, a, b) (_, c, d) => a.lt c || (a == c && d.lt b)).toList
  -- The ones that are around the next one, from the inside out.
  let mut around : List (Name × Position × Position) := []
  for (n, a, b) in sorted do
    around := around.dropWhile fun (_, _, e) => e.lt b
    for (m, c, e) in around do
      -- The parts of a type say themselves what they need. They are written inside of it, and a copy only has a name below it.
      let isPart := around.any fun (t, c, e) => t == n.getPrefix && t != m && !(c == a && e == b)
      -- A helper such as `m.go` is one too, but it stands behind the name of `m`, and an attribute stands before it.
      let isHelper := (plain m).isPrefixOf (plain n) && (h.m.spans[m]?.all fun s => s.selectionRange.pos.lt a)
      unless (c == a && e == b) || isHelper || isPart do link p h.m "states" n m
    around := (n, a, b) :: around
  for c in h.cmds do
    unless declaring.contains (Cmd.inner c.stx).getKind do
      for (n, a, _) in placed do if c.holds a then
        for (d, at_) in h.uses.loose do
          if c.holds at_ && p.own d && !(plain n).isPrefixOf (plain (p.owner d)) then link p h.m "states" n d
  -- A public part of a private declaration has the name without the module.
  let users := Std.HashSet.ofList (h.m.spans.toList.map fun (n, _) => plain n)
  for c in h.m.data.constants do
    -- Nobody writes a name with `_@` in it, or one that Lean makes for itself, such as `_proof_1`.
    if p.known.contains (p.owner c.name) || h.m.spans.contains c.name || c.name.hasMacroScopes || ((toString c.name).splitOn "_@").length > 1 ||
      (c.name :: prefixes c.name).any (·.isInternalDetail) then continue
    let uses := (p.usesOf c).map fun (_, d) => plain d
    unless (prefixes (plain c.name)).any fun n => uses.contains n || users.contains n do
      gap p h.m (p.name h.m.i c.name) (placed.map (·.1)) s!"{p.shown h.m.i c.name} was made from something in {h.m.path}, and Lean does not say from what"
where
  prefixes : Name → List Name
    | .str p _ | .num p _ => p :: prefixes p
    | .anonymous => []

/-- An extension leads to each name that something of the project or of a library can have put there. -/
def sayExtensions : Say Unit := do
  for c in h.m.data.constants do
    if c.type.getAppFn.constName?.any fun n => ["Extension", "Attribute", "Ext"].any fun e => (lastOf n).endsWith e then
      let n := p.owner c.name
      gap p h.m (p.name h.m.i n) ((r.entries.toList.filter fun e => e.foreign && e.name != n && (p.below.getD e.file {}).contains h.m.i).map (·.name))
        s!"an attribute or a command can put a name into {p.shown h.m.i n}, and Lean does not say who takes it out"

def sayOld : Say Unit := do
  if let some o := p.old[h.m.i]? then
    let path := h.m.path
    let why := if o == path then s!"{o} changed since it was built" else s!"{path} was built before {o} changed"
    for src in ⟨path, "", ""⟩ :: fileName path :: h.named.toList.map (p.name h.m.i) do modify fun s => { s with gaps := s.gaps.push { src, why } }

end

def kindOf (c : ConstantInfo) : String := match c with
  | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | .inductInfo _ => "type" | .ctorInfo _ => "constructor" | .opaqueInfo _ => "opaque" | _ => "def"

def Project.decls (p : Project) (r : Registry) (registered : Std.HashSet Name) (h : Here) : Array Ir.Decl := Id.run do
  let infos := Std.HashMap.ofList (h.m.data.constants.toList.map fun c => (c.name, kindOf c))
  let mine := Std.HashSet.ofList ((r.byFile.getD h.m.i #[]).toList.map (·.name))
  let mut out := #[{ name := fileName h.m.path, file := h.m.path, first := 0, last := 0, kind := "file", registered := false, note := "" }]
  for n in h.named do
    -- The lines of another text than the one on the disk would show something else.
    let span := h.m.spans[n]?
    let lines := if h.m.fresh then span.map (·.range) else none
    out := out.push {
      name := p.name h.m.i n
      -- Lean can put a part of `f`, such as `f.match_1`, into another file than `f`.
      file := if (p.homes.getD n #[]).contains h.m.i then h.m.path else ""
      first := (lines.map (·.pos.line)).getD 0, last := (lines.map (·.endPos.line)).getD 0
      kind := infos.getD n "def", registered := registered.contains n || span.isNone
      note := if mine.contains n && span.isSome then s!"Lean can use {p.shown h.m.i n} without a trace. The known ways are followed (README)." else "" }
  return out

/-- What one file says. Nothing of it is needed for another one. -/
def Project.said (p : Project) (r : Registry) (registered : Std.HashSet Name) (m : Source) (runs : Array Ir.Ref × Array Ir.Gap) : IO Ir.Unit := do
  let h := p.here (p.isForeign r m) m (← m.commands)
  let steps : Say Unit := do
    sayOld p h; sayUses p h; saySyntax p r h; sayAttributes p r h; sayForgotten p r h
    if m.fresh then sayHidden p r h (p.around r h)
    sayCopies p h; sayExtensions p r h
  let (_, s) := steps.run {}
  return { name := m.path, imports := ((p.imports.getD m.i none).getD #[]).toList.map p.pathOf, decls := p.decls r registered h, refs := s.refs ++ runs.1, gaps := s.gaps ++ runs.2 }

/-- A file that Lean has not read. It can use the names that its text has, and those that act there. -/
def Project.saidBad (p : Project) (r : Registry) (signs : List (Name × List String)) (k : Nat) : Ir.Unit := Id.run do
  let i := p.mods.size + k
  let (path, why, text) := p.bad[k]!
  let below := (p.below.getD i {}).toList
  let gap (dst : List Name) : Ir.Gap := { src := fileName path, dst := dst.map (p.name i), why := s!"{path} {why}" }
  if below.any fun j => (p.imports.getD j none).isNone then return { name := path, gaps := #[gap []] }
  let some (code, words) := text | return { name := path, gaps := #[gap (p.near i)] }
  let near := below.flatMap fun j => if j < p.mods.size then [] else ((p.bad.getD (j - p.mods.size) default).2.2.map (·.2.toList)).getD []
  let kinds := (signs.filter fun (_, ts) => ts.any fun t => (code.splitOn t).length > 1).map (·.1)
  -- `exact?` is no word of Lean itself, so it is two in such a text.
  let search := searching.filter fun t => if t.endsWith "?" then (code.splitOn t).length > 1 else words.contains t
  let mine := p.meant i words
  let acting := p.acting r i (mine ++ p.meant i near.toArray) kinds (words.toList ++ search ++ ["#grind_lint", "#lint"].filter fun t => (code.splitOn t).length > 1)
  let dst := (mine ++ acting).eraseDups
  -- It leads to nothing else, and still nobody knows what it declares.
  return { name := path, gaps := #[if dst.isEmpty then { gap [] with dst := [fileName path] } else gap dst] }
