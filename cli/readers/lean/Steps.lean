import Run

/-!
# The steps of the core for the code that the compiler kept

What a compiled program does is in `Lean.IR`: calls, closures, objects and their parts. Instances are objects or are gone, and what `implemented_by` and `csimp` change has happened.
One rule stands for each construct. A closure takes one argument after the other: `f#2` is `f` with two arguments already there. So it does not matter how many a call gives it.
-/

set_option autoImplicit false

open Lean IR

structure Code.Ctx where
  p : Project
  m : Source
  /-- The function that the code belongs to. -/
  f : Name

abbrev Steps := StateM (Array Ir.Step)

private def say (s : Ir.Step) : Steps Unit := modify (·.push s)
private def copy (d s : Ir.Name) : Steps Unit := say (.copy d s)

namespace Code.Ctx
variable (c : Code.Ctx)

/-- A function of the compiled program. One that only the compiler made has no written name, and its module tells where it is. -/
def fn (g : Name) : Ir.Name :=
  let unit := if c.p.own g then c.p.pathOf (c.p.home c.m.i g) else
    match (c.m.env.getModuleIdxFor? g).bind (c.m.env.header.moduleNames[·]?) with
    | some x => if x == c.m.name then c.m.path else ((c.p.mods.find? (·.name == x)).map (·.path)).getD x.toString
    | none => c.m.path
  ⟨unit, lastOf g, c.p.shown c.m.i g⟩

def part (g : Name) (what : String) : Ir.Name := let n := c.fn g; { n with text := s!"{n.text} {what}" }
def param (g : Name) (i : Nat) : Ir.Name := c.part g s!"({i})"
def result (g : Name) : Ir.Name := c.part g "result"
/-- `g` with this many arguments. -/
def given (g : Name) (k : Nat) : Ir.Name := let n := c.fn g; { n with text := s!"{n.text}#{k}" }

/-- A place in the code of this function. -/
def here (what : String) : Ir.Name := ⟨c.m.path, "", s!"{(c.fn c.f).text} {what}"⟩
def var (x : VarId) : Ir.Name := c.here s!"x{x.idx}"
def arg : Arg → Ir.Name
  | .var x => c.var x
  | _ => c.here "nothing"
/-- The place of a call says who makes it. -/
def site (x : VarId) : Ir.Name := ⟨c.m.path, (c.fn c.f).text, s!"{place c.p c.m (c.p.owner c.f)} x{x.idx}"⟩

def call (x : VarId) (callee : Ir.Callee) (args : List Ir.Name) (out : Ir.Name) : Steps Unit := say (.call { site := c.site x, callee, args, outs := [out] })

/-- A new object. Its parts are places of their own. -/
def object (x : VarId) (ys : Array Arg) : Steps Unit := do
  let o := c.here s!"object {x.idx}"
  say (.is (c.var x) (.obj o ys.size))
  for (y, i) in ys.toList.zipIdx do
    if let .var v := y then copy { o with text := o.text ++ s!".{i}" } (c.var v)

/-- What a value is. A number is nothing that somebody can call, so it says nothing. -/
def value (x : VarId) : IR.Expr → Steps Unit
  | .ctor _ ys | .reuse _ _ _ ys => c.object x ys
  | .proj i y => say (.load (c.var x) (c.var y) s!".{i}")
  | .fap g ys .. => do
    -- A function of a library whose type has no function in it can call nothing of the project, and gives nothing that can be called.
    unless !c.p.own g && (c.m.env.find? g).any fun i => isPlain c.m.env i.type do
      c.call x (.known (c.fn g)) (ys.toList.map c.arg) (c.var x)
      -- What a library gets beside a reference can be in it from now on, as with `r.set f`. Nobody says which function of a library writes.
      if !c.p.own g then if let some i := c.m.env.find? g then
        let args := (domains i.type).zip ys.toList
        for (d, y) in args do if let .var v := y then if (holdsIn c.m.env [d]).1 then
          for (_, z) in args do if let .var w := z then if w != v then say (.store (c.var v) "[*]" (c.var w))
  | .pap g ys .. => do
    for (y, i) in ys.toList.zipIdx do
      if let .var v := y then copy (c.param g i) (c.var v)
    say (.is (c.var x) (.func (c.given g ys.size)))
  | .ap y ys => do
    let mut f := c.var y
    for (a, i) in ys.toList.zipIdx do
      let out := if i + 1 == ys.size then c.var x else c.here s!"x{x.idx} after {i + 1}"
      c.call x (.value f) [c.arg a] out
      f := out
  | .box _ y | .unbox y | .reset _ y => copy (c.var x) (c.var y)
  | .lit (.str s) => say (.is (c.var x) (.text s))
  -- Other plain data: numbers, and what is read out of bytes.
  | .lit _ | .uproj .. | .sproj .. | .isShared _ => pure ()

def join (j : JoinPointId) (i : Nat) : Ir.Name := c.here s!"block {j.idx} ({i})"

partial def body : FnBody → Steps Unit
  | .vdecl x _ e b => do c.value x e; body b
  | .jdecl j xs v b => do
    for (x, i) in xs.toList.zipIdx do copy (c.var x.x) (c.join j i)
    body v; body b
  | .jmp j ys => do
    for (y, i) in ys.toList.zipIdx do
      if let .var v := y then copy (c.join j i) (c.var v)
  | .set x i y b => do
    if let .var v := y then say (.store (c.var x) s!".{i}" (c.var v))
    body b
  | .case _ _ _ alts => for a in alts do body a.body
  | .ret y => do if let .var v := y then copy (c.result c.f) (c.var v)
  | .unreachable => pure ()
  -- The others change counts and plain data.
  | b => body b.body

end Code.Ctx

/-- The functions, the steps and the symbols of one file. -/
def Project.ran (p : Project) (m : Source) (u : Ir.Unit) : Ir.Unit := Id.run do
  let tied := tiedIn m
  let externs := Std.HashMap.ofList tied.externs
  let made := Std.HashMap.ofList tied.instead
  let mut (fns, steps, needs) := (#[], (#[] : Array Ir.Step), [])
  for d in m.ir do
    let c : Code.Ctx := { p, m, f := d.name }
    let n := d.params.size
    let F : Ir.Fn := { name := c.fn c.f, line := place p m (p.owner c.f), params := (List.range n).map (c.param c.f), outs := [c.result c.f] }
    fns := fns.push F
    for k in [0:n] do
      -- With one argument more.
      let out := c.part c.f s!"#{k} result"
      fns := fns.push { name := c.given c.f k, line := F.line, params := [c.param c.f k], outs := [out] }
      -- The last argument runs the function. What it got is at its parameters already.
      steps := steps.push (if k + 1 == n then .call { site := ⟨m.path, (c.given c.f k).text, F.line⟩, callee := .known (c.fn c.f), args := [], outs := [out] } else .is out (.func (c.given c.f (k + 1))))
    let at_ : Ir.Name := ⟨m.path, F.name.text, F.line⟩
    match d, made[c.f]? with
    -- What `initialize` gives a value: the function runs first, and its result has the value in front.
    | _, some g =>
      let r := c.here "made"
      steps := steps ++ #[.call { site := at_, callee := .known (c.fn g), args := [c.here "nothing"], outs := [r] }, .load (c.result c.f) r ".0", .copy (c.result c.f) r]
    | .fdecl _ xs _ b _, none =>
      -- What a caller gives is at the place of the parameter, and the code reads its variable.
      steps := steps ++ xs.mapIdx fun i x => .copy (c.var x.x) (c.param c.f i)
      steps := ((c.body b).run steps).2
    | .extern .., none =>
      for s in externs.getD c.f [] do
        needs := s :: needs
        steps := steps.push (.call { site := at_, callee := .known ⟨"", s, s⟩, args := F.params, outs := F.outs })
  let c : Code.Ctx := { p, m, f := .anonymous }
  return { u with fns, steps, needs := needs.eraseDups, symbols := tied.exports.map fun (s, f) => (s, c.fn f) }
