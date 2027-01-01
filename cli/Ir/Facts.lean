module

public import Ir.Found
public import Cli.Found.Line

public section

/-!
# What the commands need to know of a program in the core language

Units and a solution that `check` accepted go in, and the facts that `Cli/Found.lean` puts together come out. No IO, and nothing of a language or a protocol.

- A call that can go to a function is a link, and so is a function that code outside of the project gets and can run.
- A place of a call that is open is a hole, from the caller to the narrowest group of names that is sure: a function that is called through a value was written
  somewhere as a value, and a method that is called has the name of the method. So is each gap of a reader.

`Ir/FactsFound.lean` proves that nothing that can happen is missing: there is a link, or a hole that covers it.
-/

namespace Ir
open Std

/-- What code outside of the project does with what it gets. A person checks these rows. -/
structure Outer where
  /-- It runs nothing that it gets, and hands it to nobody. -/
  quiet : Name → Bool := fun _ => false
  /-- Places that it got before, in another call, and that it can run now. -/
  later : Name → List Name := fun _ => []
  /-- After a call of it a function that it got can be anywhere, as with reflection. -/
  wild : Name → Bool := fun _ => false

structure Program where
  rules : Protocol
  read : Read
  sol : Sol
  /-- What a person types for a function. One without a name has that of the function around it. -/
  shown : Name → String
  outer : Outer := {}
  /-- Why a place is open. It is only for people. -/
  why : Name → String := fun _ => "calls something that is not known"
  /-- The relation for a reference, if the question is about it. -/
  refs : String → Option String := some
  /-- The relations that the readers of these units can report. -/
  rels : List String
  who : String

namespace Program
variable (P : Program)

/-! ### Tables -/

/-- The tables are made once. Each field says what it holds. -/
structure Index (R : Read) where
  has : Tables R
  ofType : String → List Impl
  ofType_ok : ∀ t i, i ∈ ofType t ↔ (∃ u ∈ R.units, i ∈ u.impls) ∧ i.type = t
  /-- The reader says itself that it does not know this place. What is called there can be code that no value leads to, such as by a symbol. -/
  blank : Name → Bool

@[expose] def index (R : Read) : Index R :=
  let m := group (·.type) (R.units.flatMap (·.impls))
  let b : HashSet Name := .ofList (R.units.flatMap fun u => u.steps.filterMap fun | .dark d _ | .is d .any => some d | _ => none)
  { blank := b.contains, has := R.tables, ofType := fun t => m.getD t [], ofType_ok := fun t i => by simp [m, mem_group] }

variable (I : Index P.read)

/-- The function that has this step. A site names it in `word`. -/
@[expose] def owner (c : Call) : String := P.shown ⟨c.site.unit, "", c.site.word⟩

/-! ### Where a hole leads to -/

@[expose] def func? : Step → Option Name | .is _ (.func f) => some f | _ => none
/-- Functions that some code uses as a value. Nothing else of the project can come out of a value that nobody knows. -/
@[expose] def values : List Name := P.read.units.flatMap fun u => u.steps.filterMap func?
@[expose] def methods : List Impl := P.read.units.flatMap (·.impls)

@[expose] def byValue : String := "functions that are used as a value"
@[expose] def byHand : String := "functions that are used as a value, and methods"
@[expose] def byName (m : String) : String := "methods with the name " ++ m
@[expose] def inUnit (u : String) : String := "the code of " ++ u
@[expose] def byWord (w : String) : String := "names that end with " ++ w

@[expose] def once (xs : List String) : List String := (HashSet.ofList xs).toList
@[expose] def set (name : String) (ns : List String) : Cli.Fact := .group { name, names := some (once ns) }

/-- The names of the methods that somebody calls. -/
@[expose] def wanted : List String := once (P.read.units.flatMap fun u => u.steps.filterMap fun | .call { callee := .method _ m, .. } => some m.word | _ => none)

@[expose] def fns : List Fn := P.read.units.flatMap (·.fns)
/-- The words that a gap leads to. -/
@[expose] def words : List String := once (P.read.units.flatMap fun u => u.gaps.flatMap fun g => g.dst.filterMap fun n => if n.text = "" && n.word != "" then some n.word else none)

/-- A method counts also if no value of its type gets into an interface by a step: reflection can make one. -/
@[expose] def groups : List Cli.Fact :=
  let vs := P.values.map P.shown
  let ms := group (·.word) P.methods
  let fs := group (·.name.word) P.fns
  let ds := group (·.name.word) (P.read.units.flatMap (·.decls))
  set byValue vs :: set byHand (vs ++ P.methods.map (P.shown ·.fn) ++ (P.fns.filter (·.method)).map (P.shown ·.name)) :: P.wanted.map (fun m => set (byName m) ((ms.getD m []).map (P.shown ·.fn) ++ ((fs.getD m []).filter (·.method)).map (P.shown ·.name))) ++
    (P.read.units.map fun u => set (inUnit u.name) (u.fns.map (P.shown ·.name) ++ u.decls.map (·.shown))) ++
    P.words.map fun w => set (byWord w) ((fs.getD w []).map (P.shown ·.name) ++ (ds.getD w []).map (·.shown))

/-! ### What code outside gets -/

/-- What can be reached in one step from what is at `p`: each part of an object, and what a function there gives back. -/
@[expose] def next (p : Name) : List Name := (P.sol.vals p).flatMap fun
  | .obj o n => ("{*}" :: parts "[*]" n).map (o.sub ·)
  | .func f => (I.has.fns f).flatMap (·.outs)
  | .inst t => (I.ofType t).flatMap fun i => (I.has.fns i.fn).flatMap (·.outs)
  | _ => []

/-- All of it. Nobody trusts this: `closed` looks at the result. -/
partial def reach (todo : List Name) (seen : HashSet Name) : HashSet Name := match todo with
  | [] => seen
  | p :: todo => if seen.contains p then reach todo seen else reach (next P I p ++ todo) (seen.insert p)

@[expose] def closed (roots : List Name) (seen : HashSet Name) : Bool :=
  roots.all seen.contains && seen.toList.all fun p => P.sol.need p && (next P I p).all seen.contains

/-- The functions at these places that code outside can run. -/
@[expose] def runs (seen : HashSet Name) : List Name := seen.toList.flatMap fun p => (P.sol.vals p).flatMap fun
  | .func f => [f]
  | .inst t => (I.ofType t).map (·.fn)
  | _ => []

@[expose] def dim (seen : HashSet Name) : Option Name := seen.toList.find? fun p => decide (Open P.sol p)

/-- What a call hands over, also what was handed over before. -/
@[expose] def hands (c : Call) : List Name := c.args ++ match c.callee with | .known f => P.outer.later f | _ => []

/-- Whether code outside can get what this call hands over. -/
@[expose] def leaves (c : Call) : Bool := !decide (Clear I.has P.sol c) || (targets I.has P.sol c).any fun f => (I.has.fns f).isEmpty && !P.outer.quiet f

/-! ### The facts of a call -/

/-- A function without a name is called by the one around it, and both have one name. That is no link, unless a function really calls itself. -/
@[expose] def link (unit rel a b at' : String) : Cli.Fact := .link unit ⟨rel, a, b, at'⟩
@[expose] def hole (unit rel : String) (src dst : Mitos.Region) (why : String) : Cli.Fact := .hole unit ⟨rel, src, dst, why⟩

@[expose] def goes (unit : String) (c : Call) : List Cli.Fact :=
  let a := P.owner c
  let to := (targets I.has P.sol c).filter fun f => P.shown f != a || f.text == c.site.word
  to.map (fun f => link unit "uses" a (P.shown f) c.site.text) ++
  (match c.callee with
    | .method _ m => link unit "uses" a (P.shown m) c.site.text :: to.map fun f => link unit "takes" (P.shown m) (P.shown f) c.site.text
    | _ => []) ++
  if Clear I.has P.sol c then [] else match c.callee with
    | .known _ => []
    | .value p => [hole unit "uses" (.name a) (if I.blank p then .any else .group byValue) s!"{c.site.text} {P.why p}"]
    | .method p m => [hole unit "uses" (.name a) (.group (byName m.word)) s!"{c.site.text} {P.why p}",
        hole unit "takes" (.name (P.shown m)) (.group (byName m.word)) s!"{c.site.text} {P.why p}"]

@[expose] def handed (unit : String) (c : Call) : List Cli.Fact :=
  if leaves P I c then
    let a := P.owner c
    let seen := reach P I (P.hands c) ∅
    (once (((runs P I seen).map P.shown).filter (· != a))).map (fun f => link unit "uses" a f c.site.text) ++
    if closed P I (P.hands c) seen then match dim P seen with
      | none => []
      | some p => [hole unit "uses" (.name a) (.group byHand) s!"{c.site.text} gives code outside of the project a value: {P.why p}"]
    else [hole unit "uses" (.name a) .any s!"{c.site.text} gives code outside of the project more than can be followed"]
  else []

/-! ### The facts of a protocol -/

@[expose] def says (c : Call) (r : String) : Bool := c.callee.static == some r

@[expose] def sends (unit : String) (c : Call) : List Cli.Fact := (P.rules.sends.filter (says c ·.callee)).flatMap fun r =>
  match c.args[r.op]? with
  | none => []
  | some a => (texts P.sol a).map (fun op => link unit "sends" (P.owner c) op c.site.text) ++
      if P.sol.need a && decide (¬ Open P.sol a) && decide (Exact P.sol a) then [] else [hole unit "sends" (.name (P.owner c)) .any s!"{c.site.text} sends an operation that is not known: {P.why a}"]

@[expose] def serves (unit : String) (c : Call) : List Cli.Fact :=
  ((P.rules.serves.filter (says c ·.callee)).flatMap fun r =>
    (rows P.sol r c).map (fun (op, h) => link unit "serves" (P.shown h) op c.site.text) ++
      if P.sol.loose then [hole unit "serves" (.group byValue) .any s!"{c.site.text} serves operations that are not known"] else []) ++
  (P.rules.ones.filter (says c ·.callee)).flatMap fun r => match c.args[r.op]?, c.args[r.handler]? with
    | some a, some b => (texts P.sol a).flatMap (fun op => (funcs P.sol b).map fun h => link unit "serves" (P.shown h) op c.site.text) ++
        if P.sol.need a && P.sol.need b && decide (¬ Open P.sol a) && decide (¬ Open P.sol b) && decide (Exact P.sol a) then []
        else [hole unit "serves" (.group byValue) .any s!"{c.site.text} serves an operation or has a handler that is not known"]
    | _, _ => []

/-! ### All facts -/

@[expose] def loose (unit : String) (c : Call) : List Cli.Fact := match c.callee with
  | .known f => if P.outer.wild f then [hole unit "uses" .any (.group byHand) s!"{c.site.text} calls {f.text}, which can put anything anywhere"] else []
  | _ => []

@[expose] def step (unit : String) : Step → List Cli.Fact
  | .call c => goes P I unit c ++ handed P I unit c ++ sends P unit c ++ serves P unit c ++ loose P unit c
  | .store p f s =>
    -- The meaning says nothing of an object that nobody knows, so what gets into one can come out anywhere.
    if P.sol.need p && decide (¬ Open P.sol p) then [] else
      let seen := reach P I [s] ∅
      (once ((runs P I seen).map P.shown)).map fun g => hole unit "uses" .any (.name g) s!"{g} is put at {f} of an object that is not known: {P.why p}"
  | _ => []

/-- What a gap leads to. A unit that was not read can have anything. -/
@[expose] def end' (n : Name) : Mitos.Region :=
  if n.text ≠ "" then .name (P.shown n) else if n.word ≠ "" then .group (byWord n.word) else if P.read.units.any (·.name == n.unit) then .group (inUnit n.unit) else .any

@[expose] def gap (u : Unit) (g : Gap) : List Cli.Fact :=
  let src := if g.src.text = "" then .group (inUnit u.name) else .name (P.shown g.src)
  P.rels.flatMap fun rel => (if g.dst = [] then [Mitos.Region.any] else g.dst.map P.end').map fun dst => hole u.name rel src dst s!"{g.at'} {g.why}"

@[expose] def ofUnit (u : Unit) : List Cli.Fact :=
  P.rels.map (.read u.name · P.who) ++ u.asked.map (.asked (some u.name) ·) ++
  u.decls.map (fun d => .name u.name (P.rels.headD "uses") d.shown (if d.file = "" then none else some d.file) (if d.note = "" then none else some d.note) d.registered
    (if d.first = 0 || d.kind = "part" then none else some ⟨d.shown, d.file, d.first, d.last, ""⟩)) ++
  u.refs.flatMap (fun r => (P.refs r.how).toList.map fun rel => link u.name rel (P.shown r.src) (P.shown r.dst) r.at') ++
  u.gaps.flatMap (gap P u) ++ u.steps.flatMap (step P I u.name)

@[expose] def facts : List Cli.Fact := let I := index P.read; P.groups ++ P.read.units.flatMap (ofUnit P I)

end Program

end Ir
