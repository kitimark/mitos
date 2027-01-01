module

public import Ir.Only
public import Ir.Told

public section

/-!
# What the commands need to know of a program in the core language

Units and an answer that `Only.closed` accepted go in, and the facts that `Cli/Found.lean` puts together come out. No IO, and nothing of a language or a protocol.

- A way from one function to another one is a link. A box stands for what a library got, so a way through boxes is one link, and nobody sees the box.
- A way to something that is not known is a hole. So is each gap of a reader, and each name that its compiler does not resolve.

`facts_leads`, `facts_open` and `facts_gap` say that nothing that can happen is missing.
-/

namespace Ir
open Std Told

structure Program where
  rules : Only.Rules
  units : List Unit
  ans : Only.Ans
  /-- What a person types for a function, by its text. -/
  shown : String → String
  /-- The place of a way, and why something is not known there. They are only for people. -/
  place : String → String → String := fun _ _ => ""
  cause : String → String → Option String := fun _ _ => none
  /-- The relation for a reference, if the question is about it. -/
  refs : String → Option String := some
  /-- After a call of it a function that it got can be anywhere, as with reflection. -/
  wild : String → Bool := fun _ => false
  /-- The relations that the readers of these units can report. -/
  rels : List String
  who : String

namespace Program
variable (P : Program)

/-! ### Ways -/

/-- Something that is not known. -/
@[expose] def dark : String := "?"
/-- What only the core has a name for: what a library got, and a function that a row of a library makes. -/
@[expose] def isBox (t : String) : Bool := t != dark && (t.endsWith " box" || t.startsWith "‹")

abbrev Way := String × String

/-- The tables are made once. Each field says what it holds. -/
structure Index (S : Only.Ans) where
  from' : String → List Way
  from_ok : ∀ a b w, (b, w) ∈ from' a ↔ (a, b, w) ∈ S.goes
  /-- All that a box leads to, also through others. Nobody trusts this: `whole` looks at it. -/
  beyond : HashMap String (HashSet Way)

partial def reach (from' : String → List Way) (todo : List Way) (seen : HashSet Way) : HashSet Way := match todo with
  | [] => seen
  | x :: todo => if seen.contains x then reach from' todo seen else reach from' ((if isBox x.1 then from' x.1 else []) ++ todo) (seen.insert x)

@[expose] def index (S : Only.Ans) : Index S :=
  let m := group (·.1) S.goes.toList
  let from' := fun a => (m.getD a []).map (·.2)
  let boxes := (HashSet.ofList (S.goes.toList.flatMap fun x => [x.1, x.2.1].filter isBox)).toList
  { from', from_ok := fun a b w => by simp [from', m, mem_group]
    beyond := boxes.foldl (fun t b => t.insert b (reach from' (from' b) ∅)) ∅ }

/-- Each box has all that it leads to. -/
@[expose] def whole {S : Only.Ans} (I : Index S) : Bool :=
  S.goes.toList.all (fun x => !isBox x.2.1 || I.beyond.contains x.2.1) &&
  I.beyond.toList.all fun e => (I.from' e.1).all e.2.contains && e.2.toList.all fun x => !isBox x.1 || (I.from' x.1).all e.2.contains

/-- All ways from here that lead to no box. -/
@[expose] def ways {S : Only.Ans} (I : Index S) (a : String) : List Way :=
  (I.from' a).flatMap fun x => if isBox x.1 then ((I.beyond.getD x.1 ∅).toList.filter fun y => !isBox y.1) else [x]

/-! ### Groups of names -/

@[expose] def fns : List Fn := P.units.flatMap (·.fns)
/-- The methods that somebody calls by name. -/
@[expose] def wanted : List String := once (P.units.flatMap fun u => u.steps.filterMap fun | .call { callee := .method _ m, .. } => some m.word | _ => none)
/-- The words that a gap or a reference leads to. -/
@[expose] def words : List String := once (P.units.flatMap fun u => (u.gaps.flatMap (·.dst) ++ u.refs.map (·.dst)).filterMap fun n => if n.text = "" && n.word != "" then some n.word else none)

/-- A method counts also if no value of its type gets into an interface by a step: reflection can make one. -/
@[expose] def groups : List Cli.Fact :=
  let fs := group (·.name.word) P.fns
  let is := group (·.word) (P.units.flatMap (·.impls))
  let ds := group (·.name.word) (P.units.flatMap (·.decls))
  set byHand (((values P.units).map (P.shown ·.text)) ++ (P.units.flatMap (·.impls)).map (P.shown ·.fn.text) ++ (P.fns.filter (·.method)).map (P.shown ·.name.text)) ::
    P.wanted.map (fun m => set (byName m) ((is.getD m []).map (P.shown ·.fn.text) ++ ((fs.getD m []).filter (·.method)).map (P.shown ·.name.text))) ++
    P.units.map (fun u => set (inUnit u.name) (u.fns.map (P.shown ·.name.text) ++ u.decls.map (·.shown))) ++
    P.words.map fun w => set (byWord w) ((fs.getD w []).map (P.shown ·.name.text) ++ (ds.getD w []).map (·.shown))

/-! ### The facts of a function -/

/-- Where the calls of a function can go if what they call is not known, by the words of the way. A place that a reader says itself that it does not know can be any code. -/
structure Sites where
  ends : HashMap Way (List Mitos.Region)
  /-- The methods of interfaces that it calls. -/
  asks : HashMap String (List Name)

@[expose] def sites (us : List Unit) : Sites :=
  let blank : HashSet Name := .ofList (us.flatMap fun u => u.steps.filterMap fun | .dark d _ | .is d .any => some d | _ => none)
  us.foldl (init := ⟨∅, ∅⟩) fun t u => u.steps.foldl (init := t) fun t s => match s with
    | .call c =>
      let add (r : Mitos.Region) := [" calls something that is not known", " calls a function that the library gives"].foldl (init := t.ends) fun m w =>
        m.alter (c.site.word, c.site.text ++ w) fun o => let rs := o.getD []; some (if rs.contains r then rs else r :: rs)
      match c.callee with
      | .known _ => t
      | .value p => { t with ends := add (if blank.contains p then .any else .group byHand) }
      | .method _ m => { ends := add (.group (byName m.word)), asks := t.asks.alter c.site.word fun o => let ms := o.getD []; some (if ms.contains m then ms else m :: ms) }
    | _ => t

@[expose] def ends (T : Sites) (a w : String) : List Mitos.Region := match T.ends.getD (a, w) [] with | [] => [.any] | rs => rs

/-- Two functions with one name are one thing for a person. That is no link, unless a function really calls itself. -/
@[expose] def ofWay (T : Sites) (unit a : String) (x : Way) : List Cli.Fact :=
  if x.1 = dark then (ends T a x.2).map fun r => hole unit "uses" (.name (P.shown a)) r (x.2 ++ match P.cause a x.2 with | some w => ": " ++ w | none => "")
  else if P.shown a = P.shown x.1 ∧ a ≠ x.1 then [] else [link unit "uses" (P.shown a) (P.shown x.1) (P.place a x.1)]

/-- A question can start at a method of an interface. What it can be is known from the calls. -/
@[expose] def ofAsk {S : Only.Ans} (I : Index S) (T : Sites) (wordOf : String → Option String) (unit a : String) : List Cli.Fact :=
  (T.asks.getD a []).flatMap fun m =>
    let xs := ways I a
    (xs.filter fun x => x.1 != m.text && wordOf x.1 == some m.word).map (fun x => link unit "takes" (P.shown m.text) (P.shown x.1) (P.place a x.1)) ++
    if xs.any (·.1 == dark) then [hole unit "takes" (.name (P.shown m.text)) (.group (byName m.word)) s!"{P.shown a} calls it on something that is not known"] else []

/-! ### What a reader could not say -/

/-- A unit that was not read can have anything. -/
@[expose] def end' (n : Name) : Mitos.Region :=
  if n.text ≠ "" then .name (P.shown n.text) else if n.word ≠ "" then .group (byWord n.word) else if P.units.any (·.name == n.unit) then .group (inUnit n.unit) else .any
@[expose] def src' (u : Unit) (n : Name) : Mitos.Region := if n.text = "" then .group (inUnit u.name) else .name (P.shown n.text)

@[expose] def gap (u : Unit) (g : Gap) : List Cli.Fact :=
  P.rels.flatMap fun rel => (if g.dst = [] then [Mitos.Region.any] else g.dst.map P.end').map fun dst => hole u.name rel (P.src' u g.src) dst s!"{g.at'} {g.why}"

/-- A name that the compiler does not resolve is a hole to all that have this word. -/
@[expose] def ref (u : Unit) (r : Ref) : List Cli.Fact :=
  if r.dst.text = "" then P.rels.map fun rel => hole u.name rel (P.src' u r.src) (P.end' r.dst) s!"{r.at'} has the name {r.dst.word}, and the compiler does not say of what"
  else (P.refs r.how).toList.map fun rel => link u.name rel (P.shown r.src.text) (P.shown r.dst.text) r.at'

@[expose] def loose (u : Unit) : Step → List Cli.Fact
  | .call c => match c.callee with
    | .known f => if P.wild f.text then [hole u.name "uses" .any (.group byHand) s!"{c.site.text} calls {f.text}, which can put anything anywhere"] else []
    | _ => []
  | _ => []

/-! ### All facts -/

@[expose] def decl (u : Unit) (d : Decl) : Cli.Fact :=
  .name u.name (P.rels.headD "uses") d.shown (if d.file = "" then none else some d.file) (if d.note = "" then none else some d.note) d.registered
    (if d.first = 0 || d.kind = "inner" then none else some ⟨d.shown, d.file, d.first, d.last, ""⟩)

@[expose] def ofUnit (u : Unit) : List Cli.Fact :=
  P.rels.map (.read u.name · P.who) ++ u.asked.map (.asked (some u.name) ·) ++ u.decls.map (P.decl u) ++ u.refs.flatMap (P.ref u) ++ u.gaps.flatMap (P.gap u) ++ u.steps.flatMap (P.loose u)

/-- The functions that lead somewhere. -/
@[expose] def srcs : List String := once (P.ans.goes.toList.filterMap fun x => if isBox x.1 then none else some x.1)

@[expose] def facts (I : Index P.ans) : List Cli.Fact :=
  let T := sites P.units
  let homes : HashMap String (String × String) := .ofList (P.units.flatMap fun u => u.fns.map fun F => (F.name.text, (u.name, F.name.word)))
  let home := (P.units.map (·.name)).headD ""
  let of (a : String) := ((homes[a]?).map (·.1)).getD home
  P.groups ++ P.units.flatMap P.ofUnit ++ P.srcs.flatMap fun a => (ways I a).flatMap (P.ofWay T (of a) a) ++ P.ofAsk I T (fun b => (homes[b]?).map (·.2)) (of a) a

end Program

end Ir
