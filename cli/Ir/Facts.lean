module

public import Ir.Only
public import Ir.Told
public import Ir.Fits

public section

/-!
# What the commands need to know of a program in the core language

Units and an answer that `Only.closed` accepted go in, and the facts that `Cli/Found.lean` puts together come out. No IO, and nothing of a language or a protocol.

- A way from one function to another one is a link. What a library got is a thing of its own, with a link from who gives it and one to each function that it can run.
- A way to something that is not known is a hole. So is each gap of a reader, and each name that its compiler does not resolve.

`facts_way`, `facts_open` and `facts_gap` say that nothing that can happen is missing.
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
  /-- Boxes that have each other are one. It can be any function: to take two for one only adds ways. -/
  rep : String → String := id
  /-- Ways between boxes that stand for all of them. Nobody trusts them: `thin` looks. -/
  few : List (String × String) := []
  /-- For a way that is not one of the few, the box that one of the few leads to on the way there, and an order in which each of the few leads down. -/
  via : HashMap (String × String) String := ∅
  rank : String → Nat := fun _ => 0
  /-- Ways that depend on who calls: they are only for a question that starts there, and `own` has those of each caller (`Ir/Handed.lean`). -/
  only : HashSet (String × String) := ∅
  own : HashMap (String × String) String := ∅
  /-- For each of these ways somebody else who leads to the same. Nobody trusts it: `through` looks. -/
  giver : HashMap (String × String) String := ∅
  starts : List (String × String × String) := []
  /-- Functions that code outside of the project can have: it can name them, or somebody gave them away. Without a list it can be each one that is used as a value. -/
  given : Option (List String) := none
  /-- The relations that the readers of these units can report. -/
  rels : List String
  /-- Who says what is in a unit. -/
  who : String → String

namespace Program
variable (P : Program)

/-! ### Ways -/

/-- Something that is not known. -/
@[expose] def dark : String := "?"
/-- What only the core has a name for: what a library got, a function that a row of a library makes, and the code of other packages, which has none. -/
@[expose] def isBox (t : String) : Bool := t != dark && (t == "" || t.endsWith " box" || t.startsWith "‹")

/-- A box of which nobody knows what it does with what it has. What a row says of a function of a library is known, so that is as sure as code of the project. -/
@[expose] def isLib (t : String) : Bool := isBox t && !(t.startsWith "‹" && !t.endsWith " box")

/-- A box is a thing of its own kind for a walk, so the relation says which ends are one. `Cli.libraryWires` follows these. -/
@[expose] def rel (a b : String) : String := match isBox a, isBox b with
  | false, false => "uses" | false, true => "gives" | true, true => "keeps" | true, false => "runs it"

/-- The call says only which method, and the object can be this one, since code outside of the project has it. -/
@[expose] def lent : String := "a value of a library has it"
/-- The relation for a way. What nobody in the project puts there only fits. -/
@[expose] def how (rels : List String) (a b w : String) : String := if w = lent && rels.contains "can-be" && !isBox a && !isBox b then "can-be" else rel a b

/-- The relations of `rel`. -/
@[expose] def libraryRels : List String := ["gives", "keeps", "runs it", "runs first", "can run first", "gives first", "goes through"]

/-- How the name of a box begins. -/
@[expose] def boxHead : String := Cli.libraryHead
@[expose] def boxName (t : String) : String := boxHead ++ (if t.endsWith " box" then (if t.startsWith "‹" then "of " else "") ++ (t.dropEnd 4).copy else t)
/-- The name of an end. -/
@[expose] def name (t : String) : String := if isBox t then boxName (if isLib t then P.rep t else t) else P.shown t

/-! A library keeps what it gets, and one box has the others in it, so nearly each box leads to each other one. A few ways say the same. -/

/-- The ways between two boxes that are not known. -/
@[expose] def boxed : List (String × String) := P.ans.goes.toList.filterMap fun x => if isLib x.1 && isLib x.2.1 then some (P.rep x.1, P.rep x.2.1) else none
/-- The other ways between boxes: what a row makes is at one end. Each stays as it is, since a walk that stops at a library goes on through a row. -/
@[expose] def mixed : List (String × String) :=
  (HashSet.ofList (P.ans.goes.toList.filterMap fun x => if isBox x.1 && isBox x.2.1 && !(isLib x.1 && isLib x.2.1) then some (P.name x.1, P.name x.2.1) else none)).toList

/-- Each way between two boxes is one of the few, or one of them and then a way from further down. -/
@[expose] def thin : Bool :=
  let few := HashSet.ofList P.few
  let all := HashSet.ofList P.boxed
  P.boxed.all fun (a, c) => a == c || few.contains (a, c) || match P.via[(a, c)]? with
    | some b => few.contains (a, b) && all.contains (b, c) && decide (P.rank b < P.rank a)
    | none => false

/-! ### Groups of names -/

@[expose] def fns : List Fn := P.units.flatMap (·.fns)
/-- The methods that somebody calls by name. -/
@[expose] def wanted : List String := once (P.units.flatMap fun u => u.steps.filterMap fun | .call { callee := .method _ m, .. } => some m.word | _ => none)
/-- The words that a gap or a reference leads to. -/
@[expose] def words : List String := once (P.units.flatMap fun u => (u.gaps.flatMap (·.dst) ++ u.refs.map (·.dst)).filterMap fun n => if n.text = "" && n.word != "" then some n.word else none)

/-! Go gives a function only to a place with the same type. The reader says the type of each function, and of each place that is called, as a reference `form` with the
signature. Where nobody says it, the number of arguments has to do. -/

/-- The signature, or the number of arguments, as a call has it. -/
abbrev Shape := String
/-- The signature of each place that is called, and of each function. A method has two: it is there with its object, `x.Run`, or takes it first, `T.Run`. -/
@[expose] def formsOf (us : List Unit) : HashMap Name (List String) :=
  us.foldl (init := ∅) fun t u => u.refs.foldl (init := t) fun t r => if r.how == "form" then t.alter r.src fun o => some (r.at' :: o.getD []) else t
@[expose] def shape (forms : HashMap Name (List String)) (p : Name) (args : List Name) : Shape := match forms[p]? with | some [s] => s | _ => toString args.length
@[expose] def isForm (s : Shape) : Bool := s.startsWith "("

/-- All that a function can be which code outside gives, if it is called in this way. -/
@[expose] def away (n : Shape) : String := s!"functions that code outside of the project can have, {if isForm n then s!"of the type func{n}" else s!"for {n} arguments"}"
/-- In which ways something is called that is no known function. -/
@[expose] def counts : List Shape :=
  let forms := formsOf P.units
  once (P.units.flatMap fun u => u.steps.filterMap fun | .call { callee := .value p, args, .. } => some (shape forms p args) | _ => none)
/-- In which ways each function can be called as a value. Only Go insists on the number. -/
@[expose] def sizes : HashMap String (List Shape) :=
  let forms := formsOf P.units
  .ofList (P.fns.filterMap fun F =>
    let ns := if F.line.contains ".go:" then (if F.method then [F.params.length, F.params.length - 1] else [F.params.length]).map toString else []
    match ns ++ forms.getD F.name [] with | [] => none | ks => some (F.name.text, ks))
/-- Two functions can have one name, such as in two versions of a package. So what is said of one is compared only with what is said in the same way. -/
@[expose] def fitting (sizes : HashMap String (List Shape)) (n : Shape) (f : String) : Bool :=
  let ks := (sizes.getD f []).filter (isForm · == isForm n)
  ks.isEmpty || ks.any fun k => if isForm n then Fits.same k n else k == n

/-- These functions by what is said of them, for `fitting` with many calls. Most have one of few signatures, and only one with a type parameter has to be compared part by part. -/
structure Fitters where
  /-- Each function with the number of its kind. -/
  all : Array (String × Nat)
  kinds : Array (List Shape)
  /-- The kinds with this signature, or this number of arguments. -/
  exact : HashMap Shape (List Nat)
  /-- The kinds with a `?` in a signature, and those that say nothing of signatures, or of numbers. -/
  loose : List Nat
  noForm : List Nat
  noCount : List Nat
@[expose] def Fitters.of (sizes : HashMap String (List Shape)) (fs : List String) : Fitters := Id.run do
  let mut (ids, kinds, all) := ((∅ : HashMap (List Shape) Nat), (#[] : Array (List Shape)), (#[] : Array (String × Nat)))
  for f in fs do
    let ks := sizes.getD f []
    match ids[ks]? with
    | some i => all := all.push (f, i)
    | none => all := all.push (f, kinds.size); ids := ids.insert ks kinds.size; kinds := kinds.push ks
  let numbered := kinds.toList.zipIdx
  return { all, kinds
           exact := numbered.foldl (fun m (ks, i) => ks.foldl (fun m k => m.alter k fun o => some (i :: o.getD [])) m) ∅
           loose := numbered.filterMap fun (ks, i) => if ks.any (fun k => isForm k && k.contains '?') then some i else none
           noForm := numbered.filterMap fun (ks, i) => if ks.any isForm then none else some i
           noCount := numbered.filterMap fun (ks, i) => if ks.any (!isForm ·) then none else some i }
/-- Those of them that are `fitting`, in the same order. -/
@[expose] def Fitters.get (F : Fitters) (n : Shape) : List String :=
  let some' := if !isForm n then F.noCount ++ F.exact.getD n [] else
    F.noForm ++ F.exact.getD n [] ++ (if n.contains '?' then List.range F.kinds.size else F.loose).filter fun i => (F.kinds.getD i []).any fun k => isForm k && Fits.same k n
  let set := some'.foldl (fun (a : Array Bool) i => a.set! i true) (Array.replicate F.kinds.size false)
  F.all.toList.filterMap fun (f, i) => if set.getD i false then some f else none

/-- **What outside code can give there, where these are few.** Then each of them is a link of its own, and nothing is open. By the name of the group. -/
@[expose] def near : HashMap String (List String) :=
  let sizes := P.sizes
  match P.given with
  | none => ∅
  | some fs => let F := Fitters.of sizes fs; .ofList (P.counts.filterMap fun n => let few := F.get n; if few.length ≤ 10 then some (away n, few) else none)
@[expose] def nearOf (N : HashMap String (List String)) : Mitos.Region → Option (List String) | .group g => N[g]? | _ => none

/-- A method counts also if no value of its type gets into an interface by a step: reflection can make one. -/
@[expose] def groups : List Cli.Fact :=
  let fs := group (·.name.word) P.fns
  let is := group (·.word) (P.units.flatMap (·.impls))
  let ds := group (·.name.word) (P.units.flatMap (·.decls))
  let hand := ((values P.units).map (P.shown ·.text)) ++ (P.units.flatMap (·.impls)).map (P.shown ·.fn.text) ++ (P.fns.filter (·.method)).map (P.shown ·.name.text)
  let fitters := P.given.map (Fitters.of P.sizes)
  P.counts.map (fun n => set (away n) (match fitters with | none => hand | some F => (F.get n).map P.shown)) ++ set byHand hand ::
    P.wanted.map (fun m => set (byName m) ((is.getD m []).map (P.shown ·.fn.text) ++ ((fs.getD m []).filter (·.method)).map (P.shown ·.name.text))) ++
    P.units.map (fun u => set (inUnit u.name) (u.fns.map (P.shown ·.name.text) ++ u.decls.map (·.shown))) ++
    P.words.map fun w => set (byWord w) ((fs.getD w []).map (P.shown ·.name.text) ++ (ds.getD w []).map (·.shown))

/-! ### The facts of a function -/

/-- Where the calls of a function can go if what they call is not known, by the words of the way. A place that a reader says itself that it does not know can be any code. -/
structure Sites where
  ends : HashMap (String × String) (List Mitos.Region)
  /-- The methods of interfaces that it calls. -/
  asks : HashMap String (List Name)

@[expose] def sites (us : List Unit) : Sites :=
  let forms := formsOf us
  let blank : HashSet Name := .ofList (us.flatMap fun u => u.steps.filterMap fun | .dark d _ | .is d .any => some d | _ => none)
  us.foldl (init := ⟨∅, ∅⟩) fun t u => u.steps.foldl (init := t) fun t s => match s with
    | .call c =>
      let add (ws : List (String × Mitos.Region)) := ws.foldl (init := t.ends) fun m (w, r) =>
        m.alter (c.site.word, c.site.text ++ w) fun o => let rs := o.getD []; some (if rs.contains r then rs else r :: rs)
      let unknown := " calls something that is not known"
      match c.callee with
      | .known _ => t
      | .value p => let r : Mitos.Region := if blank.contains p then .any else .group byHand
        { t with ends := add [(unknown, r), (" calls a function that the library gives", if r = .group byHand then .group (away (shape forms p c.args)) else r)] }
      -- What a library gives has its methods from somebody who gave it to the library, and those are links.
      | .method _ m => { ends := add [(unknown, .group (byName m.word))], asks := t.asks.alter c.site.word fun o => let ms := o.getD []; some (if ms.contains m then ms else m :: ms) }
    | _ => t

@[expose] def ends (T : Sites) (a w : String) : List Mitos.Region := match T.ends.getD (a, w) [] with | [] => [if isBox a then .group byHand else .any] | rs => rs

/-- Why it is not known where a way leads. -/
@[expose] def says (a w : String) : String := w ++ match P.cause a w with | some w => ": " ++ w | none => ""

/-- What the reader for Go says of such a file, before the tag. -/
@[expose] def leftOut : String := " is left out by the build tag "
/-- Only a file that the build leaves out can put something there. Then the answer has to name the tag, and no function is a link. -/
@[expose] def unbuilt (a w : String) : Bool := ((P.says a w).splitOn leftOut).length > 1

/-- Two functions with one name are one thing for a person. That is no link, unless a function really calls itself. -/
@[expose] def ofWay (N : HashMap String (List String)) (T : Sites) (unit a b w : String) : List Cli.Fact :=
  if b = dark then (ends T a w).flatMap fun r => match nearOf N r with
    | some fs => if P.unbuilt a w then [hole unit (rel a b) (.name (P.name a)) r (P.says a w)] else
        fs.map fun f => link unit (how P.rels a f lent) (P.name a) (P.name f) (P.place a f)
    | none => [hole unit (rel a b) (.name (P.name a)) r (P.says a w)]
  else if P.name a = P.name b ∧ a ≠ b then [] else [link unit (how P.rels a b w) (P.name a) (P.name b) (P.place a b)]

/-- A question can start at a method of an interface. What it can be is known from the calls. `behind` says whether a function can stand behind a
method with this word. -/
@[expose] def ofAsk (T : Sites) (behind : String → String → Bool) (unit a b w : String) : List Cli.Fact :=
  ((T.asks.getD a []).filter fun m => b = dark ∧ !w.endsWith " calls a function that the library gives" ∨ b ≠ m.text ∧ behind m.word b).map fun m =>
    if b = dark then hole unit "takes" (.name (P.shown m.text)) (.group (byName m.word)) ((if isBox a then "a library" else P.shown a) ++ " calls it on something that is not known")
    else link unit "takes" (P.shown m.text) (P.shown b) (P.place a b)

/-! ### What a reader could not say -/

/-- A unit that was not read can have anything. -/
@[expose] def end' (n : Name) : Mitos.Region :=
  if n.text ≠ "" then .name (P.shown n.text) else if n.word ≠ "" then .group (byWord n.word) else if P.units.any (·.name == n.unit) then .group (inUnit n.unit) else .any
@[expose] def src' (u : Unit) (n : Name) : Mitos.Region := if n.text = "" then .group (inUnit u.name) else .name (P.shown n.text)

/-- The sets of a unit, or none if one of them has a name without a text. Then the facts that say who is in them. -/
@[expose] def whole (u : Unit) : List (String × List Name) := if u.sets.all fun s => s.2.all (·.text != "") then u.sets else []
@[expose] def sets (u : Unit) : List Cli.Fact := (whole u).map fun (s, ns) => set (inSet u.name s) (ns.map (P.shown ·.text))
/-- A side of a gap. `other` is for one that is no set. -/
@[expose] def side (names : List String) (u : Unit) (n : Name) (other : Mitos.Region) : Mitos.Region :=
  if n.isSet then if names.contains n.text then .group (inSet u.name n.text) else .any else other

@[expose] def gap (names : List String) (u : Unit) (g : Gap) : List Cli.Fact :=
  let src := side names u g.src (P.src' u g.src)
  let dst := if g.dst = [] then [Mitos.Region.any] else g.dst.map fun n => side names u n (P.end' n)
  P.rels.flatMap fun rel => dst.map fun dst => hole u.name rel src dst (if g.at' = "" then g.why else s!"{g.at'} {g.why}")

/-- A name that the compiler does not resolve is a hole to all that have this word, and to anything without a word, in a question that is about names. -/
@[expose] def ref (u : Unit) (r : Ref) : List Cli.Fact :=
  if r.dst.text = "" then (P.refs r.how).toList.map fun rel => hole u.name rel (P.src' u r.src) (P.end' r.dst) s!"{r.at'} {if r.dst.word = "" then "gets to parts of an object without their names" else s!"can mean {r.dst.word}, and the compiler does not say so"}"
  else (P.refs r.how).toList.map fun rel => link u.name rel (P.shown r.src.text) (P.shown r.dst.text) r.at'

@[expose] def loose (u : Unit) : Step → List Cli.Fact
  | .call c => match c.callee with
    | .known f => if P.wild f.text then [hole u.name "uses" .any (.group byHand) s!"{c.site.text} calls {f.text}, which can put anything anywhere"] else []
    | _ => []
  | _ => []

/-! ### All facts -/

/-- The lines of the functions in each thing that has some, such as a class. -/
@[expose] def inside (u : Unit) : HashMap String (List Nat) :=
  u.decls.foldl (init := ∅) fun m d => if d.kind = "func" ∨ d.kind = "method" then
    m.alter (".".intercalate (d.shown.splitOn ".").dropLast) fun o => some (d.first :: o.getD []) else m

/-- Whether it has lines of its own. A name with lines takes over what is in them, so a module, a class with methods in it, and a function without a name have none. -/
@[expose] def lined (holds : HashMap String (List Nat)) (d : Decl) : Bool :=
  d.first != 0 && d.kind != "inner" && d.kind != "module" && !(holds.getD d.shown []).any fun n => d.first ≤ n && n ≤ d.last

@[expose] def decl (u : Unit) (holds : HashMap String (List Nat)) (d : Decl) : Cli.Fact :=
  .name u.name (P.rels.headD "uses") d.shown (if d.file = "" then none else some d.file) (if d.note = "" then none else some d.note) d.registered
    (if lined holds d then some ⟨d.shown, d.file, d.first, d.last, ""⟩ else none)

@[expose] def ofUnit (u : Unit) : List Cli.Fact :=
  P.rels.map (.read u.name · (P.who u.name)) ++ u.asked.map (.asked (some u.name) ·) ++ u.decls.map (let holds := inside u; P.decl u holds) ++ u.refs.flatMap (P.ref u) ++ (let names := (whole u).map (·.1); P.sets u ++ u.gaps.flatMap (P.gap names u)) ++ u.steps.flatMap (P.loose u)

/-- The unit of each function, and its word. -/
@[expose] def homes : HashMap String (String × String) := .ofList (P.units.flatMap fun u => u.fns.map fun F => (F.name.text, (u.name, F.name.word)))
@[expose] def home : String := (P.units.map (·.name)).headD ""
@[expose] def unitOf (H : HashMap String (String × String)) (a : String) : String := ((H[a]?).map (·.1)).getD P.home

/-- Whether this way is only for a question that starts there. Then somebody else leads to the same in its own right, so nothing that runs can be lost by it. -/
@[expose] def through (a b w : String) : Bool := w == "" && b != dark && P.only.contains (a, b) && match P.giver[(a, b)]? with
  | some c => c != a && (P.own.contains (c, b) || P.ans.goes.contains (c, b, "") && !P.only.contains (c, b) && !(isBox c && isBox b))
  | none => false
/-- A way through a parameter. A library is no start of a question. -/
@[expose] def handed (unit a b : String) : List Cli.Fact :=
  if isBox a || P.name a = P.name b then [] else [link unit "takes" (P.name a) (P.name b) (P.place a b)]

@[expose] def facts : List Cli.Fact :=
  let T := sites P.units
  let N := P.near
  let H := P.homes
  let less := P.thin
  -- In C++ the word of a method is its place in the table of a class, and its function has the word of its symbol.
  let fits : HashSet (String × String) := .ofList (P.units.flatMap fun u => u.impls.map fun i => (i.word, i.fn.text))
  P.groups ++ P.units.flatMap P.ofUnit ++ ((if less then P.few.map fun (a, b) => link P.home "keeps" (boxName a) (boxName b) "" else []) ++ (if less then P.mixed.map fun (a, b) => link P.home "keeps" a b "" else []) ++ P.ans.goes.toList.flatMap fun (a, b, w) =>
    if less && isBox a && isBox b then [] else if P.through a b w then P.handed (P.unitOf H a) a b else P.ofWay N T (P.unitOf H a) a b w ++ P.ofAsk T (fun m b => (H[b]?).any (·.2 == m) || fits.contains (m, b)) (P.unitOf H a) a b w) ++
  ((P.own.toList.flatMap fun ((a, b), at') => if P.name a = P.name b then [] else [link (P.unitOf H a) (rel a b) (P.name a) (P.name b) at']) ++
  P.starts.flatMap fun (a, b, at') => if isBox a || P.name a = P.name b then [] else [link (P.unitOf H a) "takes" (P.name a) (P.name b) at'])

end Program

end Ir
