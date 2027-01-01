import Gaps

/-!
# Whether a coercion was used, by what it leaves

Lean unfolds a coercion, so nothing names it. But each use leaves the constants of its function: `instance : Coe Own At := ⟨.own⟩` leaves one more `At.own`. So the ones in the
compiled term are counted, and the ones that the source writes.
-/

set_option autoImplicit false

open Lean Registered

/-- What is left of a coercion in a term. -/
structure Left where
  /-- The constants in the function that it is, or none if that is not known. The types of its arguments are gone, as `Foo` in `⟨fun (x : Foo) => x.n⟩`. -/
  all : List Name := []
  /-- The one that stands around all of it. Each use leaves it. Of the others some can go, such as an instance that Lean unfolds too. -/
  head : Option Name := none
  deriving Inhabited

def leftOf (m : Source) (n : Name) : Left := Id.run do
  let some v := (m.find? n).bind (·.value? (allowOpaque := true)) | return {}
  let mut v := v
  while v.isLambda do v := v.bindingBody!
  let mut inside := false
  -- A class around the one of Lean has a constructor of its own.
  repeat
    let some (.str c "mk") := v.getAppFn.constName? | break
    unless isClass m.env c && v.getAppNumArgs != 0 do break
    v := v.appArg!
    while v.isLambda do v := v.bindingBody!
    inside := true
  let all := v.getUsedConstants.toList
  -- Lean unfolds a function with `coe_decl` too.
  if !inside || (v.find? (·.isProj)).isSome || all.any (Meta.coeDeclAttr.hasTag m.env) then return {}
  return { all, head := v.getAppFn.constName? }

/-- How often each of these constants is in a term. What a term shares counts each time. -/
partial def occurrences (wanted : NameSet) (e : Expr) : NameMap Nat := ((go e).run {}).1
where
  add (a b : NameMap Nat) : NameMap Nat := b.foldl (fun a n k => a.insert n (k + (a.find? n).getD 0)) a
  go (e : Expr) : StateM (Std.HashMap Expr (NameMap Nat)) (NameMap Nat) := do
    if let .const n _ := e then return if wanted.contains n then ({} : NameMap Nat).insert n 1 else {}
    if let some r := (← get)[e]? then return r
    let r ← match e with
      | .app f a => return add (← go f) (← go a)
      | .lam _ t b _ | .forallE _ t b _ => return add (← go t) (← go b)
      | .letE _ t v b _ => return add (add (← go t) (← go v)) (← go b)
      | .mdata _ b | .proj _ _ b => go b
      | _ => pure {}
    modify (·.insert e r)
    return r

/-- Syntaxes of Lean that keep each name in them: what is written there is in the term, once for each time. A pattern, a type behind `:` and a tactic do not. -/
def keeping : List Name := [``Parser.Command.declaration, ``Parser.Command.definition, ``Parser.Command.abbrev, ``Parser.Command.declValSimple, ``Parser.Term.app, ``Parser.Term.paren,
  ``Parser.Term.tuple, ``Parser.Term.anonymousCtor, ``Parser.Term.namedArgument, ``Parser.Term.fun, ``Parser.Term.basicFun, ``Parser.Term.let, ``Parser.Term.letDecl, ``Parser.Term.letIdDecl,
  ``Parser.Term.pipeProj, ``Parser.Term.proj, ``Parser.Term.structInst, ``Parser.Term.structInstFields, ``Parser.Term.structInstField, ``Parser.Term.structInstFieldDef, ``Parser.Term.match, ``Parser.Term.matchAlts,
  ``Parser.Term.matchAlt, ``Parser.Term.cdot, ``termIfThenElse, `«term[_]», `«term_++_», `«term_<|_», `«term_::_», nullKind]

/-- The places of the names that stay. -/
partial def staying (stx : Syntax) : List String.Pos.Raw := match stx with
  | .ident .. => stx.getPos?.toList
  | .node _ k args =>
    if k == ``Parser.Term.dotIdent then stx.getPos?.toList
    else if !keeping.contains k then []
    -- The patterns of an alternative are its second part.
    else args.toList.zipIdx.flatMap fun (x, i) => if k == ``Parser.Term.matchAlt && i == 1 then [] else staying x
  | _ => []

inductive Used where | no | yes | unknown
  deriving BEq

/-- Where the index has each name, for the names that coercions leave. -/
def Source.written (m : Source) (wanted : NameSet) : NameMap (List Position) := m.index.references.foldl (init := {}) fun out r info => match r with
  | .const _ n => if wanted.contains n.toName then out.insert n.toName (info.usages.toList.map fun u => ⟨u.startPosLine + 1, u.startPosCharacter⟩) else out
  | _ => out

/-- Whether the declaration `d` used a coercion that leaves `left`. `values` are its constants, and `alone` says that no other coercion here leaves the same. So
there was none if the one around all of it is there only as often as it is written where it stays. And there was one if one of them is there more often than it is written at all. -/
def usedIn (p : Project) (values : List ConstantInfo) (map : FileMap) (written : NameMap (List Position)) (defaults : NameSet) (d : Name) (stx : Syntax) (left : Left) (alone : Bool) : Used := Id.run do
  let wanted := left.all.foldl (·.insert ·) ({} : NameSet)
  let count (cs : List ConstantInfo) : NameMap Nat := cs.foldl (init := {}) fun s c =>
    [some c.type, c.value? (allowOpaque := true)].reduceOption.foldl (fun s e => (occurrences wanted e).foldl (fun s n k => s.insert n (k + (s.find? n).getD 0)) s) s
  let (all, own) := (count values, count (values.filter (·.name == d)))
  let stay := (staying stx).map map.toPosition
  let inside (at_ : Position) : Bool := (stx.getPos?.any fun a => !at_.lt (map.toPosition a)) && stx.getTailPos?.any fun b => at_.lt (map.toPosition b)
  let places (n : Name) := ((written.find? n).getD []).filter inside
  let many (s : NameMap Nat) (n : Name) := (s.find? n).getD 0
  if left.head.any fun n => many all n ≤ (places n).countP stay.contains then return .no
  if alone && left.all.any fun n => p.own n && !defaults.contains n && many own n > (places n).length then return .yes
  return .unknown
