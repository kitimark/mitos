module

public import Ir.Rows.ScriptNet
public import Ir.Rows.GoNet
public import Ir.Rows.C
public import Ir.Rows.Format

public section

/-! # The rows of all languages, and which one a name has -/

namespace Ir.Rows

def all : List Row := Script.all ++ Script.net ++ Go.all ++ Go.net ++ C.all

/-- A method of a library that has no row can still be one that the project gave this object. Then it runs, next to what the library does. -/
def ofObject (name : String) : Row :=
  { callee := "", word := "", more := true, body := [.load (.its "f") (.arg 0) (.fix s!".{name}"), .call (.own (.its "f")) [.arg 0, .from 1] [.out 0]] }

/-- `js axios.*.get` is for `js axios.Axios.get`. -/
def anyType (t : String) : String :=
  match t.splitOn "." with
  | p :: r@(_ :: _) => p ++ ".*." ++ r.getLast!
  | _ => t

def scripts (change : Row → Row := id) : Once Name (Option Row) :=
  let rs := (Script.all ++ Script.net).map change
  let exact := table rs (fun n => Script.canon n.text) fun _ => false
  let wide := table rs (fun n => anyType (Script.canon n.text)) fun _ => false
  ⟨fun n => exact.ask n <|> wide.ask n, 0⟩

/-- `own`: a unit of the project. -/
def find (own : String → Bool) (kept : Script.Kept := {}) : Once Name (Option Row) :=
  let script := scripts (Script.fitted kept)
  let go := table (Go.all ++ Go.net) (fun n => Go.canon n.text) own
  let c := table C.all (·.text) own
  -- What a router of the project does is in its code. Which operation that is, only the rows of this package say, so they stand next to the code.
  let pack (r : Row) : String := match ((r.callee.dropWhile fun c => c == '(' || c == '*').copy.splitOn "/").reverse with | n :: path => "/".intercalate ((n.splitOn ".").headD "" :: path).reverse | [] => ""
  let telling : Std.HashSet String := .ofList (Go.net.filterMap fun r => if r.dos.any fun | .tell .. => true | _ => false then some (pack r) else none)
  let served := table (Go.net.filter (telling.contains <| pack ·)) (fun n => Go.canon n.text) fun _ => false
  let ask (n : Name) : Option Row :=
    if own n.unit then if n.text.endsWith "ServeHTTP" then none else (served.ask n).map ({ · with more := true })
    else if n.unit == "library" then match script.ask n with
      | some r => some r
      | none => match (n.text.splitOn ".").reverse with
        | m :: _ :: _ => if n.text.startsWith "get " || n.text.startsWith "set " then none else some (ofObject m)
        | _ => none
    else if n.unit == "" && isPart n.text then
      if let some r := script.ask n then some r else match n.text.splitOn " " with | how :: rest => Script.part kept how (" ".intercalate rest) | [] => none
    else if n.unit == "" then c.ask { n with text := C.canon n.text }
    else go.ask n
  ⟨ask, 0⟩

/-- These words keep another object beside one, and these a description. -/
def partWords : List String := ["assign", "setPrototypeOf", "Proxy"]
/-- Here nobody sees which keys a description has. -/
def descriptionWords : List String := ["defineProperties", "__defineGetter__", "__defineSetter__"]

/-- Is what this place has only looked at in its unit? `Object.getPrototypeOf(x) === Object.prototype` puts nothing into the prototype, and most code that asks for one does this. -/
def onlySeen (u : Unit) (p : Name) : Bool := Id.run do
  let mut all : Std.HashSet String := .ofList [p.text]
  for _ in [0:8] do
    let n := all.size
    for s in u.steps do if let .copy d s := s then if all.contains s.text then all := all.insert d.text
    if all.size == n then break
  return all.toList.all (fun t => (t.splitOn u.name).head! == "") && !u.steps.any fun
    | .store p _ s => all.contains p.text || all.contains s.text
    | .call c => c.args.any fun a => all.contains a.text && !(match c.callee with | .method _ m => m.unit == "" && m.text.startsWith "get " | _ => false)
    | .copy d s => all.contains s.text && (d.text.contains '{' || d.text.contains '[' || d.text.endsWith " result" || d.text.endsWith " exports")
    | _ => false

/-- What the code of these units keeps beside an object, and the names that it makes. -/
def keptIn (us : List Unit) : Script.Kept :=
  let last (t : String) (by_ : String) : String := (t.splitOn by_).getLast!
  let names (s : Step) : List Name := match s with | .call c => (Callee.name c.callee).toList | .is _ (.func f) => [f] | _ => []
  let words : Std.HashSet String := us.foldl (fun m u => u.steps.foldl (fun m s => (names s).foldl (fun m n => if n.unit == "library" then m.insert (last (last n.text ".") " ") else if n.unit == "" then m.insert (last n.text " ") else m) m) m) ∅
  let hooks : Std.HashSet String := us.foldl (fun h u => u.impls.foldl (fun h i => h.insert i.word) h) ∅
  -- A part is a place whose name ends with it. A row writes some too.
  let ofRows := (Script.all ++ Script.net).flatMap fun r => r.dos.filterMap fun | .store _ (.fix p) _ => if p.startsWith "." then some (p.drop 1).copy else none | _ => none
  -- `Symbol.iterator` as a value is a key.
  let symbol (m : Std.HashSet String) (o : Name) : Std.HashSet String := match o.text.splitOn "js.SymbolConstructor." with | [_, s] => m.insert ("@@" ++ s) | _ => m
  let made : Std.HashSet String := us.foldl (init := .ofList ofRows) fun m u => u.impls.foldl (init := u.steps.foldl (init := m) fun m s => match s with
    | .is d v => let m := m.insert (last d.text "."); (match v with | .text t => m.insert t | .obj o _ => symbol m o | _ => m)
    | .copy d _ => m.insert (last d.text ".")
    | .call c => c.outs.foldl (fun m o => m.insert (last o.text ".")) ((Callee.name c.callee).elim m (symbol m))
    | .store _ p _ => if p.startsWith "." then m.insert (p.drop 1).copy else m
    | _ => m) fun m i => m.insert (last i.word " ")
  -- `Object.create(null)` keeps nothing, and with a second argument it is a description.
  let calls (w : String) (is : Unit → Call → Bool) : Bool := words.contains w && us.any fun u => u.steps.any fun
    | .call c => (match c.callee with | .known f => f.unit == "library" && f.text.endsWith ("." ++ w) && is u c | _ => false)
    | .is _ (.func f) => f.unit == "library" && f.text.endsWith ("." ++ w)
    | _ => false
  let given (c : Call) (i : Nat) : Bool := (c.args[i]?).any (·.text != "")
  let all := descriptionWords.any words.contains || calls "create" fun _ c => given c 2
  -- The key of `defineProperty` is most often a text that stands there. If one is not, it can be each name.
  let keys : List (Option String) := if !words.contains "defineProperty" then [] else us.flatMap fun u =>
    let text := textOf u
    u.steps.filterMap fun
      | .call c => (match c.callee with | .known f => if f.unit == "library" && f.text.endsWith ".defineProperty" then some ((c.args[2]?).bind text.ask) else none | _ => none)
      | .is _ (.func f) => if f.unit == "library" && f.text.endsWith ".defineProperty" then some none else none
      | _ => none
  let known : Std.HashSet String := .ofList (keys.filterMap id)
  let described : String → Bool := if all || keys.contains none then fun _ => true else if keys.isEmpty then fun _ => false else fun n => n == "*" || known.contains n
  { parts := partWords.any words.contains || calls "create" (fun _ c => given c 1) || calls "getPrototypeOf" fun u c => c.outs.any fun o => o.text != "" && !onlySeen u o
    descriptions := described
    proxies := words.contains "Proxy", makes := made.contains, hooked := hooks.contains }

/-! ### Methods of a library that a value of an interface has

A call of an interface can go to a type of the library, `s.RegisterService` to `(*grpc.Server).RegisterService`. That method gets the steps of its row too, once for the
whole program. If the interface has a row of its own, that one says more, since it stands at the call: then the call goes on only to types of the project.
This pass is for the exact rule, which needs no promise of a reader. -/

def hosted (f : Name) : Name := { fact ("‹row› " ++ f.text) with word := "" }

/-- The function with the steps of this row. -/
def host (find : Name → Option Row) (nr : Nat) (f : Name) : List Step × List Fn :=
  match find f with
  | none => ([], [])
  | some r =>
    let h : Here := ⟨factUnit, nr, "", [], [], fun _ => none⟩
    let ps := (List.range r.arity).map fun i => h.own (.par "it" i)
    let os := (List.range r.results).map fun i => h.own (.res "it" i)
    let x := r.at' { h with args := ps, outs := os } (hosted f).text
    (unsaid ⟨find, fun _ => none, fun _ => false⟩ r ⟨h.its "it", .known f, ps, os⟩ ++ x.1, ⟨hosted f, "", true, ps, os⟩ :: x.2)

def methods (own : String → Bool) (find : Name → Option Row) (us : List Unit) : List Unit :=
  let words := Std.HashSet.ofList (all.filterMap fun r => if r.more && r.callee.startsWith "(" && !r.callee.startsWith "(*" then some r.word else none)
  let fns := (us.flatMap fun u => u.impls.filterMap fun i => if (find i.fn).isSome then some i.fn else none).eraseDups
  let made := fns.zipIdx.map fun (f, k) => host find k f
  let unit := facts all
  us.map (fun u => { u with
    impls := u.impls.flatMap fun i => if (find i.fn).isSome then { i with fn := hosted i.fn } :: (if own i.fn.unit then [i] else []) else if words.contains i.word then [i, { i with word := ofProject i.word }] else [i]
    steps := u.steps.map fun
      | .call c => match c.callee with
        | .method p m => if words.contains m.word && (find m).any (·.more) then .call { c with callee := .method p { m with word := ofProject m.word } } else .call c
        | _ => .call c
      | s => s }) ++
  [{ unit with fns := unit.fns ++ made.flatMap (·.2), steps := made.flatMap (·.1) }]

/-- The functions of an object of a library that have a row, by their last name: `get` and the others of `library axios.axios`. What takes one off, as `const { get } = axios`
and `axios[key]` do, has that function then. -/
def membersOf : String → List (String × String) :=
  let rs := Script.net.filterMap fun r => if r.callee.startsWith "js " && !r.callee.startsWith "js get " && !r.callee.startsWith "js set " && r.callee != "js axios.*.use" then some (r.callee.drop 3).copy else none
  let front (t : String) := ".".intercalate (t.splitOn ".").dropLast
  let m := group front rs
  fun o =>
    if ["globalThis", "window", "self", "global"].contains o then rs.filterMap fun r => if ["fetch", "EventSource", "WebSocket"].contains r then some (r, s!"library js.{r}") else none else
    ((m.getD o [] ++ m.getD ((o.splitOn ".").head! ++ ".*") []).map fun r => let n := (r.splitOn ".").getLast!; (n, s!"library {o}.{n}")).eraseDups

/-- Each object of a library with its functions, once for the whole program. -/
def withMembers (us : List Unit) : List Unit := Id.run do
  let mut seen : Std.HashSet String := ∅
  let mut out := []
  for u in us do
    let mut more := []
    for s in u.steps do if let .is _ (.obj o _) := s then if o.unit == "library" && o.text.startsWith "library " && !seen.contains o.text then
      seen := seen.insert o.text
      for (n, f) in membersOf ((Script.canon o.text).drop 3).copy do
        -- A name that only a run knows can be each of them for the language itself. For a package it is not known, which is said below.
        for at_ in (["." ++ n] ++ if o.text.startsWith "library js." then ["{*}"] else []) do more := .is (o.sub at_) (.func ⟨"library", n, f⟩) :: more
      if o.text == "library axios.axios" || o.text == "library axios.default" then more := .is (o.sub ".defaults") (.obj ⟨"", "", "‹shared› axios"⟩ 0) :: more
      -- What a package has under a name that is computed, nobody says.
      unless o.text.startsWith "library js." do more := .is (o.sub "{*}") (.obj ⟨"", "", "outside"⟩ 0) :: more
    out := (if more.isEmpty then u else { u with steps := u.steps ++ more }) :: out
  return out.reverse

/-- Variables of a library that hold an object of the rows. `http.Handle` writes into this one, and `http.DefaultServeMux.ServeHTTP` reads it. -/
def holds (s : Step) : Step := match s with
  | .is d (.obj o n) => if o.text == "outside" && d.text == "net/http.DefaultServeMux" then .is d (.obj ⟨"", "", "‹shared› " ++ d.text⟩ n) else s
  | _ => s

/-- Is an object kept beside another one here? Then each read of a part in the code has more steps. -/
def heavy (k : Script.Kept) : Bool := k.parts || k.proxies || k.descriptions "*"

/-- **What connects two files**: one names something of the other one or imports it, one writes a part of the global object that the other one names, or one puts something into a
part of an object of a library that the other one reads there, such as `console.log`. An object gets from one group to another one only through code outside, and what comes from there is `outside` and not that object. What is
thrown is left out, or each file with a `catch` would be in one group: an object with a handler or a prototype of its own that is thrown through a library into a program that does not know
it has too few steps. An object of a library that a call gives, as `make()`, has no name, and it is another one in each file. -/
def joins (us : List Unit) : List (String × String) := Id.run do
  let units : Std.HashSet String := .ofList (us.map (·.name))
  let isGlobal (n : Name) : Bool := n.unit == "" && n.text.startsWith "far ."
  -- Where an object of a library with a name gets to, by the names and the calls of functions that are known.
  let params := group (·.1) (us.flatMap fun u => u.fns.map fun F => (F.name.text, F.params))
  let ways := group (·.1) (us.flatMap fun u => u.steps.flatMap fun (s : Step) => match s with
    | .copy d s => [(s.text, d.text)]
    | .call { callee := .known f, args, .. } => (params.getD f.text []).flatMap fun (_, ps) => (args.zip ps).filterMap fun (a, p) => if a.text == "" || p.text == "" then none else some (a.text, p.text)
    | _ => [])
  let isShared (o : Name) : Bool := o.unit == "library" && o.text.startsWith "library "
  let mut at' : Std.HashMap String (List String) := ∅
  let mut todo := us.flatMap fun u => u.steps.filterMap fun | .is d (.obj o _) => if isShared o then some (d.text, o.text) else none | _ => none
  repeat
    let (p, o) :: rest := todo | break
    todo := rest
    unless (at'.getD p []).contains o do
      at' := at'.insert p (o :: at'.getD p [])
      todo := ((ways.getD p []).map fun (_, d) => (d, o)) ++ todo
  let mut written : Std.HashSet String := ∅
  for u in us do
    -- A text is no object.
    let objects : Std.HashSet String := .ofList (u.steps.flatMap fun (s : Step) => match s with | .is _ (.text _) | .is _ (.mix _) | .join .. | .store .. => [] | .is d _ | .copy d _ | .load d _ _ | .dark d _ => [d.text] | .call c => c.outs.map (·.text))
    let isOne (v : Name) : Bool := v.text != "" && (v.unit != u.name || v.word != "" || objects.contains v.text)
    for s in u.steps do match s with
      | .copy d s =>
        if isGlobal d then written := written.insert d.text
        -- `console.log = f` writes the place by its name.
        if d.unit == "library" && isOne s then
          written := written.insert s!"object {d.text}"
      | .store p f v => if isOne v then for o in at'.getD p.text [] do written := written.insert s!"object {o}{f}"
      | _ => pure ()
  let mut out := []
  for u in us do
    let named (n : Name) : Option String := if n.unit == u.name then none else if units.contains n.unit then some n.unit else if isGlobal n && written.contains n.text then some n.text
      else if n.unit == "library" && written.contains s!"object {n.text}" then some s!"object {n.text}" else none
    let names (s : Step) : List Name := match s with
      | .copy d s => [d, s] | .load d p _ => [d, p] | .store p _ s => [p, s] | .join d a b => [d, a, b] | .dark d _ => [d]
      | .is d v => d :: (match v with | .func f => [f] | .obj o _ => [o] | _ => [])
      | .call c => (match c.callee with | .known f => [f] | .value p => [p] | .method p _ => [p]) ++ c.args ++ c.outs
    let mut to : Std.HashSet String := .ofList (u.imports.filter units.contains)
    for s in u.steps do
      for n in names s do if let some x := named n then to := to.insert x
      -- A part with its name is written and read by that name, and one without it at a place for all of them, so the same path meets.
      if let (some p, f) := (match s with | .load _ p f | .store p f _ => (some p, f) | _ => (none, "")) then
        for o in at'.getD p.text [] do if written.contains s!"object {o}{f}" then to := to.insert s!"object {o}{f}"
    for x in to do out := (u.name, x) :: out
  return out

/-- A number for each name, and the same one for two that are joined. It goes from name to name, and nobody trusts it: `groups` looks at each pair. -/
def numbers (names : List String) (pairs : List (String × String)) : Std.HashMap String Nat := Id.run do
  let near := pairs.foldl (init := (∅ : Std.HashMap String (List String))) fun m (a, b) => (m.insert a (b :: m.getD a [])).insert b (a :: (m.insert a (b :: m.getD a [])).getD b [])
  let mut of_ : Std.HashMap String Nat := ∅
  for (u, i) in names.zipIdx do
    let mut todo := [u]
    repeat
      let x :: rest := todo | break
      todo := rest
      unless of_.contains x do
        of_ := of_.insert x i
        todo := near.getD x [] ++ todo
  return of_

/-- The group of each name. If the numbers were wrong, all would be one group. -/
def groupsBy (names : List String) (pairs : List (String × String)) : Once String Nat :=
  let of_ := numbers names pairs
  if pairs.all fun (a, b) => of_.getD a 0 == of_.getD b 0 then ⟨fun u => of_.getD u 0, 0⟩ else ⟨fun _ => 0, 0⟩

/-- **Two that are joined are in one group.** -/
theorem groupsBy_joined {names : List String} {pairs : List (String × String)} {a b : String} (h : (a, b) ∈ pairs) : (groupsBy names pairs).ask a = (groupsBy names pairs).ask b := by
  simp only [groupsBy]
  split
  · rename_i ok; simpa using List.all_eq_true.1 ok _ h
  · rfl

def groups (us : List Unit) : Once String Nat := groupsBy (us.map (·.name)) (joins us)

/-- So a file is in the group of each one that it names, imports, or shares a global name with. -/
theorem groups_joined {us : List Unit} {a b : String} (h : (a, b) ∈ joins us) : (groups us).ask a = (groups us).ask b := groupsBy_joined h

#guard let g := (groupsBy ["a", "b", "c", "d"] [("a", "far .x"), ("c", "far .x"), ("d", "b")]).ask; g "a" == g "c" && g "b" == g "d" && g "a" != g "b"

/-- The units in parts that can be solved apart, the large groups by themselves and the small ones together. -/
def apart (us : List Unit) : List (List Unit) :=
  let of_ := groups us
  let by' := us.foldr (init := (∅ : Std.HashMap Nat (List Unit))) fun u m => let i := of_.ask u.name; m.insert i (u :: m.getD i [])
  let size (us : List Unit) : Nat := us.foldl (fun n u => n + u.steps.length) 0
  let (large, small) := (by'.toList.mergeSort (·.1 ≤ ·.1)).map (·.2) |>.partition (size · > 3000)
  large ++ (if small.isEmpty then [] else [small.flatten])

/-- The rows of each unit. A file that keeps something beside an object makes them longer only for the units that it is connected with. Groups that keep the same share one table. -/
def rowsIn (us : List Unit) (own : String → Bool) : List (List Unit × Script.Kept × Once Name (Option Row)) :=
  let make (us : List Unit) := let kept := keptIn us; (us, kept, find own kept)
  if !heavy (keptIn us) then [make us] else
  let of_ := groups us
  let by' := us.foldr (init := (∅ : Std.HashMap Nat (List Unit))) fun u m => let i := of_.ask u.name; m.insert i (u :: m.getD i [])
  let sign (us : List Unit) : Nat := let k := keptIn us; (if k.parts then 1 else 0) + (if k.proxies then 2 else 0) + (if k.descriptions "*" then 4 else 0)
  let signs : Std.HashMap Nat Nat := by'.fold (init := ∅) fun m i us => m.insert i (sign us)
  (List.range 8).filterMap fun k => match us.filter fun u => signs.getD (of_.ask u.name) 0 == k with | [] => none | us => some (make us)

def grown (us : List Unit) (own : String → Bool) : List Unit :=
  let tables := rowsIn us own
  let of_ : Std.HashMap String Nat := .ofList (tables.zipIdx.flatMap fun ((us, _), i) => us.map fun u => (u.name, i))
  let rowsOf (u : Unit) : Script.Kept × Once Name (Option Row) := (tables[of_.getD u.name 0]?).elim ({}, find own) (·.2)
  -- A read of a part runs nothing if no unit has a getter of this name and nothing is kept beside an object. Most calls of a program in JavaScript are such ones.
  let idle (kept : Script.Kept) (rows : Once Name (Option Row)) (s : Step) : Bool :=
    match s with | .call c => (match c.callee with | .method _ m => m.unit == "" && isPart m.text && !kept.hooked m.word && (rows.ask m).isNone | _ => false) | _ => false
  let us := us.map fun u => let (k, r) := rowsOf u; { u with steps := u.steps.filter (!idle k r ·) }
  let us := us.map fun u => { u with steps := u.steps.map holds }
  let us := withMembers (Format.withFills Go.canon (Format.withUnset <| Format.withUrls (us.map (Format.withTags <| Format.withFormats Go.canon ·))))
  -- The methods of a library that stand once for the whole program have the most that any of them needs.
  let most := (tables.getLast?).elim (find own) (·.2.2)
  methods own most.ask (us.map fun u => u.withRows (rowsOf u).2.ask)

end Ir.Rows
