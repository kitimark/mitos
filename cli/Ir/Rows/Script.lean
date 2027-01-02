module

public import Ir.Rows.Basic

public section

/-!
# What the library of JavaScript does, for TypeScript and JavaScript

Argument 0 is `this`. The parts of an object are as the reader writes them: `.name`, `[0]`, `{*}` for all that have a name, `[*]` for all elements, `{?}` and `[?]`
for those whose name is not known, and `<await>` for what comes out of a promise. All that begins with a space is the library's own.
-/

namespace Ir.Rows.Script
open Ir.Rows

instance : Coe Own At := ⟨.own⟩
abbrev a (i : Nat) : At := .arg i
/-- A place of this call. -/
abbrev l (s : String) : Own := .its s
/-- The same as a source. -/
abbrev v (s : String) : At := .own (.its s)
abbrev out : Own := .out 0
/-- Nothing is ever there. -/
abbrev no : At := v "nothing"
def ret (s : At) : Do := .put out s
def at' (d : Own) (x : At) (p : String) : Do := .load d x (.fix p)
def to (x : At) (p : String) (s : At) : Do := .store x (.fix p) s

/-- The word is the last part of the name. -/
def row (name : String) (body : List Do) (made : List Made := []) : Row :=
  { callee := "js " ++ name, word := (name.splitOn ".").getLast!, body, made }
def rows (type : String) (names : List String) (body : List Do) (made : List Made := []) : List Row := names.map fun n => row s!"{type}.{n}" body made
/-- It calls nothing, keeps nothing, and gives nothing that leads anywhere. -/
def nothing (type : String) (names : List String) : List Row := rows type names []

/-! ### Lists and what can be walked through -/

/-- What the language reads by a name: the part, and what runs if it has an accessor. `deep` adds what is kept beside the object. -/
def ask (d : Own) (x : At) (name : String) : List Do := [at' d x s!".{name}", .method x s!"get {name}" [x] [d]]
/-- It reads this too, and only an accessor of the object itself is looked for (`deep`): a list is asked for its length at each call, and nobody describes that one. -/
def peek (x : At) (name : String) (outs : List Own := []) : Do := .method x s!"get {name}" [x, x] outs
/-- It asks for a function and calls it. -/
def runs (d : String) (x : At) (name : String) (args : List At) (outs : List Own) : List Do := ask (l s!"{d} {name}") x name ++ [.call (v s!"{d} {name}") (x :: args) outs]
/-- `d` gets each element of `x`, also if `x` is an object of the project with an iterator. An iterator that is left early is told so. -/
def walk (d : String) (x : At) (sym := "@@iterator") : List Do :=
  [peek x "length", peek x "*" [l d], at' (l d) x "[*]"] ++ runs d x sym [] [l s!"{d} it"] ++ runs d (v s!"{d} it") "next" [] [l s!"{d} r"] ++ runs d (v s!"{d} it") "return" [] [] ++ ask (l d) (v s!"{d} r") "value"
def add (x s : At) : List Do := [to x "[*]" s, to x "[?]" s]
/-- A new list with these. -/
def list (d : Own) (xs : List At) : List Do := .make d s!"list {repr d}" :: xs.flatMap (add d)
/-- A constructor: `self` is the new object, or `this` if a class of the project stands below it. -/
def born (name : String) : List Do := [.make (l "new") name, .put (l "self") (a 0), .without 0 (l "self") (v "new"), ret (v "self")]
abbrev self : At := v "self"
/-- What makes another object of the class of `x` runs its constructor. -/
def species (x : At) (args : List At) : List Do :=
  ask (l "class") x "constructor" ++ ask (l "class") (v "class") "@@species" ++ [.make (l "other") "other", .call (v "class") (v "other" :: args) []]
/-- What makes a text, a number or a key of a value asks it. A list is asked for `join`, and an error for its name. -/
def texted (x : At) : List Do := ["@@toPrimitive", "toString", "valueOf", "join"].flatMap (fun m => runs "as text" x m [] []) ++ [.method x "get @@toStringTag" [x] [], peek x "name", peek x "message"]
/-- The same for each of these rows, in the arguments from `i` on. -/
def texting (i : Nat) (rs : List Row) : List Row := rs.map fun r => { r with body := r.body ++ texted (.from i) }
def unknownText (d : Own) : Do := .words d ["", ""]
/-- What is made of a text: texts, numbers, and lists and objects of these. No function is in it, so a call of a part of it runs nothing of the project. -/
def data (d : Own) : List Do :=
  let o := l s!"data {repr d}"; let t := l s!"text {repr d}"
  [.make o "data", unknownText t, to (.own o) "{?}" (.own o), to (.own o) "{?}" (.own t), to (.own o) "[*]" (.own o), to (.own o) "[*]" (.own t), .put d (.own o), .put d (.own t)]
/-- What the methods of a `RegExp` do with one of the project: they ask for its flags and call its `exec`. -/
def matched (x text : At) : List Do := runs "match" x "exec" [text] [l "match"] ++ ["flags", "global", "unicode", "lastIndex"].map (fun m => .method x s!"get {m}" [x] []) ++ ["index", "0", "groups"].map fun m => .method (v "match") s!"get {m}" [v "match"] []
/-- A text that a function makes of `x`, as `trim` does. What it is nobody says, but ` trail` keeps of what it was made, so an address is still one. -/
def textOf (out : Own) (x : At) : List Do := [unknownText (l "made"), .join (l "trail") x (v "made"), .put out (v "made")]

/-- `f(element, index, list)` with a second argument as `this`. -/
def each (f : At) (this : At) : List Do := [at' (l "e") (a 0) "[*]", .call f [this, v "e", no, a 0] [l "r"]]

def array : List Row :=
  -- Each of them can be called on what is only like a list.
  let A (names : List String) (b : List Do) := rows "Array" names ([peek (a 0) "length", peek (a 0) "*" [l "e"]] ++ b)
  A ["forEach", "some", "every", "findIndex", "findLastIndex"] (each (a 1) (a 2)) ++
  A ["map"] (species (a 0) [] ++ each (a 1) (a 2) ++ list out [v "r"]) ++
  A ["filter"] (species (a 0) [] ++ each (a 1) (a 2) ++ list out [v "e"]) ++
  A ["find", "findLast"] (each (a 1) (a 2) ++ [ret (v "e")]) ++
  A ["flatMap"] (species (a 0) [] ++ each (a 1) (a 2) ++ [at' (l "r") (v "r") "[*]"] ++ list out [v "r"]) ++
  A ["reduce", "reduceRight"] [at' (l "e") (a 0) "[*]", .put (l "sum") (a 2), .without 2 (l "sum") (v "e"), .call (a 1) [no, v "sum", v "e", no, a 0] [l "sum"], ret (v "sum")] ++
  A ["sort"] ([at' (l "e") (a 0) "[*]", .call (a 1) [no, v "e", v "e"] [], ret (a 0)] ++ texted (v "e")) ++
  A ["toSorted"] ([at' (l "e") (a 0) "[*]", .call (a 1) [no, v "e", v "e"] []] ++ texted (v "e") ++ list out [v "e"]) ++
  A ["push", "unshift"] (add (a 0) (.from 1)) ++
  A ["pop", "shift"] [at' out (a 0) "[*]"] ++ texting 1 (A ["at"] [at' out (a 0) "[*]"]) ++
  A ["splice"] (texted (a 1) ++ texted (a 2) ++ species (a 0) [] ++ add (a 0) (.from 3) ++ [at' (l "e") (a 0) "[*]"] ++ list out [v "e"]) ++
  A ["toSpliced"] (texted (a 1) ++ texted (a 2) ++ [at' (l "e") (a 0) "[*]"] ++ list out [v "e", .from 3]) ++
  A ["with"] (texted (a 1) ++ [at' (l "e") (a 0) "[*]"] ++ list out [v "e", a 2]) ++
  A ["concat"] (species (a 0) [] ++ [at' (l "e") (a 0) "[*]", at' (l "e") (.from 1) "[*]", .method (.from 1) "get @@isConcatSpreadable" [.from 1] [], peek (.from 1) "length", .method (a 0) "get @@isConcatSpreadable" [a 0] []] ++ list out [v "e", .from 1]) ++
  A ["toReversed"] ([at' (l "e") (a 0) "[*]"] ++ list out [v "e"]) ++
  A ["slice"] (texted (.from 1) ++ species (a 0) [] ++ [at' (l "e") (a 0) "[*]"] ++ list out [v "e"]) ++
  texting 1 (A ["reverse", "copyWithin"] [at' (l "e") (a 0) "[*]", to (a 0) "[?]" (v "e"), ret (a 0)]) ++
  texting 2 (A ["fill"] (add (a 0) (a 1) ++ [ret (a 0)])) ++
  A ["flat"] (texted (.from 1) ++ species (a 0) [] ++ [at' (l "e") (a 0) "[*]", at' (l "e") (v "e") "[*]"] ++ list out [v "e"]) ++
  A ["join", "toString", "toLocaleString"] ([at' (l "e") (a 0) "[*]"] ++ texted (v "e") ++ texted (a 1) ++ textOf out (v "e") ++ [.join (l "between trail") (a 1) (v "made")]) ++
  A ["values"] ([at' (l "e") (a 0) "[*]"] ++ list out [v "e"]) ++
  A ["entries"] ([at' (l "e") (a 0) "[*]", .make (l "pair") "pair", to (v "pair") "[1]" (v "e"), to (v "pair") "[*]" (v "e")] ++ list out [v "pair"]) ++
  texting 2 (nothing "Array" ["includes", "indexOf", "lastIndexOf"]) ++ nothing "Array" ["keys"] ++
  [row "Array" (list out [.from 1]), row "ArrayConstructor.fromAsync" ([.make (l "new") "list"] ++ walk "e" (a 1) ++ walk "e" (a 1) "@@asyncIterator" ++ runs "e r" (v "e r") "then" [] [] ++
     [.call (a 2) [a 3, v "e"] [l "r"], .without 2 (l "r") (v "e")] ++ list (l "list") [v "r"] ++ [.make out "promise", to out "<await>" (v "list")]), row "ArrayConstructor.of" ([.make (l "new") "list", .call (a 0) [v "new", .from 1] [out]] ++ list out [.from 1]), row "ArrayConstructor.isArray" [],
   row "ArrayConstructor.from" ([.make (l "new") "list", .call (a 0) [v "new"] [out]] ++ walk "e" (a 1) ++ [.call (a 2) [a 3, v "e"] [l "r"], .without 2 (l "r") (v "e")] ++ list out [v "r"])]

/-- What an iterator gives. One that the project wrote has its own `next`. -/
def iterator : List Row :=
  let I := rows "Iterator"
  let all := walk "e" (a 0) ++ runs "own" (a 0) "next" [] [l "got"] ++ ask (l "e") (v "got") "value"
  let f := .call (a 1) [no, v "e"] [l "r"]
  I ["next", "return", "throw"] (runs "own" (a 0) "next" [a 1] [out] ++ [.make out "result", at' (l "e") (a 0) "[*]", to out ".value" (v "e")]) ++
  I ["toArray"] (all ++ list out [v "e"]) ++ I ["take", "drop"] (all ++ list out [v "e"]) ++
  I ["map"] (all ++ [f] ++ list out [v "r"]) ++ I ["filter"] (all ++ [f] ++ list out [v "e"]) ++ I ["find"] (all ++ [f, ret (v "e")]) ++
  I ["forEach", "some", "every"] (all ++ [f]) ++ I ["flatMap"] (all ++ [f] ++ walk "x" (v "r") ++ list out [v "x"]) ++
  I ["reduce"] (all ++ [.put (l "sum") (a 2), .without 2 (l "sum") (v "e"), .call (a 1) [no, v "sum", v "e"] [l "sum"], ret (v "sum")]) ++
  [row "IteratorConstructor.from" (walk "e" (a 1) ++ list out [v "e"])]

/-! ### Map, Set and what is like them -/

def entry (m k x : At) (p : Part) : List Do :=
  [.store m p x, .make (l "entry") "entry", to (v "entry") "[0]" k, to (v "entry") "[1]" x, to (v "entry") "[*]" k, to (v "entry") "[*]" x, to m "[*]" (v "entry")]
def value (k : At) : Part := .key " value" k

def tables : List Row :=
  (["Map", "WeakMap"].flatMap fun M =>
    [row M (born "map" ++ walk "e" (a 1) ++ [at' (l "k") (v "e") "[0]", at' (l "x") (v "e") "[1]", at' (l "set") self ".set", .given 1 (l "set'") (v "set"), .call (v "set'") [self, v "k", v "x"] []] ++ entry self (v "k") (v "x") (value no)),
     row s!"{M}.set" (entry (a 0) (a 1) (a 2) (value (a 1)) ++ [ret (a 0)]),
     row s!"{M}.get" [.load out (a 0) (value (a 1))],
     row s!"{M}.getOrInsert" (entry (a 0) (a 1) (a 2) (value (a 1)) ++ [.load out (a 0) (value (a 1))]),
     row s!"{M}.getOrInsertComputed" (.call (a 2) [no, a 1] [l "x"] :: entry (a 0) (a 1) (v "x") (value (a 1)) ++ [.load out (a 0) (value (a 1))])] ++
    nothing M ["has", "delete", "clear"]) ++
  [row "Map.forEach" [at' (l "en") (a 0) "[*]", at' (l "k") (v "en") "[0]", at' (l "x") (v "en") "[1]", .call (a 1) [a 2, v "x", v "k", a 0] []],
   row "Map.values" ([at' (l "en") (a 0) "[*]", at' (l "x") (v "en") "[1]"] ++ list out [v "x"]),
   row "Map.keys" ([at' (l "en") (a 0) "[*]", at' (l "x") (v "en") "[0]"] ++ list out [v "x"]),
   row "Map.entries" ([at' (l "en") (a 0) "[*]"] ++ list out [v "en"]),
   row "MapConstructor.groupBy" ([.make out "map"] ++ walk "e" (a 1) ++ [.call (a 2) [no, v "e"] [l "k"]] ++ list (l "g") [v "e"] ++ entry out (v "k") (v "g") (value no))] ++
  (["Set", "WeakSet"].flatMap fun S =>
    [row S (born "set" ++ walk "e" (a 1) ++ [to self "[*]" (v "e"), at' (l "add") self ".add", .given 1 (l "add'") (v "add"), .call (v "add'") [self, v "e"] []]), row s!"{S}.add" [to (a 0) "[*]" (a 1), ret (a 0)]] ++ nothing S ["has", "delete", "clear"]) ++
  [row "Set.forEach" [at' (l "e") (a 0) "[*]", .call (a 1) [a 2, v "e", v "e", a 0] []],
   row "Set.values" ([at' (l "e") (a 0) "[*]"] ++ list out [v "e"]), row "Set.keys" ([at' (l "e") (a 0) "[*]"] ++ list out [v "e"]),
   row "Set.entries" ([at' (l "e") (a 0) "[*]", .make (l "pair") "pair", to (v "pair") "[0]" (v "e"), to (v "pair") "[1]" (v "e"), to (v "pair") "[*]" (v "e")] ++ list out [v "pair"])] ++
  -- The other one can be of the project: it is asked for `has` and `keys`.
  rows "Set" ["union", "intersection", "difference", "symmetricDifference", "isSubsetOf", "isSupersetOf", "isDisjointFrom"]
    ([at' (l "e") (a 0) "[*]", at' (l "e") (a 1) "[*]", .method (a 1) "get size" [a 1] []] ++ runs "other" (a 1) "has" [v "e"] [] ++ runs "other" (a 1) "keys" [] [l "it"] ++
      at' (l "e") (v "it") "[*]" :: runs "other" (v "it") "next" [] [l "r"] ++ ask (l "e") (v "r") "value" ++ [.make out "set", to out "[*]" (v "e")]) ++
  [row "WeakRef" (born "ref" ++ [to self " value" (a 1)]), row "WeakRef.deref" [at' out (a 0) " value"],
   row "FinalizationRegistry" (born "registry" ++ [to self " f" (a 1)]), row "FinalizationRegistry.register" [at' (l "f") (a 0) " f", .call (v "f") [no, a 2] []],
   row "FinalizationRegistry.unregister" []]

/-! ### Promises -/

/-- This is thrown, and each `catch` can get it. -/
def fails (x : At) : List Do := [.shared (l "thrown") "thrown", to (v "thrown") ".it" x]
/-- What a `catch` can get: what the project throws (the reader writes that place), what a promise fails with, and what a library throws. -/
def whatFailed (d : Own) : List Do := [.foreign d, .put d (.there ⟨"", "throw", "far thrown"⟩), .shared (l "thrown") "thrown", at' d (v "thrown") ".it"]
def taker (name : String) (p : At) (into : String := "<await>") : Made :=
  { name, params := 2, outs := 0, body := [to p into (.own (.par name 1))] ++ if into == "<await>" then [at' (l s!"{name} in") (.own (.par name 1)) "<await>", to p into (v s!"{name} in")] else fails (.own (.par name 1)) }
/-- The promise `p` comes to `x`, or to what the promise `x` comes to. -/
def settle (p x : At) : List Do :=
  [to p "<await>" x, at' (l "in") x "<await>", to p "<await>" (v "in"), .give (l "take") "take"] ++ runs "its" x "then" [v "take", v "take"] []
def promise (d : Own) : List Do := [.make d "promise"]
/-- What comes out of `x`, also if `x` is no promise. -/
def awaited (d : Own) (x : At) : List Do :=
  [.make (l "box") "box"] ++ settle (v "box") x ++ [at' d (v "box") "<await>"]

def promises : List Row :=
  let P (ns : List String) (b : List Do) (m : List Made) := rows "Promise" ns b m
  let S (n : String) (b : List Do) (m : List Made) := row s!"PromiseConstructor.{n}" b m
  let take := [taker "take" out]
  let like := species (a 0) [v "start"]
  let started : Made := { name := "start", params := 3, outs := 0, body := [.give (l "resolve") "take", .call (.own (.par "start" 1)) [no, v "resolve", v "resolve"] []] }
  let box := [taker "take" (v "box")]
  [row "Promise" (born "promise" ++ [.give (l "resolve") "take", .give (l "reject") "fail", .call (a 1) [no, v "resolve", v "reject"] []]) [taker "take" self, taker "fail" self "<fail>"],
   S "resolve" (promise out ++ settle out (a 1)) take,
   S "reject" (promise out ++ [to out "<fail>" (a 1)] ++ fails (a 1)) [],
   S "all" ([.make (l "box") "box"] ++ walk "e" (a 1) ++ settle (v "box") (v "e") ++ [at' (l "x") (v "box") "<await>"] ++ list (l "list") [v "x"] ++ promise out ++ [to out "<await>" (v "list")]) box,
   S "allSettled" ([.make (l "box") "box"] ++ walk "e" (a 1) ++ settle (v "box") (v "e") ++ [at' (l "x") (v "box") "<await>", .make (l "one") "one", to (v "one") ".value" (v "x"),
     at' (l "w") (v "e") "<fail>"] ++ whatFailed (l "w") ++ [to (v "one") ".reason" (v "w")] ++ list (l "list") [v "one"] ++ promise out ++ [to out "<await>" (v "list")]) box,
   S "race" (promise out ++ walk "e" (a 1) ++ settle out (v "e")) take, S "any" (promise out ++ walk "e" (a 1) ++ settle out (v "e")) take,
   S "try" ([.call (a 1) [no, .from 2] [l "r"]] ++ promise out ++ settle out (v "r")) take,
   S "withResolvers" (promise (l "p") ++ [.make out "all", to out ".promise" (v "p"), .give (l "resolve") "take", to out ".resolve" (v "resolve"), .give (l "reject") "fail", to out ".reject" (v "reject")])
     [taker "take" (v "p"), taker "fail" (v "p") "<fail>"],
   row "PromiseWithResolvers.resolve" [at' (l "f") (a 0) ".resolve", .call (v "f") [no, a 1] []], row "PromiseWithResolvers.reject" [at' (l "f") (a 0) ".reject", .call (v "f") [no, a 1] []]] ++
  -- An async function of the project gives its value, and not the promise around it.
  P ["then"] (.give (l "start") "start" :: like ++ [at' (l "x") (a 0) "<await>", .put (l "x") (a 0), .call (a 1) [no, v "x"] [l "r"], .without 1 (l "r") (v "x")] ++ whatFailed (l "why") ++ [at' (l "why") (a 0) "<fail>", .call (a 2) [no, v "why"] [l "r"]] ++
    promise out ++ settle out (v "r")) (started :: take) ++
  P ["catch"] (.give (l "start") "start" :: like ++ [at' (l "x") (a 0) "<await>", .put (l "r") (v "x"), .put (l "r") (a 0)] ++ whatFailed (l "why") ++ [at' (l "why") (a 0) "<fail>", .call (a 1) [no, v "why"] [l "r"]] ++ promise out ++ settle out (v "r")) (started :: take) ++
  P ["finally"] (.give (l "start") "start" :: like ++ [at' (l "x") (a 0) "<await>", .put (l "x") (a 0), .call (a 1) [no] []] ++ promise out ++ settle out (v "x")) (started :: take)

/-! ### Objects, and what can happen if a part of one is read

`Object.assign`, a prototype and a description are kept beside the object. What reads `x.name` of the project asks for an accessor `get name`, and `part` says what
comes from there. So each name keeps its own value. -/

/-- `s` is a prototype of `o`, or something else that it has the parts of. It is among the parts too, so who gets `o`, such as a library, gets it. -/
def under (o s : At) : List Do := [to o " parts" s, to o "{*}" s]
/-- All parts of `s` are parts of `o`. Its getters run now, and the setters of `o`. -/
def parts (o s : At) : List Do := under o s ++ [.method s "get *" [s] [l "got"], to o "{?}" (v "got"), at' (l "had") s "{*}", .method o "set *" [o, v "had"] [], .method o "set *" [o, v "got"] []]
def described (o : At) (k : At) (d : At) : List Do := [.store o (.key " desc" k) d, to o "{*}" d]
/-- The traps of a proxy, as functions of the project. -/
def trap (x : At) (name : String) (args : List At) (outs : List Own) : List Do :=
  [at' (l "handler") x " handler", at' (l "of") x " target", at' (l s!"trap {name}") (v "handler") s!".{name}", .call (v s!"trap {name}") (v "handler" :: v "of" :: args) outs]

/-- What the code of this program keeps beside an object, and which names it uses. A row leaves out what nothing can come of. -/
structure Kept where
  /-- A prototype, or another object whose parts it has. -/
  parts : Bool := true
  /-- A description with this key, as of `Object.defineProperty`. -/
  descriptions : String → Bool := fun _ => true
  proxies : Bool := true
  /-- Somebody makes a part with this name, or has it as a text. -/
  makes : String → Bool := fun _ => true
  /-- Somebody has an accessor for this read or write: `get size`. -/
  hooked : String → Bool := fun _ => true

/-- What can be there if `x.name` is read or written, beside the object itself. `how`: get, set, has, delete. `*` is a name that is not known. `pre` keeps the places of two of
these in one row apart. -/
def besides (K : Kept) (how name : String) (x : At) (args : List At) (outs : List Own) (pre := "") : List Do :=
  let L (s : String) : Own := l (pre ++ s)
  let V (s : String) : At := .own (L s)
  let near (d : Own) (o : At) (kept : String) : List Do := if name == "*" then [at' d o (kept ++ "*")] else [.load d o (.named kept name)]
  let here (d : Own) (o : At) : List Do := if name == "*" then [at' d o "{*}", at' d o "[*]"] else if isIndex name then [at' d o s!"[{name}]", at' d o "[?]"] else [at' d o s!".{name}", at' d o "{?}"]
  let some' := name == "*" || K.makes name
  let hook (o : At) (w : String) (as : List At) (os : List Own) : List Do := if K.hooked w then [.method o w as os] else []
  let all : List Do := if K.parts && some' then [at' (L "q") x " parts", at' (L "q") (V "q") " parts"] else []
  let desc : List Do := if K.descriptions name && some' then near (L "e") x " desc" ++ (if K.parts then near (L "e") (V "q") " desc" else []) ++
    [at' (L "ds") x " descs", at' (L "ds") (V "q") " descs", at' (L "from") (V "ds") " of"] ++ here (L "e") (V "ds") else []
  let trap (t : String) (args : List At) (outs : List Own) : List Do := if !K.proxies then [] else
    [at' (L "handler") x " handler", at' (L "of") x " target", at' (L "trap") (V "handler") s!".{t}", .call (V "trap") (V "handler" :: V "of" :: args) outs]
  let fromParts (b : List Do) : List Do := if all.isEmpty then [] else b
  let fromDesc (b : List Do) : List Do := if desc.isEmpty then [] else b
  match how with
  | "get" => all ++ desc ++ fromParts (outs.flatMap (here · (V "q")) ++ hook (V "q") s!"get {name}" [x] outs) ++
      fromDesc (outs.flatMap (fun o => here o (V "from") ++ [at' o (V "e") ".value"]) ++ hook (V "from") s!"get {name}" [x] outs ++
        hook (V "e") "get value" [V "e"] outs ++ hook (V "e") "get get" [V "e"] [L "g"] ++ [at' (L "g") (V "e") ".get", .call (V "g") [x] outs]) ++ trap "get" [no, x] outs
  | "set" => all ++ desc ++ fromParts (hook (V "q") s!"set {name}" (x :: args) []) ++
      fromDesc (hook (V "from") s!"set {name}" (x :: args) [] ++ [at' (L "g") (V "e") ".set", .call (V "g") (x :: args) []]) ++ trap "set" (no :: args ++ [x]) []
  | "has" => trap "has" [no] []
  | _ => trap "deleteProperty" [no] []

/-- The row of such a read or write in the code of the project, if it does anything. The object itself can have an accessor too, if somebody has one with this name. Else the call
says nothing more: to read a part of what a library gave runs nothing, and gives what the library has there. -/
def part (K : Kept) (how name : String) : Option Row :=
  let body := besides K how name (a 0) [a 1] [out]
  if body.isEmpty then none else some { callee := "", word := "", more := K.hooked s!"{how} {name}", body }

/-- Without the steps that read from a place of this row where nothing is ever put, or that read a part that nobody makes. What is left of them can have no source either, so it goes on until
nothing changes. A step that gives a text or an object stays. -/
def live (K : Kept) (r : Row) : Row :=
  let part (p : String) : Bool := !(p.startsWith "." && p.length > 1) || K.makes (p.drop 1).copy
  let once (b : List Do) (has : Std.HashSet String) : List Do :=
    let at_ : At → Bool := fun | .own (.its s) => has.contains s | _ => true
    b.filter fun d => d.dest.any (· matches .out _) || match d with -- a row that no longer names a result would say that it is not known
      | .load _ p (.fix f) => at_ p && part f
      | .load _ p _ | .method p _ _ _ | .call p _ _ => at_ p
      | .put _ s | .without _ _ s | .given _ _ s => at_ s
      | .store p _ s => at_ p && at_ s
      | _ => true
  let places (r : Row) : Std.HashSet String := .ofList (r.dos.flatMap fun d => d.dest.filterMap fun | .its s => some s | _ => none)
  let rec go : Nat → Row → Row
    | 0, r => r
    | n + 1, r =>
      let has := places r
      let r' := { r with body := once r.body has, made := r.made.map fun m => { m with body := once m.body has } }
      if r'.dos.length == r.dos.length then r else go n r'
  go 20 r

/-- A row reads parts too, as `Array.from` does with the iterator. Each of these reads gets what is kept beside the object, and one that can run nothing is left out. -/
def fitted (K : Kept) (r : Row) : Row :=
  let go (pre : String) (b : List Do) : List Do := (b.filter fun | .method _ w _ _ => !isPart w || K.hooked w | _ => true) ++ b.zipIdx.flatMap fun
    | (.method x w (_ :: args) outs, i) => if isPart w && !(w.startsWith "get " && !args.isEmpty) then match w.splitOn " " with | how :: rest => besides K how (" ".intercalate rest) x args outs s!"{pre}{i} " | [] => [] else []
    | _ => []
  live K { r with body := go "beside " r.body, made := r.made.map fun m => { m with body := go s!"beside {m.name} " m.body } }

/-- What runs if a proxy is called, or made with `new`. -/
def proxied : Made :=
  let ps : List At := (List.range 6).map fun i => At.own (.par "call" (i + 1))
  let this : At := .own (.par "call" 0)
  let r : Own := .res "call" 0
  let body : List Do := [at' (l "apply") (a 2) ".apply", at' (l "construct") (a 2) ".construct"] ++ list (l "args") ps ++
     [.call (v "apply") [a 2, a 1, this, v "args"] [r], .call (v "construct") [a 2, a 1, v "args", a 1] [r], .call (a 1) (this :: ps) [r]]
  { name := "call", params := 7, body }

def objects : List Row :=
  let O (n : String) := row s!"ObjectConstructor.{n}"
  let R (n : String) := row s!"Reflect.{n}"
  let both (n : String) (b : List Do) := [O n b, R n b]
  let named := at' (l "x") (a 1) "{*}" :: at' (l "x") (a 1) "[*]" :: .method (a 1) "get *" [a 1] [l "x"] :: trap (a 1) "ownKeys" [] []
  both "defineProperty" (texted (a 2) ++ ["get", "set", "value", "writable", "enumerable", "configurable"].map (fun m => peek (a 3) m) ++ described (a 1) (a 2) (a 3) ++ ret (a 1) :: trap (a 1) "defineProperty" [no, a 3] []) ++
  [O "defineProperties" [to (a 1) " descs" (a 2), to (a 1) "{*}" (a 2), ret (a 1)],
   O "assign" (ret (a 1) :: parts (a 1) (.from 2)),
   O "create" (.make out "object" :: under out (a 1) ++ [to out " descs" (a 2), to out "{*}" (a 2)])] ++
  both "setPrototypeOf" (under (a 1) (a 2) ++ ret (a 1) :: trap (a 1) "setPrototypeOf" [a 2] []) ++
  [O "getOwnPropertyDescriptors" ([.make out "descriptions", to out " of" (a 1)] ++ [.make (l "d") "description", to out "{*}" (v "d"), at' (l "x") (a 1) "{*}", at' (l "x") (a 1) "{?}", to (v "d") ".value" (v "x")]),
   -- The next one that asks for it gets another object here, and what is put there is seen by all.
   O "getPrototypeOf" [.make (l "p") "prototype", to (a 1) " parts" (v "p"), at' out (a 1) " parts", ret (a 1)], R "getPrototypeOf" ([.make (l "p") "prototype", to (a 1) " parts" (v "p"), at' out (a 1) " parts", ret (a 1)] ++ trap (a 1) "getPrototypeOf" [] [out])] ++
  (both "getOwnPropertyDescriptor" ([.make (l "d") "description", .load (l "x") (a 1) (.prop (a 2)), to (v "d") ".value" (v "x"), .give (l "getter") "getter", to (v "d") ".get" (v "getter"),
    .give (l "setter") "setter", to (v "d") ".set" (v "setter"), ret (v "d"), .load out (a 1) (.key " desc" (a 2))] ++ trap (a 1) "getOwnPropertyDescriptor" [no] [out])).map (fun r => { r with made :=
    [{ name := "getter", params := 1, body := [.method (a 1) "get *" [.own (.par "getter" 0)] [.res "getter" 0]] }, { name := "setter", params := 2, body := [.method (a 1) "set *" [.own (.par "setter" 0), .own (.par "setter" 1)] []] }] }) ++
  [O "keys" (trap (a 1) "ownKeys" [] [] ++ [unknownText (l "k")] ++ list out [v "k"]), O "getOwnPropertyNames" (trap (a 1) "ownKeys" [] [] ++ [unknownText (l "k")] ++ list out [v "k"]),
   O "getOwnPropertySymbols" (trap (a 1) "ownKeys" [] [] ++ list out []), R "ownKeys" (trap (a 1) "ownKeys" [] [] ++ [unknownText (l "k")] ++ list out [v "k"]),
   O "values" (named ++ list out [v "x"]),
   O "entries" (named ++ [unknownText (l "k"), .make (l "pair") "pair", to (v "pair") "[0]" (v "k"), to (v "pair") "[1]" (v "x"), to (v "pair") "[*]" (v "k"), to (v "pair") "[*]" (v "x")] ++ list out [v "pair"]),
   O "fromEntries" (walk "e" (a 1) ++ [at' (l "x") (v "e") "[1]", .make out "object", .store out (.prop no) (v "x")]),
   O "groupBy" (walk "e" (a 1) ++ [.call (a 2) [no, v "e"] []] ++ list (l "g") [v "e"] ++ [.make out "object", .store out (.prop no) (v "g")]),
   O "freeze" [ret (a 1)], O "seal" [ret (a 1)], O "preventExtensions" [ret (a 1)], O "is" [], O "hasOwn" (texted (a 2) ++ trap (a 1) "getOwnPropertyDescriptor" [no] []), O "isFrozen" [], O "isSealed" [], O "isExtensible" [],
   row "Object" [ret (a 1)], row "Object.toString" ([.method (a 0) "get @@toStringTag" [a 0] [], unknownText out]), row "Object.hasOwnProperty" (texted (a 1) ++ trap (a 0) "getOwnPropertyDescriptor" [no] []),
   R "get" ([.load out (a 1) (.prop (a 2)), .method (a 1) "get *" [a 3] [out], .without 3 (l "self") (a 1), .method (a 1) "get *" [v "self"] [out]]),
   R "set" ([.store (a 1) (.prop (a 2)) (a 3), .method (a 1) "set *" [a 1, a 3] []] ++ trap (a 1) "set" [no, a 3, a 1] []),
   R "has" (trap (a 1) "has" [no] []), R "deleteProperty" (trap (a 1) "deleteProperty" [no] []),
   R "apply" [at' (l "e") (a 3) "[*]", .call (a 1) [a 2, v "e", v "e", v "e", v "e", v "e", v "e"] [out]],
   R "construct" [at' (l "e") (a 2) "[*]", .make (l "new") "object", ret (v "new"), .call (a 1) [v "new", v "e", v "e", v "e", v "e", v "e", v "e"] [out]],
   -- It is the target, and each use of it can run a function of the handler.
   row "Proxy" ([.make out "proxy", to out " parts" (a 1), to out "{*}" (a 1), to out " target" (a 1), to out " handler" (a 2), .give out "call"]) [proxied]]

/-! ### Functions, events, timers and texts -/

/-- The old way to describe an accessor. -/
def old : List Row := [("__defineGetter__", ".get"), ("__defineSetter__", ".set")].map fun (n, how) =>
  let p (i : Nat) : At := .own (.par "define" i)
  { callee := s!"js get {n}", word := n, body := [.give out "define"], made := [{ name := "define", params := 3, body := [.make (l "d") "description", to (v "d") how (p 2), .store (p 0) (.key " desc" (p 1)) (v "d"), to (p 0) "{*}" (v "d")] }] }

def functions : List Row :=
  ["CallableFunction", "NewableFunction", "Function"].flatMap fun F =>
    [row s!"{F}.call" [.call (a 0) [a 1, .from 2] [out]],
     row s!"{F}.apply" [at' (l "e") (a 2) "[*]", .call (a 0) [a 1, v "e", v "e", v "e", v "e", v "e", v "e"] [out]],
     row s!"{F}.bind" [.give out "bound"] [{ name := "bound", params := 7, body := [.call (a 0) ([a 1, .from 2] ++ (List.range 6).map fun i => .own (.par "bound" (i + 1))) [.res "bound" 0]] }]]

def on (k : At) : Part := .key " on" k
/-- An emitter of Node. Its methods are parts of it too, since a program without types finds them there. -/
def emitter : List Row :=
  let put (self k f : At) : List Do := [.store self (on k) f, to self "{*}" f] -- the second: `readable.push(x)` and other code of a library runs who listens
  let run (self k : At) (args : List At) : List Do := [.load (l "f") self (on k), .call (v "f") (self :: args) []]
  let adds := ["on", "addListener", "once", "prependListener", "prependOnceListener"]
  let p (m : String) (i : Nat) : At := .own (.par m i)
  let E (n : String) := row s!"events.EventEmitter.{n}"
  let make : List Do := .make out "emitter" :: (["emit", "off", "removeListener"] ++ adds).flatMap fun m => [.give (l m) m, to out s!".{m}" (v m)]
  let made : List Made := (adds.map fun m => { name := m, params := 3, body := put (p m 0) (p m 1) (p m 2) ++ [.put (.res m 0) (p m 0)] }) ++
    [{ name := "emit", params := 7, body := run (p "emit" 0) (p "emit" 1) ((List.range 5).map fun i => p "emit" (i + 2)) }] ++ ["off", "removeListener"].map fun m => { name := m, params := 3, body := [.put (.res m 0) (p m 0)] }
  [row "events.EventEmitter" make made, row "events.default" make made, E "constructor" [], E "emit" (run (a 0) (a 1) [.from 2])] ++
  adds.map (fun m => E m (put (a 0) (a 1) (a 2) ++ [ret (a 0)])) ++ ["off", "removeListener", "removeAllListeners", "setMaxListeners"].map (fun m => E m [ret (a 0)]) ++
  [E "listenerCount" [], E "getMaxListeners" [], E "eventNames" [], E "listeners" ([.load (l "f") (a 0) (on (a 1))] ++ list out [v "f"]), E "rawListeners" ([.load (l "f") (a 0) (on (a 1))] ++ list out [v "f"])]

/-- `EventEmitter.prototype.on.call(e, …)`: the same with one argument more in front. -/
def called (r : Row) : Row :=
  let at' : At → At := fun | .arg i => .arg (i + 1) | .from i => .from (i + 1) | p => p
  let part : Part → Part := fun | .key pre k => .key pre (at' k) | .prop k => .prop (at' k) | p => p
  let go : Do → Do := fun
    | .put d s => .put d (at' s) | .without i d s => .without (i + 1) d (at' s) | .given i d s => .given (i + 1) d (at' s) | .load d p x => .load d (at' p) (part x) | .store p x s => .store (at' p) (part x) (at' s)
    | .join d a b => .join d (at' a) (at' b) | .call f as os => .call (at' f) (as.map at') os | .method p w as os => .method (at' p) w (as.map at') os | .tell w as => .tell w (as.map at') | d => d
  let (front, last) := ((r.callee.splitOn ".").dropLast, (r.callee.splitOn ".").getLast!)
  { r with callee := ".".intercalate (front ++ ["prototype", last, "call"]), body := r.body.map go }

/-- The events of a page. A listener can be an object with `handleEvent`. -/
def targets : List Row :=
  let run (self ev : At) : List Do := [at' (l "f") self " on*", .call (v "f") [self, ev] [], at' (l "h") (v "f") ".handleEvent", .call (v "h") [v "f", ev] []]
  (["EventTarget", "AbortSignal"].flatMap fun T =>
    [row s!"{T}.addEventListener" [.store (a 0) (on (a 1)) (a 2), to (a 0) "{*}" (a 2)], row s!"{T}.removeEventListener" [], row s!"{T}.dispatchEvent" ([to (a 1) ".target" (a 0), to (a 1) ".currentTarget" (a 0)] ++ run (a 0) (a 1))]) ++
  [row "EventTarget" [.make out "target"], row "EventTarget.constructor" [], row "Event" [.make out "event"],
   row "CustomEvent" [.make out "event", at' (l "x") (a 2) ".detail", to out ".detail" (v "x")],
   row "AbortController" [.make out "controller", .make (l "signal") "signal", to out ".signal" (v "signal")],
   { row "AbortSignal.onabort" [to (a 0) " on*" (a 1), to (a 0) "{*}" (a 1)] with callee := "js set AbortSignal.onabort" },
   row "AbortController.abort" ([at' (l "signal") (a 0) ".signal", .make (l "event") "event", to (v "event") ".target" (v "signal"), to (v "signal") ".reason" (a 1)] ++ run (v "signal") (v "event"))]

/-- It calls what it got when it ends. -/
def stacks : List Row :=
  let D (S : String) (syms : List String) (ends : String) :=
    let run := [at' (l "x") (a 0) " used"] ++ syms.flatMap (fun m => runs "it" (v "x") m [] []) ++ [at' (l "f") (a 0) " then", at' (l "x") (a 0) " with", .call (v "f") [no] [], .call (v "f") [no, v "x"] []]
    [row S (born "stack"), row s!"{S}.use" ([to (a 0) " used" (a 1), ret (a 1)] ++ syms.map fun m => .method (a 1) s!"get {m}" [a 1] []), row s!"{S}.adopt" [to (a 0) " with" (a 1), to (a 0) " then" (a 2), ret (a 1)],
     row s!"{S}.defer" [to (a 0) " then" (a 1)], row s!"{S}.{ends}" run, row s!"{S}.move" [ret (a 0)]]
  D "DisposableStack" ["@@dispose"] "dispose" ++ D "AsyncDisposableStack" ["@@asyncDispose", "@@dispose"] "disposeAsync"

def timers : List Row :=
  (["setTimeout", "setInterval"].map fun n => { row n [.call (a 1) [no, .from 3] []] with more := true }) ++   -- with a text it runs the text
  ["setImmediate", "process.nextTick", "NodeJS.Process.nextTick"].map (fun n => row n [.call (a 1) [no, .from 2] []]) ++
  ["queueMicrotask", "requestAnimationFrame", "requestIdleCallback"].map (fun n => row n [.call (a 1) [no] []]) ++
  ["clearTimeout", "clearInterval", "clearImmediate", "cancelAnimationFrame"].map fun n => row n []

/-- `Error.prepareStackTrace` of V8 makes the text of the stack. -/
def errors : List Row :=
  let run : List Do := [.shared (l "error") "Error", at' (l "f") (v "error") ".prepareStackTrace", .call (v "f") [no, no, no] []]
  { callee := "js set ErrorConstructor.prepareStackTrace", word := "prepareStackTrace", body := [.shared (l "error") "Error", to (v "error") ".prepareStackTrace" (a 1)] } ::
  { callee := "js set prepareStackTrace", word := "prepareStackTrace", body := [.shared (l "error") "Error", to (v "error") ".prepareStackTrace" (a 1)] } ::
  { callee := "js get Error.stack", word := "stack", body := run ++ [unknownText out] } ::
  ["Error", "TypeError", "RangeError", "SyntaxError", "ReferenceError", "EvalError", "URIError", "AggregateError"].map fun n => row n (born "error" ++ texted (a 1) ++ [to self ".message" (a 1)] ++ (if n == "AggregateError" then walk "e" (a 1) else []) ++ ask (l "cause") (a 2) "cause" ++ [to self ".cause" (v "cause")] ++ run)

/-- A symbol that the first argument can have, in place of the function. What the language has for a `RegExp` asks that for `exec` and its flags. -/
def texts : List Row :=
  let S (n sym : String) (b : List Do := []) := row s!"String.{n}" (runs "by" (a 1) s!"@@{sym}" [a 0, a 2] [out] ++ matched (a 1) (a 0) ++ texted (a 1) ++ b ++ textOf out (a 0))
  let m : At := v "m"
  let by' : List Do := [unknownText (l "m"), .call (a 2) [no, m, m, m, m, m, m] [l "r"]] ++ texted (v "r") ++ texted (a 2)
  [S "replace" "replace" by', S "replaceAll" "replace" by', S "search" "search", S "split" "split" (species (a 1) [] ++ texted (a 2)), S "match" "match", S "matchAll" "matchAll" (species (a 1) [])].map (fun r =>
    -- Their result is a list of texts.
    if ["match", "matchAll", "split"].contains r.word then { r with body := r.body ++ list out [v "made"] } else r) ++
  rows "String" ["toString", "valueOf"] [ret (a 0)] ++
  rows "String" ["trim", "trimStart", "trimEnd", "toLowerCase", "toUpperCase"] (textOf out (a 0)) ++
  texting 1 (rows "String" ["slice", "substring", "substr", "padStart", "padEnd", "repeat", "charAt", "at", "normalize"] (textOf out (a 0)) ++ nothing "String" ["charCodeAt", "codePointAt", "indexOf", "lastIndexOf", "localeCompare"]) ++
  texting 1 (rows "String" ["startsWith", "endsWith", "includes"] [.method (a 1) "get @@match" [a 1] []]) ++
  [row "RegExp" (born "expression" ++ [.method (a 1) "get @@match" [a 1] [], .method (a 1) "get source" [a 1] [], .method (a 1) "get flags" [a 1] []] ++ texted (.from 1)),
   row "RegExp.test" (matched (a 0) (a 1) ++ texted (a 1)), row "RegExp.exec" (texted (a 1) ++ [unknownText (l "found")] ++ list out [v "found"])] ++
  [row "String.concat" ([.put (l "x") (.from 1)] ++ texted (v "x") ++ textOf out (a 0)),
   row "String" ([.text (l "none") "", .join out (a 1) (v "none"), at' out (a 1) " text"] ++ texted (a 1)), row "encodeURIComponent" (texted (a 1) ++ textOf out (a 1)), row "encodeURI" (texted (a 1) ++ textOf out (a 1)),
   row "JSON.stringify" ([.put (l "x") (a 1), at' (l "x") (v "x") "{*}", at' (l "x") (v "x") "[*]", .method (v "x") "get *" [v "x"] [l "x"]] ++ runs "json" (v "x") "toJSON" [] [l "x"] ++
     runs "json" (v "x") "toISOString" [] [] ++ [.call (a 2) [v "x", no, v "x"] [l "x"], unknownText out] ++ trap (v "x") "ownKeys" [] []),
   row "JSON.parse" (texted (a 1) ++ data out ++ [.call (a 2) [no, no, .own out] [out]])]

/-- What prints a value asks it for its own form, and what is in it too. -/
def console : List Row :=
  let print : List Do := [.put (l "x") (.from 1), at' (l "x") (v "x") "{*}", at' (l "x") (v "x") "[*]", at' (l "f") (v "x") ".@@custom", at' (l "f") (v "x") "{?}", .call (v "f") [v "x"] [l "x"],
    .method (v "x") "get @@toStringTag" [v "x"] []] ++ texted (v "x")
  rows "Console" ["log", "error", "warn", "info", "debug", "trace", "dir", "table", "group", "assert"] print ++ nothing "Console" ["time", "timeEnd", "count", "groupEnd"]

/-- What the language keeps by itself about a value. To read it runs nothing and gives nothing that leads anywhere. -/
def plain : List Row :=
  [("Map", ["size"]), ("Set", ["size"]), ("Array", ["length"]), ("String", ["length"]), ("Function", ["length", "name", "prototype"]), ("Symbol", ["description"]),
   ("RegExp", ["source", "flags", "global", "ignoreCase", "multiline", "sticky", "unicode", "lastIndex"]), ("Error", ["message", "name"])].flatMap fun (T, ps) =>
    ps.map fun p => { row s!"{T}.{p}" (if T == "Error" then [at' out (a 0) s!".{p}"] else []) with callee := s!"js get {T}.{p}" }

/-- Numbers, dates and bytes. Each asks what it gets for its number or text, and gives one, so nothing that it got comes out again. -/
def numbers : List Row :=
  let N (names : List String) := texting 1 (names.map fun n => row n [])
  let T (type : String) (names : List String) := texting 1 (nothing type names)
  N ["Number", "BigInt", "parseInt", "parseFloat", "isNaN", "isFinite"] ++ [row "Boolean" []] ++ T "NumberConstructor" ["parseInt", "parseFloat"] ++ nothing "NumberConstructor" ["isInteger", "isSafeInteger", "isFinite", "isNaN"] ++
  T "SymbolConstructor" ["for"] ++ T "StringConstructor" ["fromCharCode", "fromCodePoint"] ++
  T "Math" ["abs", "acos", "asin", "atan", "atan2", "cbrt", "ceil", "clz32", "cos", "cosh", "exp", "expm1", "floor", "fround", "hypot", "imul", "log", "log10", "log1p", "log2", "max", "min", "pow", "random", "round", "sign", "sin", "sinh", "sqrt", "tan", "tanh", "trunc"] ++
  T "Number" ["toFixed", "toPrecision", "toExponential", "toString", "valueOf"] ++ T "Date" ["getTime", "getFullYear", "getMonth", "getDate", "getDay", "getHours", "getMinutes", "getSeconds", "getMilliseconds", "getTimezoneOffset", "toISOString", "toString", "valueOf"] ++
  T "DateConstructor" ["now", "parse", "UTC"] ++ T "String" ["toWellFormed", "isWellFormed"] ++
  (["Int8Array", "Uint8Array", "Uint8ClampedArray", "Int16Array", "Uint16Array", "Int32Array", "Uint32Array", "Float32Array", "Float64Array", "BigInt64Array", "BigUint64Array"].flatMap fun A =>
    (["length", "byteLength", "byteOffset"].map fun p => { row s!"{A}.{p}" [] with callee := s!"js get {A}.{p}" })) ++
  ["ArrayBuffer", "DataView"].map fun A => { row s!"{A}.byteLength" [] with callee := s!"js get {A}.byteLength" }

def all : List Row := array ++ iterator ++ tables ++ promises ++ objects ++ old ++ functions ++ emitter ++ (emitter.drop 2).map called ++ targets ++ stacks ++ timers ++ errors ++ texts ++ console ++ plain ++ numbers

/-- One name for what has more than one. A reader writes `library <package>.<symbol>`, and `js` for what each program has. So `js Array.push` is a row for the
language, and `js axios.Axios.get` one for a package. A list that is only read is a list. -/
def canon (t : String) : String := Id.run do
  let (how, t) := if t.startsWith "set " then ("set ", (t.drop 4).toString) else if t.startsWith "get " then ("get ", (t.drop 4).toString) else ("", t)
  if !t.startsWith "library " then return "js " ++ how ++ t
  let mut t := (t.drop 8).toString
  for (x, y) in [("js.", ""), ("node:", ""), ("global.", ""), ("ReadonlyArray.", "Array."), ("ConcatArray.", "Array."), ("ReadonlyMap.", "Map."), ("ReadonlySet.", "Set."), ("PromiseLike.", "Promise."), ("events.internal.", "events.EventEmitter.")] do
    if t.startsWith x then t := y ++ (t.drop x.length).toString
  -- `import http from "node:http"` is the same as all of it.
  for x in ["http", "https", "http2", "fs", "path", "events", "child_process", "util", "url", "os"] do
    if t.startsWith (x ++ ".default.") then t := x ++ "." ++ (t.drop (x.length + 9)).toString
  for x in ["IteratorObject", "Generator", "IterableIterator", "ArrayIterator", "MapIterator", "SetIterator", "StringIterator", "RegExpStringIterator"] do
    if t.startsWith (x ++ ".") then t := "Iterator." ++ (t.drop (x.length + 1)).toString
  return "js " ++ how ++ t

#guard canon "library js.ReadonlyArray.map" == "js Array.map" && canon "library node:events.EventEmitter" == "js events.EventEmitter" && canon "set library js.AbortSignal.onabort" == "js set AbortSignal.onabort"
#guard canon "library @connectrpc/connect.ConnectRouter.service" == "js @connectrpc/connect.ConnectRouter.service" && canon "library js.global.IteratorObject.map" == "js Iterator.map"

end Ir.Rows.Script
