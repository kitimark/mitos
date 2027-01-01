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

/-- `d` gets each element of `x`, also if `x` is an object of the project with an iterator. -/
def walk (d : String) (x : At) : List Do :=
  [.method x "get length" [x] [], at' (l d) x "[*]", at' (l s!"{d} f") x ".@@iterator", .call (v s!"{d} f") [x] [l s!"{d} it"], at' (l s!"{d} n") (v s!"{d} it") ".next",
   .call (v s!"{d} n") [v s!"{d} it"] [l s!"{d} r"], at' (l d) (v s!"{d} r") ".value"]
def add (x s : At) : List Do := [to x "[*]" s, to x "[?]" s]
/-- A new list with these. -/
def list (d : Own) (xs : List At) : List Do := .make d s!"list {repr d}" :: xs.flatMap (add d)
/-- A constructor: `self` is the new object, or `this` if a class of the project stands below it. -/
def born (name : String) : List Do := [.make (l "new") name, .put (l "self") (a 0), .without 0 (l "self") (v "new"), ret (v "self")]
abbrev self : At := v "self"
/-- What makes another object of the class of `x` runs its constructor. -/
def species (x : At) (args : List At) : List Do :=
  [at' (l "class") x ".constructor", .method (v "class") "get @@species" [v "class"] [l "class"], at' (l "class") (v "class") ".@@species", .make (l "other") "other", .call (v "class") (v "other" :: args) []]
/-- What makes a text of a value asks it. -/
def texted (x : At) : List Do := [".toString", ".@@toPrimitive", ".valueOf"].flatMap fun m => [at' (l "as text") x m, .call (v "as text") [x] []]
def unknownText (d : Own) : Do := .words d ["", ""]
/-- A text that a function makes of `x`, as `trim` does. What it is nobody says, but ` trail` keeps of what it was made, so an address is still one. -/
def textOf (out : Own) (x : At) : List Do := [unknownText (l "made"), .join (l "trail") x (v "made"), .put out (v "made")]

/-- `f(element, index, list)` with a second argument as `this`. -/
def each (f : At) (this : At) : List Do := [at' (l "e") (a 0) "[*]", .call f [this, v "e", no, a 0] [l "r"]]

def array : List Row :=
  let A := rows "Array"
  A ["forEach", "some", "every", "findIndex", "findLastIndex"] (each (a 1) (a 2)) ++
  A ["map"] (species (a 0) [] ++ each (a 1) (a 2) ++ list out [v "r"]) ++
  A ["filter"] (species (a 0) [] ++ each (a 1) (a 2) ++ list out [v "e"]) ++
  A ["find", "findLast"] (each (a 1) (a 2) ++ [ret (v "e")]) ++
  A ["flatMap"] (species (a 0) [] ++ each (a 1) (a 2) ++ [at' (l "r") (v "r") "[*]"] ++ list out [v "r"]) ++
  A ["reduce", "reduceRight"] [at' (l "e") (a 0) "[*]", .put (l "sum") (a 2), .without 2 (l "sum") (v "e"), .call (a 1) [no, v "sum", v "e", no, a 0] [l "sum"], ret (v "sum")] ++
  A ["sort"] ([at' (l "e") (a 0) "[*]", .call (a 1) [no, v "e", v "e"] [], ret (a 0)] ++ texted (v "e")) ++
  A ["toSorted"] ([at' (l "e") (a 0) "[*]", .call (a 1) [no, v "e", v "e"] []] ++ texted (v "e") ++ list out [v "e"]) ++
  A ["push", "unshift"] (add (a 0) (.from 1)) ++
  A ["pop", "shift", "at"] [at' out (a 0) "[*]"] ++
  A ["splice"] (species (a 0) [] ++ add (a 0) (.from 3) ++ [at' (l "e") (a 0) "[*]"] ++ list out [v "e"]) ++
  A ["toSpliced"] ([at' (l "e") (a 0) "[*]"] ++ list out [v "e", .from 3]) ++
  A ["with"] ([at' (l "e") (a 0) "[*]"] ++ list out [v "e", a 2]) ++
  A ["concat"] (species (a 0) [] ++ [at' (l "e") (a 0) "[*]", at' (l "e") (.from 1) "[*]", .method (.from 1) "get @@isConcatSpreadable" [.from 1] [], .method (a 0) "get @@isConcatSpreadable" [a 0] []] ++ list out [v "e", .from 1]) ++
  A ["toReversed"] ([at' (l "e") (a 0) "[*]"] ++ list out [v "e"]) ++
  A ["slice"] (species (a 0) [] ++ [at' (l "e") (a 0) "[*]"] ++ list out [v "e"]) ++
  A ["reverse", "copyWithin"] [at' (l "e") (a 0) "[*]", to (a 0) "[?]" (v "e"), ret (a 0)] ++
  A ["fill"] (add (a 0) (a 1) ++ [ret (a 0)]) ++
  A ["flat"] (species (a 0) [] ++ [at' (l "e") (a 0) "[*]", at' (l "e") (v "e") "[*]"] ++ list out [v "e"]) ++
  A ["join", "toString", "toLocaleString"] ([at' (l "e") (a 0) "[*]"] ++ texted (v "e") ++ textOf out (v "e") ++ [.join (l "between trail") (a 1) (v "made")]) ++
  A ["values"] ([at' (l "e") (a 0) "[*]"] ++ list out [v "e"]) ++
  A ["entries"] ([at' (l "e") (a 0) "[*]", .make (l "pair") "pair", to (v "pair") "[1]" (v "e"), to (v "pair") "[*]" (v "e")] ++ list out [v "pair"]) ++
  nothing "Array" ["includes", "indexOf", "lastIndexOf", "keys"] ++
  [row "Array" (list out [.from 1]), row "ArrayConstructor.of" ([.make (l "new") "list", .call (a 0) [v "new", .from 1] [out]] ++ list out [.from 1]), row "ArrayConstructor.isArray" [],
   row "ArrayConstructor.from" ([.make (l "new") "list", .call (a 0) [v "new"] [out]] ++ walk "e" (a 1) ++ [.call (a 2) [a 3, v "e"] [l "r"], .without 2 (l "r") (v "e")] ++ list out [v "r"])]

/-- What an iterator gives. One that the project wrote has its own `next`. -/
def iterator : List Row :=
  let I := rows "Iterator"
  let all := walk "e" (a 0) ++ [at' (l "own") (a 0) ".next", .call (v "own") [a 0] [l "got"], at' (l "e") (v "got") ".value"]
  let f := .call (a 1) [no, v "e"] [l "r"]
  I ["next", "return", "throw"] [at' (l "f") (a 0) ".next", .call (v "f") [a 0, a 1] [out], .make out "result", at' (l "e") (a 0) "[*]", to out ".value" (v "e")] ++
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
    ([at' (l "e") (a 0) "[*]", at' (l "e") (a 1) "[*]", at' (l "has") (a 1) ".has", .call (v "has") [a 1, v "e"] [], at' (l "keys") (a 1) ".keys", .call (v "keys") [a 1] [l "it"],
      at' (l "e") (v "it") "[*]", at' (l "next") (v "it") ".next", .call (v "next") [v "it"] [l "r"], at' (l "e") (v "r") ".value", .make out "set", to out "[*]" (v "e")]) ++
  [row "WeakRef" (born "ref" ++ [to self " value" (a 1)]), row "WeakRef.deref" [at' out (a 0) " value"],
   row "FinalizationRegistry" (born "registry" ++ [to self " f" (a 1)]), row "FinalizationRegistry.register" [at' (l "f") (a 0) " f", .call (v "f") [no, a 2] []],
   row "FinalizationRegistry.unregister" []]

/-! ### Promises -/

def taker (name : String) (p : At) (into : String := "<await>") : Made :=
  { name, params := 2, outs := 0, body := [to p into (.own (.par name 1))] ++ if into == "<await>" then [at' (l s!"{name} in") (.own (.par name 1)) "<await>", to p into (v s!"{name} in")] else [] }
/-- The promise `p` comes to `x`, or to what the promise `x` comes to. -/
def settle (p x : At) : List Do :=
  [to p "<await>" x, at' (l "in") x "<await>", to p "<await>" (v "in"), at' (l "then") x ".then", .give (l "take") "take", .call (v "then") [x, v "take", v "take"] []]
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
   S "reject" (promise out ++ [to out "<fail>" (a 1)]) [],
   S "all" ([.make (l "box") "box"] ++ walk "e" (a 1) ++ settle (v "box") (v "e") ++ [at' (l "x") (v "box") "<await>"] ++ list (l "list") [v "x"] ++ promise out ++ [to out "<await>" (v "list")]) box,
   S "allSettled" ([.make (l "box") "box"] ++ walk "e" (a 1) ++ settle (v "box") (v "e") ++ [at' (l "x") (v "box") "<await>", .make (l "one") "one", to (v "one") ".value" (v "x"),
     at' (l "w") (v "e") "<fail>", to (v "one") ".reason" (v "w")] ++ list (l "list") [v "one"] ++ promise out ++ [to out "<await>" (v "list")]) box,
   S "race" (promise out ++ walk "e" (a 1) ++ settle out (v "e")) take, S "any" (promise out ++ walk "e" (a 1) ++ settle out (v "e")) take,
   S "try" ([.call (a 1) [no, .from 2] [l "r"]] ++ promise out ++ settle out (v "r")) take,
   S "withResolvers" (promise (l "p") ++ [.make out "all", to out ".promise" (v "p"), .give (l "resolve") "take", to out ".resolve" (v "resolve"), .give (l "reject") "fail", to out ".reject" (v "reject")])
     [taker "take" (v "p"), taker "fail" (v "p") "<fail>"],
   row "PromiseWithResolvers.resolve" [at' (l "f") (a 0) ".resolve", .call (v "f") [no, a 1] []], row "PromiseWithResolvers.reject" [at' (l "f") (a 0) ".reject", .call (v "f") [no, a 1] []]] ++
  -- An async function of the project gives its value, and not the promise around it.
  P ["then"] (.give (l "start") "start" :: like ++ [at' (l "x") (a 0) "<await>", .put (l "x") (a 0), .call (a 1) [no, v "x"] [l "r"], .without 1 (l "r") (v "x"), .dark (l "why") "what was thrown", at' (l "why") (a 0) "<fail>", .call (a 2) [no, v "why"] [l "r"]] ++
    promise out ++ settle out (v "r")) (started :: take) ++
  P ["catch"] (.give (l "start") "start" :: like ++ [at' (l "x") (a 0) "<await>", .put (l "r") (v "x"), .put (l "r") (a 0), .dark (l "why") "what was thrown", at' (l "why") (a 0) "<fail>", .call (a 1) [no, v "why"] [l "r"]] ++ promise out ++ settle out (v "r")) (started :: take) ++
  P ["finally"] (.give (l "start") "start" :: like ++ [at' (l "x") (a 0) "<await>", .put (l "x") (a 0), .call (a 1) [no] []] ++ promise out ++ settle out (v "x")) (started :: take)

/-! ### Objects, and what can happen if a part of one is read

`Object.assign`, a prototype and a description are kept beside the object. What reads `x.name` of the project asks for an accessor `get name`, and `part` says what
comes from there. So each name keeps its own value. -/

/-- All parts of `s` are parts of `o`. Its accessors run now. -/
def parts (o s : At) : List Do := [to o " parts" s, .method s "get *" [s] [l "got"], to o "{?}" (v "got")]
def described (o : At) (k : At) (d : At) : Do := .store o (.key " desc" k) d
/-- The traps of a proxy, as functions of the project. -/
def trap (x : At) (name : String) (args : List At) (outs : List Own) : List Do :=
  [at' (l "handler") x " handler", at' (l "of") x " target", at' (l s!"trap {name}") (v "handler") s!".{name}", .call (v s!"trap {name}") (v "handler" :: v "of" :: args) outs]

/-- What can be there if `x.name` is read or written, beside what the reader says. `how`: get, set, has, delete. `*` is a name that is not known. -/
def part (how name : String) : Row :=
  let x := a 0
  let near (d : Own) (o : At) (pre : String) : List Do := if name == "*" then [at' d o (pre ++ "*")] else [.load d o (.named pre name)]
  let here (d : Own) (o : At) : List Do := if name == "*" then [at' d o "{*}", at' d o "[*]"] else if isIndex name then [at' d o s!"[{name}]", at' d o "[?]"] else [at' d o s!".{name}", at' d o "{?}"]
  let all := [at' (l "q") x " parts", at' (l "q") (v "q") " parts"]
  let desc := near (l "e") x " desc" ++ near (l "e") (v "q") " desc" ++ [at' (l "ds") x " descs", at' (l "ds") (v "q") " descs", at' (l "from") (v "ds") " of"] ++ here (l "e") (v "ds")
  { callee := "", word := "", more := true -- the object itself can have it, too
    body := match how with
      | "get" => all ++ desc ++ here out (v "q") ++ here out (v "from") ++ [.method (v "q") s!"get {name}" [x] [out], .method (v "from") s!"get {name}" [x] [out],
          at' out (v "e") ".value", at' (l "g") (v "e") ".get", .call (v "g") [x] [out]] ++ trap x "get" [no, x] [out]
      | "set" => all ++ desc ++ [.method (v "q") s!"set {name}" [x, a 1] [], .method (v "from") s!"set {name}" [x, a 1] [], at' (l "g") (v "e") ".set", .call (v "g") [x, a 1] []] ++ trap x "set" [no, a 1, x] []
      | "has" => trap x "has" [no] []
      | _ => trap x "deleteProperty" [no] [] }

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
  both "defineProperty" (described (a 1) (a 2) (a 3) :: ret (a 1) :: trap (a 1) "defineProperty" [no, a 3] []) ++
  [O "defineProperties" [to (a 1) " descs" (a 2), ret (a 1)],
   O "assign" (ret (a 1) :: parts (a 1) (.from 2)),
   O "create" [.make out "object", to out " parts" (a 1), to out " descs" (a 2)]] ++
  both "setPrototypeOf" (to (a 1) " parts" (a 2) :: ret (a 1) :: trap (a 1) "setPrototypeOf" [a 2] []) ++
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
   O "freeze" [ret (a 1)], O "seal" [ret (a 1)], O "preventExtensions" [ret (a 1)], O "is" [], O "hasOwn" (trap (a 1) "getOwnPropertyDescriptor" [no] []), O "isFrozen" [], O "isSealed" [], O "isExtensible" [],
   row "Object" [ret (a 1)], row "Object.hasOwnProperty" (trap (a 0) "getOwnPropertyDescriptor" [no] []),
   R "get" ([.load out (a 1) (.prop (a 2)), .method (a 1) "get *" [a 3] [out], .without 3 (l "self") (a 1), .method (a 1) "get *" [v "self"] [out]]),
   R "set" ([.store (a 1) (.prop (a 2)) (a 3), .method (a 1) "set *" [a 1, a 3] []] ++ trap (a 1) "set" [no, a 3, a 1] []),
   R "has" (trap (a 1) "has" [no] []), R "deleteProperty" (trap (a 1) "deleteProperty" [no] []),
   R "apply" [at' (l "e") (a 3) "[*]", .call (a 1) [a 2, v "e", v "e", v "e", v "e", v "e", v "e"] [out]],
   R "construct" [at' (l "e") (a 2) "[*]", .make (l "new") "object", ret (v "new"), .call (a 1) [v "new", v "e", v "e", v "e", v "e", v "e", v "e"] [out]],
   -- It is the target, and each use of it can run a function of the handler.
   row "Proxy" ([.make out "proxy", to out " parts" (a 1), to out " target" (a 1), to out " handler" (a 2), .give out "call"]) [proxied]]

/-! ### Functions, events, timers and texts -/

/-- The old way to describe an accessor. -/
def old : List Row := [("__defineGetter__", ".get"), ("__defineSetter__", ".set")].map fun (n, how) =>
  let p (i : Nat) : At := .own (.par "define" i)
  { callee := s!"js get {n}", word := n, body := [.give out "define"], made := [{ name := "define", params := 3, body := [.make (l "d") "description", to (v "d") how (p 2), .store (p 0) (.key " desc" (p 1)) (v "d")] }] }

def functions : List Row :=
  ["CallableFunction", "NewableFunction", "Function"].flatMap fun F =>
    [row s!"{F}.call" [.call (a 0) [a 1, .from 2] [out]],
     row s!"{F}.apply" [at' (l "e") (a 2) "[*]", .call (a 0) [a 1, v "e", v "e", v "e", v "e", v "e", v "e"] [out]],
     row s!"{F}.bind" [.give out "bound"] [{ name := "bound", params := 7, body := [.call (a 0) ([a 1, .from 2] ++ (List.range 6).map fun i => .own (.par "bound" (i + 1))) [.res "bound" 0]] }]]

def on (k : At) : Part := .key " on" k
/-- An emitter of Node. Its methods are parts of it too, since a program without types finds them there. -/
def emitter : List Row :=
  let put (self k f : At) : List Do := [.store self (on k) f]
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
    [row s!"{T}.addEventListener" [.store (a 0) (on (a 1)) (a 2)], row s!"{T}.removeEventListener" [], row s!"{T}.dispatchEvent" ([to (a 1) ".target" (a 0), to (a 1) ".currentTarget" (a 0)] ++ run (a 0) (a 1))]) ++
  [row "EventTarget" [.make out "target"], row "EventTarget.constructor" [], row "Event" [.make out "event"],
   row "CustomEvent" [.make out "event", at' (l "x") (a 2) ".detail", to out ".detail" (v "x")],
   row "AbortController" [.make out "controller", .make (l "signal") "signal", to out ".signal" (v "signal")],
   { row "AbortSignal.onabort" [to (a 0) " on*" (a 1)] with callee := "js set AbortSignal.onabort" },
   row "AbortController.abort" ([at' (l "signal") (a 0) ".signal", .make (l "event") "event", to (v "event") ".target" (v "signal"), to (v "signal") ".reason" (a 1)] ++ run (v "signal") (v "event"))]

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
  ["Error", "TypeError", "RangeError", "SyntaxError", "ReferenceError", "EvalError", "URIError", "AggregateError"].map fun n => row n (born "error" ++ [to self ".message" (a 1), at' (l "cause") (a 2) ".cause", to self ".cause" (v "cause")] ++ run)

/-- A symbol that the first argument can have, in place of the function. -/
def texts : List Row :=
  let S (n sym : String) (b : List Do := []) := row s!"String.{n}" ([at' (l "by") (a 1) s!".@@{sym}", .call (v "by") [a 1, a 0, a 2] [out]] ++ b ++ textOf out (a 0))
  [S "replace" "replace" [.dark (l "m") "a part of a text", .call (a 2) [no, v "m", v "m", v "m", v "m", v "m", v "m"] [l "r"]],
   S "replaceAll" "replace" [.dark (l "m") "a part of a text", .call (a 2) [no, v "m", v "m", v "m", v "m", v "m", v "m"] [l "r"]], S "search" "search"] ++
  rows "String" ["toString", "valueOf"] [ret (a 0)] ++
  rows "String" ["trim", "trimStart", "trimEnd", "toLowerCase", "toUpperCase", "slice", "substring", "substr", "padStart", "padEnd", "repeat", "charAt", "at", "normalize"] (textOf out (a 0)) ++
  nothing "String" ["charCodeAt", "codePointAt"] ++ rows "String" ["startsWith", "endsWith", "includes", "indexOf", "lastIndexOf", "localeCompare"] (texted (a 1)) ++
  [row "String.concat" ([.put (l "x") (.from 1)] ++ texted (v "x") ++ textOf out (a 0)),
   row "String" ([.text (l "none") "", .join out (a 1) (v "none"), at' out (a 1) " text"] ++ texted (a 1)), row "encodeURIComponent" (texted (a 1) ++ textOf out (a 1)), row "encodeURI" (texted (a 1) ++ textOf out (a 1)),
   row "JSON.stringify" ([.put (l "x") (a 1), at' (l "x") (v "x") "{*}", at' (l "x") (v "x") "[*]", .method (v "x") "get *" [v "x"] [l "x"], at' (l "f") (v "x") ".toJSON", .call (v "f") [v "x"] [l "x"],
     at' (l "date") (v "x") ".toISOString", .call (v "date") [v "x"] [],
     .call (a 2) [v "x", no, v "x"] [l "x"], unknownText out] ++ trap (v "x") "ownKeys" [] []),
   row "JSON.parse" [.dark out "what JSON.parse gives", .call (a 2) [no, no, .own out] [out]]]

/-- What prints a value asks it for its own form, and what is in it too. -/
def console : List Row :=
  let print : List Do := [.put (l "x") (.from 1), at' (l "x") (v "x") "{*}", at' (l "x") (v "x") "[*]", at' (l "f") (v "x") ".@@custom", at' (l "f") (v "x") "{?}", .call (v "f") [v "x"] [l "x"],
    .method (v "x") "get @@toStringTag" [v "x"] []] ++ texted (v "x")
  rows "Console" ["log", "error", "warn", "info", "debug", "trace", "dir", "table", "group", "assert"] print ++ nothing "Console" ["time", "timeEnd", "count", "groupEnd"]

def all : List Row := array ++ iterator ++ tables ++ promises ++ objects ++ old ++ functions ++ emitter ++ (emitter.drop 2).map called ++ targets ++ timers ++ errors ++ texts ++ console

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
