module

meta import Mitos.Walk
meta import Cli.Found.Basic
meta import Cli.Homes
public import Cli.Commands.Options
public import Cli.Commands.Forms
public import Cli.Commands.Quiet
public import Cli.Commands.At.Hit
public import Cli.Unread
public import Cli.Strays
public import Cli.Chains
public import Cli.Lead
public import Cli.Spelled
public import Cli.Ask
public import Cli.DirectText
public import Cli.Near

public section

/-!
# `mitos ask` and `mitos uses`
-/

namespace Cli.Commands

/-- A name as somebody can ask for it again, with its place. The kind stands before it only if the name alone means something else or more. -/
def pasted (w : Wired) (all : List Mitos.State) (s : Mitos.State) : String :=
  let alone := (all.filter (·.name == s.name)).length == 1 && ((w.look s.name) == [s] || (w.look s.name).isEmpty)
  s!"{if alone then "" else s.point ++ ":"}{s.name}{((w.spans.find? (·.name == s.name)).elim "" fun x => s!"  {x.file}:{x.first}")}"

/-- Why nothing is found under a name. `missed` are files that nobody read and that have its word, and `unread` why some files were not read. -/
def nothing (w : Wired) (root name : String) (missed : List (String × String)) (unread : List String) (langs : List String := []) : IO String := do
  -- Who names a language wants to hear of that one.
  let (missed, others) := missed.partition fun (f, _) => ofLangs langs f
  -- With a reader that read nothing, nobody knows what is there.
  unless w.failed.isEmpty do return s!"it is not known if anything is named {name}: {"; ".intercalate w.failed}"
  -- A file that cannot be read can only have it if its text has each part of the name.
  let parts := (((name.splitOn ":").getLastD "").splitOn "/").flatMap (·.splitOn ".") |>.filter (· != "")
  let mut doubts := []
  let holes := w.graph.ledger.parts.flatMap (·.holes)
  -- The file says more than a group with its names.
  let files := Std.HashSet.ofList w.files
  let filed := Std.HashSet.ofList (holes.filterMap fun h => (h.src.name?.filter files.contains).map fun _ => h.why)
  -- A file can have thousands of holes, and it is looked at once.
  let mut looked : Std.HashMap String (Option Bool) := {}
  for h in holes.filter fun h => h.src.name?.isSome || !filed.contains h.why do
    let file := h.src.name?.getD ""
    if doubts.length < 5 && !doubts.contains h.why then
      let has ← match looked[file]? with
        | some x => pure x
        | none => pure <| (← (IO.FS.readFile (root / file)).toBaseIO).toOption.map fun t => parts.all (hasWord · t)
      looked := looked.insert file has
      if name.contains '*' || has.getD h.src.name?.isNone then
        doubts := doubts ++ [h.why]
  -- Those with the same last part come first, for a wrong folder or type. Then come those that are a letter or two away.
  let asked : String := (w.part (withDots (tidy name))).2
  let line : Bool := (name.splitOn ":").getLast?.any (·.isNat)
  let far (s : Mitos.State) : Nat := (far? asked s.name).getD asked.length
  let same := ((w.near name).filter (·.point != library)).mergeSort fun a b => far a ≤ far b
  let spots := w.spots.filter (·.1 != library)
  let within := if line then [] else inside asked spots
  let near : List Mitos.State := if line then same else unique (same ++ (nearestNames 5 asked spots).map fun (k, n) => ⟨k, n⟩)
  -- The readers know only what they read. The text knows each declaration, as for `show`.
  let more ← if !near.isEmpty || !within.isEmpty || line || name.contains '*' then pure [] else nearDecls root name (w.files.filter (ofLangs langs))
  let hint := if !more.isEmpty then "Named alike:" :: more.map (fun d => s!"  {d.name}  {d.file}:{d.first}") else if !within.isEmpty then
      s!"It has {many within.length "name"} in it, so it is a type or a package. Ask about these:" :: ((within.take 10).map fun (k, n) => s!"  {pasted w [⟨k, n⟩] ⟨k, n⟩}") ++
        (if within.length > 10 then [s!"  … and {within.length - 10} more"] else []) ++
        [s!"Who uses {lastPart asked} itself: `mitos uses {asked}` for a type of Go, else git grep -nw {lastPart asked}"] else match near with
    | [] => if line then ["A line is no name. Ask about a function or a type that is there."] else
        ["A name is a folder, a type and a function, as in `server/app.Server.Get`, or the end of that. In TypeScript the file stands for the folder: `web/src/orders.Page.submit`."]
    | near => s!"Named alike:" :: (near.take 5).map (fun s => s!"  {pasted w [s] s}") ++ if same.length > 5 then [s!"  … and {same.length - 5} more"] else []
  let dark := (missed.take 5).map (fun (f, why) => match why.dropPrefix? "it " with
    | some why => s!"  ? {f} {why}, and has the word {word asked}"
    | none => s!"  ? {f} has the word {word asked}, and was not read: {why}") ++
    if missed.length > 5 then [s!"  … and {missed.length - 5} more files"] else []
  -- A route or a request that nobody could read has no name, and its file need not have the path as one word.
  let routes := if (requestOf name).isNone then [] else unique ((w.openWire.map (·.why)).filter fun why => [" serves ", " serves,", "serves is not read", "HTTP request whose operation is not known"].any fun p => (why.splitOn p).length > 1)
  doubts := doubts.filter (!routes.contains ·)
  let dark := dark ++ (routes.take 5).map (s!"  ? {·}") ++ if routes.length > 5 then [s!"  … and {routes.length - 5} more places that serve or send something"] else []
  let head := if dark.isEmpty then s!"nothing is named {name}" else s!"it is not known if anything is named {name}"
  -- What a hole says of a file is said already.
  let said := doubts.filter fun d => !missed.any fun (f, _) => d.startsWith (f ++ " ")
  let away := if name.contains '*' && !unread.isEmpty then [s!"A pattern stands for names that were read. It does not look in: {"; ".intercalate ((unread.take 5).map fun why => if why.startsWith "it " then "a file, because " ++ why else why)}"] else []
  let away := away ++ if others.isEmpty then [] else [s!"The word {word asked} is in {many others.length "file"} that --lang leaves out, such as {others.head!.1}"]
  return "\n".intercalate (head :: dark ++ away ++ said.map ("  ? " ++ ·) ++ if name.contains '*' then [] else hint)

def which (w : Wired) (name : String) (found : List Mitos.State) (all : Bool) : String :=
  "\n".intercalate <| s!"{found.length} things are named {name}. Which one?" ::
    (found.take (if all then found.length else 20)).map (fun s => s!"  {pasted w found s}") ++
    if found.length > 20 && !all then [s!"  … and {found.length - 20} more (--all)"] else []

/-- The reader for Lean gives the name of a file to its commands, such as `#guard`. Nothing uses these, and who imports the
file is no link. So "nothing uses it" would be true and would mislead. In TypeScript an import is a link. -/
def refuseFile (w : Wired) (s : Mitos.State) : IO Unit := do
  if s.name.endsWith ".lean" && w.files.contains s.name && w.read.any (·.names.any (·.2 == s.name)) then
    throw (.userError s!"{s.name} is a file, and who imports it is not followed here. `mitos checks {s.name}` counts the files that import it. \
      Or ask about a name in it")

/-- What was asked for, read once for all names. -/
private structure Asking where
  o : Options
  w : Wired
  root : String
  scope : Scope
  /-- Where the names are. Few questions need it, and it looks at each link. -/
  homes : IO Homes
  /-- Nobody said which languages are meant. A folder after `--in` leaves that open too, if several are read. -/
  unsaid : Bool
  reading : Reading
  /-- The search for each word of the question, which began before the code was read. -/
  found : List (String × Task (Except IO.Error (Option (List String))))
  /-- Whether the tests of Go were read. -/
  tests : Bool
  /-- Whether the name is surely one of the languages that were read, so that code of another one says nothing of it. -/
  apart : Bool := false
  /-- Languages that are here and were not read, since this walk comes to nothing that they have in common with the ones that were. -/
  elsewhere : List String := []
  /-- The same code for a question about what runs. Only a new signature needs it beside the names. -/
  byValue : IO Wired := pure w

/-- The files that nobody read and that have the word of this name, each with the reason. To look into a file costs time, so `only` says which ones are asked for. -/
private def Asking.missed (a : Asking) (name : String) (only : String → Bool := fun _ => true) : IO (List (String × String)) := do
  let x := word (a.w.part (withDots (tidy name))).2
  -- If Git could not look, each of them can have it.
  let found ← match a.found.lookup x with | some t => IO.ofExcept (← IO.wait t) | none => having a.root x []
  -- An operation such as `GET /{}` has no word that a file can be asked for.
  let has := if x == "" then none else found.map Std.HashSet.ofList
  (a.w.files.filterMap fun f => if has.all (·.contains f) && only f then (a.reading.why f).map (f, ·) else none).filterM fun (f, _) => do
    -- In these languages it is known what a comment is.
    if x == "" || !spoken.any (codeFor ·.1 f) then return true
    match ← textOf s!"{a.root}/{f}" with | some text => return !isXml f text && writes f text x | none => return true

/-- `useRules.ts` that has `useRules`, as each hook and each component does: the end of both names is the same, and the function is meant. The file has a name of its own,
`web/useRules`, and who writes that gets it, since nothing else is named so. -/
def withoutItsFile (all : List Mitos.State) : List Mitos.State :=
  let has := Std.HashSet.ofList (all.map (·.name))
  all.filter fun s => !has.contains s!"{s.name}.{lastPart s.name}"

#guard (withoutItsFile [⟨"code", "web/useRules"⟩, ⟨"code", "web/useRules.useRules"⟩, ⟨"code", "web/b.useRules"⟩]).map (·.name) == ["web/useRules.useRules", "web/b.useRules"]

/-- The same facts, and each file that nobody read and that can send a request which they know. -/
private def Asking.strays (a : Asking) (w : Wired) : IO Wired := do
  let ops := w.httpNames
  if ops.isEmpty then return w
  -- A reader says of some files itself that they can send one.
  let told := Std.HashSet.ofList (w.openWire.map fun h => (h.why.splitOn " ").headD "")
  let files := (w.files.filter fun f => a.scope.hasFile f && meant a.tests f && !noCode f && !aside f && !told.contains f).filterMap fun f => (a.reading.why f).map (f, ·)
  return w.astray (Cli.strays ops (← files.filterMapM fun (f, why) => return (← textOf s!"{a.root}/{f}").map (f, why, ·)))

/-- All that this name can mean: what has the name, and else what another way to write it stands for. The second is `true` for those. -/
private def Asking.named (a : Asking) (n : String) : IO (List Mitos.State × Bool) := do
  -- A test has names of its own, and few questions are about them.
  -- What a library keeps of a function has a name that only the core made. Nobody asks for that.
  let real (all : List Mitos.State) := match all.filter fun s => !s.name.startsWith Ir.Program.boxHead with | [] => all | own => own
  let first (all : List Mitos.State) := withoutItsFile <| real <| if !(a.o.direct && a.o.back) then all else match all.filter fun s => !a.w.inTest s.name with | [] => all | own => own
  let exact := a.w.look n
  -- A whole name in one language can be the end of a name in another one. Nobody said which is meant, so both are, if there are few.
  let hidden := if a.unsaid || !a.o.within.isEmpty || a.o.to.isNone && a.o.lang.isEmpty then a.w.hidden n else []
  match first (if exact.length == 1 && hidden.length > 2 then exact else exact ++ hidden) with
  | [] =>
    let mods ← (a.w.files.filter fun f => (f.splitOn "/").getLast! == "go.mod").filterMapM fun (f : String) =>
      return (modulePath (← IO.FS.readFile (a.root / f))).map (·, folderOf f)
    let others := first (a.w.others (← a.homes) mods n)
    -- Two with one name, as overloads in C++, are told apart by their place: `T.check@a.h:12`. Who asks does not know that.
    let others := if !others.isEmpty || n.contains '@' then others else first <| (a.w.spots.filter fun (_, x) => match x.splitOn "@" with
      | [base, place] => place.contains ':' && Cli.names n base
      | _ => false).map fun (p, x) => ⟨p, x⟩
    -- An instance without a name has lines all the same, and the reader knows how it is called.
    let there : Option Span := match others, hitOf n with
      | [], some (f, l, _) => (a.w.spans.filter fun s => (filesNamed a.w.files f).contains s.file && s.first ≤ l && l ≤ s.last).foldl (init := none) fun (best : Option Span) (s : Span) =>
          if best.any fun b => b.last - b.first ≤ s.last - s.first then best else some s
      | _, _ => none
    return (match there with | some s => (a.w.spots.filter (·.2 == s.name)).map (fun (p, x) => ⟨p, x⟩) | none => others, true)
  | found => return (found, false)

/-- A name that means two or three things asks about each of them, so that nobody has to ask again. More are only listed, since their answers are long. The second is what
to say of that. -/
private def Asking.spread (a : Asking) (n : String) : IO (List String × List String) := do
  if a.o.to.isSome || n.contains '*' then return ([n], [])
  let found := (← a.named n).1
  if found.length == 2 || found.length == 3 then return (found.map fun s => s!"{s.point}:{s.name}", [s!"{found.length} things are named {n}. Here is each."])
  let more := if found.length == 1 && a.o.lang.isEmpty then (a.w.hidden n).filter fun s => !a.w.inTest s.name && !found.contains s else []
  return ([n], if more.isEmpty then [] else [s!"{many more.length "more name"} of another language {if more.length == 1 then "ends" else "end"} so, and {if more.length == 1 then "is" else "are"} not in this answer: {", ".intercalate ((more.take 3).map fun s => (pasted a.w more s).replace "  " " ")}{if more.length > 3 then ", …" else ""}"])

/-- What a name means here. It comes back as `mitos` writes it, since a `*` in `(*T).M` is no pattern. -/
private def Asking.find (a : Asking) (n : String) (several : Bool) : IO (String × List Mitos.State) := do
  match ← a.named n with
  | ([], _) => throw (.userError (← nothing a.w a.root n (← if n.contains '*' then pure [] else a.missed n) (unique (a.w.files.filterMap a.reading.why)) (← readersOf a.o.lang)))
  | ([s], other) => return (if other then s.name else n, [s])
  | (many, true) => throw (.userError (which a.w n many a.o.all))
  | (many, false) =>
    if several && n.contains '*' then return (n, many)
    let more ← a.missed n (a.reading.skipped.get.contains ·)
    throw (.userError ("\n".intercalate (which a.w n many a.o.all :: more.map fun (f, why) => s!"  ? {f} has the word too, and was not read: {why}")))

/-- Who gave each of these reasons, and the rule by which it opens an answer. A reader is named with the unit that it read. -/
def reasonsBy (w : Wired) (reasons : List String) : List (String × String × String) :=
  let asked := Std.HashSet.ofList reasons
  let by_ := w.graph.ledger.parts.foldl (init := (∅ : Std.HashMap String String)) fun m p => p.holes.foldl (init := m) fun m h =>
    if asked.contains h.why then m.insertIfNew h.why (if p.who.isEmpty then p.unit else s!"{", ".intercalate p.who}: {p.unit}") else m
  reasons.map fun r => (r, by_.getD r "mitos", (w.ruleOf (why := r)).id)

/-- Files of another language that use this by the name of its symbol: Go and C call each other so, and Lean and C. A question about one step follows each language alone, so
these files open the answer, and their lines are there as text. -/
private def Asking.seam (a : Asking) (s : Mitos.State) : IO (List (String × String)) := do
  let some own := ((a.w.spans.find? (·.name == s.name)).map (·.file)).or (a.w.read.findSome? fun f => (f.homesOf s.name).head?) | return []
  let some text ← textOf s!"{a.root}/{own}" | return []
  let x := word s.name
  let isC (f : String) := codeFor "c" f || [".h", ".hpp", ".hh"].any (f.endsWith ·)
  let fromC := isC own
  -- The symbols that C can say for it. Only somebody who exports it has one.
  let symbols := if fromC then [x] else (text.splitOn "\n").filterMap fun l =>
    if own.endsWith ".go" then (if l.trimAsciiEnd.copy == s!"//export {x}" then some x else none)
    else match l.splitOn "export " with
      | _ :: e :: _ => if hasWord x l then some (e.takeWhile fun c => c.isAlphanum || c == '_').copy else none
      | _ => none
  let mut out := []
  for symbol in symbols.eraseDups do
    let some files ← (match if symbol == x then a.found.lookup x else none with | some t => do IO.ofExcept (← IO.wait t) | none => having a.root symbol []) | continue
    for f in files do
      if aside f || !a.scope.hasFile f || f == own then continue
      let some there ← textOf s!"{a.root}/{f}" | continue
      let uses := if fromC then f.endsWith ".go" && (there.splitOn s!"C.{symbol}").length > 1 && (there.splitOn "import \"C\"").length > 1 || f.endsWith ".lean" && (there.splitOn s!"\"{symbol}\"").length > 1
        else isC f && writes f there symbol
      if uses then out := out ++ [(f, s!"{f} has the word {symbol}, and no reader says anything of it: it is of another language. `mitos ask {s.name} --back` follows that")]
  return out

/-- Who gets to a function of Lean after `where` and not to the one around it, such as a theorem about `f.go`. The answer about `f` is complete without them, and who deletes or
changes `f` needs them. `reached` has those of the answer. Each part comes with them, and with whether that is all. -/
def apartOf (w : Wired) (s : Mitos.State) (reached : Std.HashSet String) : IO (List (String × List String × Bool)) := do
  let some own := w.spans.find? (·.name == s.name) | return []
  let parts := w.spans.filter fun x => x.file == own.file && x.name.startsWith (s.name ++ ".") && own.first ≤ x.first && x.last ≤ own.last && !reached.contains x.name
  let names := Std.HashSet.ofList (s.name :: parts.map (·.name))
  (← parts.mapM fun x => do
    let a := (← w.walk { s with name := x.name } true)
    return (x.name, unique ((a.answer.nearest.map (·.1.name)).filter fun n => !reached.contains n && !names.contains n), a.answer.complete)) |>.filter (!·.2.1.isEmpty) |> pure

/-- What of the project is not in an answer about these names, for people and for programs. A reader that was asked for and failed is always said, and so is a file
of another language that could not be read and has the word. -/
private def Asking.lacking (a : Asking) (names : List (String × String)) (r : Report) (j : Lean.Json) : IO (Report × Lean.Json) := do
  let missed := unique (← names.mapM fun (_, n) => a.missed n fun f => a.o.json || a.reading.skipped.get.contains f).flatten
  let strange := missed.filter fun (f, _) => a.reading.skipped.get.contains f && a.o.within.isEmpty && !names.any fun (point, _) => sameKind point f
  let failed := if a.w.lost.isEmpty then [] else [s!"Not read, and not in this answer: {reasons (a.w.lost.map (·.2))}"]
  let notes := if strange.isEmpty then [] else [s!"The word is in files that were not read, and not in this answer: {"; ".intercalate ((strange.take 3).map fun (f, why) => s!"{f}, {why}")}{if strange.length > 3 then s!"; and {strange.length - 3} more" else ""}"]
  let notes := notes ++ (a.o.names ++ a.o.to.toList).filterMap fun n => a.w.wider n (names.map (·.2))
  for n in notes do IO.eprintln s!"mitos: {n}"
  let rows (k : String) (xs : List (String × String)) : Lean.Json := .arr (xs.map fun (x, why) => .mkObj [(k, .str x), ("why", .str why)]).toArray
  let stays := if a.elsewhere.isEmpty then [] else [s!"no code of {", ".intercalate a.elsewhere}, since this comes to no operation"]
  let r := { r with more := r.more ++ failed ++ notes, basis := r.basis ++ stays }
  if !a.o.json then return (r, j)
  -- Here nobody has to add a wiring: the language was left out on purpose.
  let dark := a.w.darkHere.map fun (l, why) => (l, if a.apart && why.startsWith "--use" then s!"{if a.o.direct then "it does not declare the name" else "nothing here comes to it"} (--lang {langOf l})" else why)
  let who := reasonsBy a.w (((j.getObjVal? "open_because").toOption.bind (·.getArr?.toOption)).getD #[] |>.toList.filterMap (·.getStr?.toOption))
  let j := j.setObjVal! "open_by" (.arr (who.map fun (why, by_, rule) => .mkObj [("reason", why), ("by", by_), ("rule", rule)]).toArray)
  let j := if stays.isEmpty then j else j.setObjVal! "basis" (.arr (((j.getObjVal? "basis").toOption.bind (·.getArr?.toOption)).getD #[] ++ (stays.map Lean.Json.str).toArray))
  return (r, (j.setObjVal! "not_read" (rows "language" (if a.w.config.extensions.isEmpty then dark else a.w.lost.map (·.2)))).setObjVal! "files_not_read" (rows "file" missed))

/-- What a name means, and `true` for a request or a route that no code names. One whose address nobody knows can be that one. -/
private def Asking.orOpen (a : Asking) (asked : String) : IO (Bool × String × List Mitos.State) := do
  -- `operation:GET /a` is the same question as `GET /a`.
  let (kind, n) := a.w.part asked
  let n := if kind == some "operation" then n else asked
  -- `* /a` is a route for each method, and no pattern.
  if (requestOf n).isNone || ((n.dropPrefix? "* ").elim n (·.copy)).contains '*' || a.w.openWire.isEmpty || !(← a.named n).1.isEmpty then return (false, ← a.find asked true)
  return (true, n, [⟨"operation", n⟩])

/-- What a function of a library runs is not read, so a question that goes on from one has no answer. -/
private def refuseLibrary (from_ : List Mitos.State) : IO Unit := do
  if let some s := from_.find? (·.point == library) then
    throw (.userError s!"{s.name} is code of a library, which mitos does not read, so nobody knows what it reaches. `mitos ask {s.name} --back` says what reaches it")

/-- Whether a file was made by a generator: the comment at its top says so, as Go asks for and as the plugins of `protoc` write it. -/
def madeBy (text : String) : Bool :=
  let top := ((text.take 2000).copy.toLower.splitOn "\n").takeWhile fun l => let l := l.trimAscii.copy; l == "" || ["//", "/*", "*", "#", "--"].any (l.startsWith ·)
  top.any fun l => (l.splitOn "generated").length > 1

#guard madeBy "// Code generated by protoc-gen-go. DO NOT EDIT.\n\npackage a" && madeBy "/* eslint-disable */\n// @generated by protobuf-ts" && !madeBy "package a\n// Code generated"

/-- The users of an operation: who sends or serves it, and in place of generated code those who call that. -/
private def Asking.throughMade (a : Asking) (w : Wired) (d : Direct) : IO Direct := do
  if d.start.point != "operation" || !d.back then return d
  let files := Std.HashMap.ofList (w.spans.map fun s => (s.name, s.file))
  let known ← IO.mkRef (∅ : Std.HashMap String Bool)
  let isMade (s : Mitos.State) : IO Bool := do
    let some f := files[s.name]? | return false
    if let some b := (← known.get)[f]? then return b
    let b := ((← textOf s!"{a.root}/{f}").map madeBy).getD false
    known.modify (·.insert f b)
    return b
  -- A folder after `--in` is about the users. What stands for the operation can be anywhere.
  let full ← if a.scope.all then pure d else w.direct a.root d.start true d.signature {}
  let mut todo := unique (full.hops.map (·.after))
  let mut parts : List Direct := []
  let mut seen : Std.HashSet String := ∅
  -- Generated code can call generated code.
  for _ in [0:4] do
    let mine ← todo.filterM fun s => do return !seen.contains s.name && (← isMade s)
    if mine.isEmpty then break
    todo := []
    for s in mine do
      seen := seen.insert s.name
      let e ← w.direct a.root s true d.signature a.scope
      parts := parts ++ [e]
      let full ← if a.scope.all then pure e else w.direct a.root s true d.signature {}
      todo := todo ++ full.hops.map (·.after)
  let made ← (unique ((d :: parts).flatMap fun e => e.hops.map (·.after))).filterM isMade
  let made := Std.HashSet.ofList (made.map (·.name))
  return d.withStandIns parts (made.contains ·.name)

/-- With a new signature each call has to change, also one of a value that can be this function. From the other end it is the same: each function that a value can be where the start calls it,
and what needs the signature of the start. -/
private def Asking.throughValues (a : Asking) (d : Direct) : IO Direct := do
  if !d.signature || !["code", "declaration"].contains d.start.point then return d
  let w ← a.byValue
  if !d.back then
    let alike ← a.w.direct a.root d.start true true a.scope
    let parts ← if (w.look d.start.name).isEmpty then pure [] else pure [← w.direct a.root d.start false false a.scope]
    return { d.withCallers parts with same := alike.same }
  -- What needs the same signature is called in the same way. Of a long list the names have to be enough.
  let group := d.start :: (d.same.map (·.1)).take 50
  let parts ← (group.filter fun s => !(w.look s.name).isEmpty).mapM fun s => w.direct a.root s true false a.scope
  return d.withCallers parts

/-- The code of a walk for which nobody knows a file. An operation has none either, and that is no finding. -/
def withoutFile (homes : Homes) (w : Walked) : List String :=
  unique ((w.answer.nearest.filter fun (s, _) => ["code", "declaration"].contains s.point && s != w.start && homes.unknown s.name).map (·.1.name))

/-- Nobody reads a list of more names. -/
def longList : Nat := 200

/-- Questions with a shorter answer, with the names of this one, so that a person can copy them. -/
def shorterThan (name : String) (back : Bool) (other : Option Mitos.State) (file : Option String) : List String :=
  let ask := s!"mitos ask {name}{if back then " --back" else ""}"
  [s!"one step: `{ask} --direct`"] ++ (other.map fun s => if back then s!"one name: `mitos ask {s.name} --to {name}`" else s!"one name: `mitos ask {name} --to {s.name}`").toList ++
    (file.map fun f => s!"one folder: `{ask} --in {if folderOf f == "" then f else folderOf f}`").toList

#guard shorterThan "a.F" true (some ⟨"code", "b.G"⟩) (some "a/f.go") == ["one step: `mitos ask a.F --back --direct`", "one name: `mitos ask b.G --to a.F`", "one folder: `mitos ask a.F --back --in a`"]
#guard shorterThan "a.F" false none (some "f.go") == ["one step: `mitos ask a.F --direct`", "one folder: `mitos ask a.F --in f.go`"]

/-- The answer about one name, for people and for programs. -/
private def Asking.answer (a : Asking) (name : String) : IO (Report × Lean.Json) := do
  let (o, w, root) := (a.o, a.w, a.root)
  if let some goal := o.to then
    let orOpen := a.orOpen
    let ((open1, name, starts), (open2, goal, goals)) := (← orOpen name, ← orOpen goal)
    let known (l : Led) : IO Led := do
      for (isOpen, n) in [(open1, name), (open2, goal)] do
        if isOpen && !(l.result matches .unknown ..) then let (_, _) ← a.find n true
      return l
    -- Nobody asks if a thing leads to itself, so a pattern stands for the others.
    let (starts, goals) := if let [g] := goals then (starts.filter (· != g), goals)
      else if let [s] := starts then (starts, goals.filter (· != s)) else (starts, goals)
    if let [g] := if o.back then starts else goals then unless (if o.back then name else goal).contains '*' do refuseFile w g
    if starts.isEmpty || goals.isEmpty then throw (.userError s!"{name} and {goal} are the same thing")
    refuseLibrary (if o.back then goals else starts)
    if let some s := starts.find? goals.contains then
      throw (.userError s!"{name} and {goal} both have {s.name}. Ask about names that only one of them has")
    let done (r : Report) (j : Lean.Json) := a.lacking ([starts, goals].filterMap fun | [s] => some (s.point, s.name) | _ => none) r j
    let ask (w : Wired) : IO (Led × Report) := do
      let l ← known (← (← w.lead name goal starts goals o.back).sure w root starts goals)
      let l ← l.withAlone w name goal starts goals
      return (l, l.report w.config (← l.code w root))
    if w.still.isNone || (starts ++ goals).any (overHttp ·.name) then let (l, r) ← ask w; return ← done r (l.json r)
    -- A "no" without HTTP stays one, also if nobody knows what goes over HTTP.
    let (near, r) ← ask w.butHttp
    if near.result matches .way .. then return ← done r (near.json r)
    let (l, full) ← ask w
    match near.sureNo, l.result with
    | true, .unknown a b =>
      let r := { r with head := r.head.replace "? no" "? no without HTTP", more := s!"over HTTP: not known, for {many (unique ((a ++ b).map (·.why))).length "reason"}" :: r.more }
      return ← done r ((l.json full).setObjVal! "leads_but_http" (if near.lacks.word == .resolved then "unknown" else "no"))
    | _, .unknown a b =>
      if !near.aloneNo || l.aloneNo then return ← done full (l.json full)
      let r := { r with head := r.head.replace "itself" "itself without HTTP", more := r.more ++ [s!"over HTTP: not known, for {many (unique ((a ++ b).map (·.why))).length "reason"}"] }
      return ← done r (l.json full)
    | _, _ => return ← done full (l.json full)
  let (isOpen, _, found) ← a.orOpen name
  let (_, [s]) ← if isOpen && !o.direct then pure (name, found) else a.find name false | throw (.userError s!"{name} is not one thing")
  -- Nothing that was read can be it, so nobody means it.
  if isOpen && !o.direct then if (← w.walk s o.back).answer.holes.isEmpty then discard <| a.find name false
  -- Who names a folder asks about its code. If nobody reads that, the answer is no plain `none`.
  let w ← if o.within.isEmpty then pure w else do
    let has := Std.HashSet.ofList ((← a.missed s.name).map (·.1))
    -- Of some of these files the answer speaks by itself: tests, and what is not built, if the name is of the same language.
    let told := Std.HashSet.ofList (if o.direct && o.back && has.any a.scope.hasFile then w.unread a.scope else [])
    -- No code of one language names a thing of another one, so for one step such a file hides nothing. A walk can come to it over an operation.
    let own := if !a.apart || !o.direct || !["code", "declaration"].contains s.point then none else ((w.spans.find? (·.name == s.name)).map (·.file)).or (w.read.findSome? fun f => (f.homesOf s.name).head?)
    pure (w.blind (missedIn a.tests o.back a.reading.why (w.files.filter fun f => !own.any (twoLanguages · f)) a.scope.folders (word s.name) fun f =>
      has.contains f && !told.contains f && !(a.reading.skipped.get.contains f && sameKind s.point f)))
  let w ← if o.direct && o.back then do
      let x := word s.name
      let have_ := (← match a.found.lookup x with | some t => IO.ofExcept (← IO.wait t) | none => having root x []).map Std.HashSet.ofList
      pure (quiet (w.blind (← a.seam s)) x a.scope.hasFile fun f => have_.all (·.contains f))
    else pure w
  if o.back then refuseFile w s else refuseLibrary [s]
  let w ← if o.back then a.strays w else pure w
  let full := w
  let w := if overHttp s.name then w else w.butHttp
  if o.direct then
    let d ← a.throughValues (← a.throughMade w (← w.direct root s o.back o.signature a.scope))
    -- A library in TypeScript has code that only its tests import, since a page of `package.json` exports it. So there a test is what stands in a file of tests.
    let fileOf := Std.HashMap.ofList (w.spans.map fun s => (s.name, s.file))
    let d := { d with inTest := fun s => match fileOf[s.name]? with | some f => if codeFor "ts" f then inTest f else d.inTest s | none => d.inTest s }
    let code ← d.code w root
    let r := d.report w.config code o.all
    return ← a.lacking [(s.point, s.name)] r (d.json code r)
  let homes ← if a.scope.all then pure none else some <$> a.homes
  -- With `short` the answer shows only steps to operations. Their grade needs no text, so no other file is read.
  let ask (w : Wired) (short : Option Code := none) : IO (Walked × Code) := do
    let walked ← w.walk s o.back
    let walked := homes.elim walked fun homes =>
      let lost := Std.HashSet.ofList (withoutFile homes walked)
      { walked with within := fun n => homes.inScope a.scope n && !lost.contains n, folder := a.scope.text }
    if let some code := short then return (walked.withGrades w code.writes, code)
    let code ← w.code root walked
    return (walked.judged w code.writes, code)
  let (walked, code) ← ask w
  -- A call that only a library leads to belongs to the second part, so it is there with --all.
  let first (x : Walked) := if o.all || o.json then x else x.alone
  let same := if overHttp s.name then w.chains (first walked) walked else []
  let r := walked.report w.config code o.all (chainLines same o.all o.back)
  let apart ← if o.back && s.point == "declaration" then apartOf w s (.ofList (walked.answer.nearest.map (·.1.name))) else pure []
  let r := { r with more := apart.map (fun (x, ns, whole) =>
    s!"Its `{(x.drop (s.name.length + 1)).copy}` is used apart from it too, by {ns.length} more{if whole then "" else " or others"}: {", ".intercalate (if o.all then ns else ns.take 3)}{if o.all || ns.length ≤ 3 then "" else ", …"} (`mitos ask {x} --back`)") ++ r.more }
  -- Nobody knows a file for these, as for code of a library. They are in no folder that somebody asks about, and the answer says so.
  let nowhere := homes.elim [] (withoutFile · walked)
  let r := if nowhere.isEmpty then r else { r with more := r.more ++ [s!"{many nowhere.length "name"} more {if nowhere.length == 1 then "has" else "have"} no file in this repository, such as {", ".intercalate (nowhere.take 3)} (--json)"] }
  let names := (walked.reached.filter fun s => walked.main.contains s.point || ["code", "declaration"].contains s.point)
  let r := if names.length ≤ longList then r else { r with shorter := shorterThan s.name o.back (names.find? fun t => t.name != s.name) (if o.within.isEmpty then (w.spans.find? (·.name == s.name)).map (·.file) else none) }
  let withApart (j : Lean.Json) := if nowhere.isEmpty then j else j.setObjVal! "without_file" (.arr (nowhere.map Lean.Json.str).toArray)
  let withApart (j : Lean.Json) := let j := withApart j; if apart.isEmpty then j else j.setObjVal! "parts" (.arr (apart.map fun (x, ns, whole) => .mkObj [("name", .str x), ("reached", .arr (ns.map Lean.Json.str).toArray), ("complete", .bool whole)]).toArray)
  if full.still.isNone || overHttp s.name || !full.meetsHttp o.back (.ofList (s.name :: walked.answer.nearest.map (·.1.name))) then return ← a.lacking [(s.point, s.name)] r (withApart (walked.json r (same := .arr (same.map (·.json)).toArray)))
  let (http, code) ← ask full (if o.all || o.json then none else some code)
  let same := full.chains (first http) walked
  -- A file that was not read counts as one that writes the name. So those of the callers that are shown are read, and then they have the grade that `--json` has.
  let same ← if same.isEmpty || o.all || o.json then pure same else do
    let links := (first http).callLinks same
    let more ← codeOf root full.spans (links.flatMap fun l => (Place.all l.at_).map (·.path))
    let grades := full.grades http.start links more.writes
    pure (full.chains { first http with grade := fun l => grades.getD l (http.grade l) } walked)
  let over := http.overHttp walked code o.all (same.flatMap fun c => [c.client, c.route])
  -- What is followed does not end there. Each client that a reader knows is a link or a doubt over HTTP.
  let r := { r with same := chainLines same o.all o.back (!o.back || same.any (·.handlers.contains s.name)), more := r.more ++ over, late := (http.doubtsOver walked).map ("  ? " ++ ·), over := (first http).openOver walked, ends := if over.isEmpty then r.ends else [], head := if walked.reached.isEmpty && !http.reached.isEmpty then r.head ++ " without HTTP" else r.head }
  a.lacking [(s.point, s.name)] r (withApart (walked.json r http (.arr (same.map (·.json)).toArray)))

/-- The languages that declare these names, by their text alone. Then no other reader has to start: no code of one language names a thing of another one. It is `none`
if that says nothing: a pattern, an operation, or a name that no declaration has. If several languages have the name, those of the folders after `--in` come first, and then `own`,
what `mitos.toml` says. The second list has the others, each with a file, and somebody has to say them. -/
def declaredIn (root : String) (own folders : List String) (names : List String) : IO (Option (List String × List (String × String))) := do
  let mut out : List String := []
  let mut all : List (String × String) := []
  let known ← if folders.isEmpty then pure [] else files root
  let inside := known.filter (inFolders folders)
  for n in names do
    let last := (n.splitOn "/").getLastD ""
    if n.contains '*' || n.contains ' ' || n.startsWith "/" || n.contains '/' && !last.contains '.' then return none
    let some files ← having root (Decl.wordOf n) ((spoken.filterMap (endingsOf.lookup ·.1)).flatten) | return none
    let files := files.filter (!aside ·)
    let read ← declsOf root files (Decl.wordOf n)
    unless read.unread.isEmpty do return none
    -- Not `meant`: a name of one language that is the asked one letter by letter must not hide the longer one of another language.
    let ds := read.decls.filter fun d => (Decl.readings [] n).any (·.fits d)
    let langs := (spoken.map (·.1)).filter fun r => ds.any fun d => codeFor r d.file
    if langs.isEmpty then return none
    let first := [langs.filter fun r => inside.any (codeFor r ·), langs.filter own.contains, langs].find? (!·.isEmpty)
    (out, all) := (out ++ first.getD langs, all ++ langs.filterMap fun r => (ds.find? (codeFor r ·.file)).map (r, ·.file))
  return some (out.eraseDups, (all.filter fun (r, _) => !out.contains r).foldl (fun m x => if m.any (·.1 == x.1) then m else m ++ [x]) [])

/-- The rows of an answer of `uses` for a program: each user, or each place as `file:line:text`. The second list says what can be missing. -/
def rowsFor (root form : String) (spans : List Span) (all : Bool) (name : String) (j : Lean.Json) : IO (List String × List String) := do
  let text (k : String) (j : Lean.Json) := (j.getObjValAs? String k).toOption.getD ""
  let arr (k : String) (j : Lean.Json) := ((j.getObjVal? k).toOption.bind (·.getArr?.toOption)).getD #[] |>.toList
  let missing := (j.getObjVal? "missing").toOption.getD .null
  let reasons (k : String) := (arr k missing).flatMap fun d => match (arr "reasons" d).filterMap (·.getStr?.toOption) with | [] => [text "says" d] | rs => rs
  let word := text "word" missing
  let uses := arr "uses" j
  let (wide, sure) := uses.partition fun u => text "grade" u == "wide" && !all
  let cutTo (xs : List String) := xs.take 5 ++ if xs.length > 5 then [s!"… and {xs.length - 5} more reasons"] else []
  let brief (w : String) := let l := (w.splitOn "\n").headD ""; if l.length > 200 then (l.take 200).copy ++ " …" else l
  let why := (if word == "none" then [] else [s!"{name}: uses can be missing: {if word == "resolved" then "the type checker lists what it resolves, and no more" else word}"] ++ cutTo ((reasons "opens" ++ reasons "unless").map brief)) ++
    if wide.isEmpty then [] else [s!"{name}: {many wide.length "use"} that only fit one of many are left out (--all)"]
  if form == "name" then return (unique (sure.map (text "name")), why)
  let places := unique ((sure ++ arr "itself" j).map fun u => (text "name" u, text "at" u))
  let split (at_ : String) : String × Nat := let ps := at_.splitOn ":"; (":".intercalate ps.dropLast, ((ps.getLastD "").toNat?).getD 0)
  let mut out := []
  let mut known : Std.HashMap String (Array String) := {}
  for (user, at_) in places do
    let (f, n) := split at_
    let ls ← match known[f]? with
      | some ls => pure ls
      | none => do
        let ls := ((← (IO.FS.readFile s!"{root}/{f}").toBaseIO).toOption.getD "").splitOn "\n" |>.toArray
        known := known.insert f ls
        pure ls
    -- Lean says that a declaration uses it, and one place. The other lines of that one with the word are of the same use.
    let more := if !f.endsWith ".lean" then [] else match spans.find? fun s => s.name == user && s.file == f with
      | some s => let bare := bareIn name user ls
        (List.range (s.last + 1 - s.first)).filterMap fun i => if usesAgain name bare f (ls.getD (s.first + i - 1) "") then some (s.first + i) else none
      | none => []
    for n in (if more.contains n || more.isEmpty then n :: more else more).eraseDups.mergeSort do out := out ++ [s!"{f}:{n}:{(ls.getD (n - 1) "")}"]
  return (unique out, why)

/-- A name as an answer writes it, `a.B  a.go:3-9` or `code a.B`, and a line, `a.go:12`, which means the declaration around it. Any other name stays as it is. -/
def named (root n : String) : IO String := do
  let n := if (n.splitOn "  ").length > 1 then ((n.trimAscii.copy.splitOn "  ").headD n) else n
  if let [kind, x] := n.splitOn " " then if ["code", "declaration", "operation"].contains kind then return s!"{kind}:{x}"
  let some (f, a, b) := hitOf n | return n
  let f := (← (fromRoot root f).toBaseIO).toOption.getD f
  unless a == b && showers.any (·.reads f) && (← System.FilePath.pathExists s!"{root}/{f}") do return n
  match Decl.around (← declsOf root [f]).decls a with
  -- With its file, since another one can have the same name.
  | some d => return if d.kind == .named then s!"{f}:{d.name}" else n
  | none => return n

/-- Whether a walk from here comes to something that two languages have in common: an operation, a topic, or a place where one of these can be and nobody knows which. Code of Go,
C and Lean can call each other, and TypeScript meets them only there. So a walk that comes to none of these needs no facts of the other side. -/
def crosses (w : Wired) (start : Mitos.State) (back : Bool) : IO Bool := do
  let code (point : String) : Bool := ["code", "declaration", library].any fun k => point == k || point.startsWith (k ++ " at ")
  let inside := Std.HashSet.ofList ((w.config.wires.filter fun x => code x.source && code x.target).map (·.rel))
  let a ← w.walk start back
  -- A link of `mitos.toml` can go anywhere.
  let ends := Std.HashSet.ofList (w.config.links.flatMap fun l => [l.src, l.dst])
  return !code start.point || ends.contains start.name || a.hops.any (fun h => ends.contains h.before.name || ends.contains h.after.name) || a.hops.any (fun h => !code h.before.point || !code h.after.point) || a.answer.holes.any (!inside.contains ·.rel)

/-- Whether only a reader gives a name like this: `Run.func1`, `default`. -/
def madeUp (x : String) : Bool := x == "" || ["default", "constructor", "init"].contains x || (x.dropPrefix? "func").any (·.all Char.isDigit) || !x.all fun c => c.isAlphanum || c == '_' || c == '$'

/-- A name that stands in the code, if the code has it. A pattern, an operation, a route and a function without a name have another text there, or none. -/
def spelled (n : String) : Bool :=
  let x := word (withDots (tidy n))
  !n.contains '*' && !n.contains ' ' && !n.startsWith "operation:" && (!n.contains '/' || (n.splitOn "/").getLast!.contains '.') && !madeUp x

#guard ["func1", "default", ""].all madeUp && !["function", "Run"].any madeUp

/-- `mitos uses` is `mitos ask --back --direct`. -/
partial def askNamed (command : String) (args : List String) : IO UInt32 := do
  let uses := command == "uses"
  let o ← options command args { back := uses, direct := uses } (also := if uses then ["--back", "--direct", "--to"] else [])
  if o.names.isEmpty then throw (.userError s!"{command} takes a name")
  noEmpty command (o.names ++ o.to.toList)
  let root ← root
  let o := { o with names := ← o.names.mapM (named root), to := ← o.to.mapM (named root) }
  if o.to.isSome && (o.direct || !o.within.isEmpty) then throw (.userError "--to asks about each way, so --direct and --in do not go with it")
  if o.signature && !o.direct then throw (.userError "--signature belongs to `mitos uses`, or to --direct")
  let folders := (← o.within.mapM (fromRoot root)).eraseDups
  let found ← (unique ((o.names ++ o.to.toList).map fun n => word (withDots (tidy ((n.splitOn ":").getLastD ""))))).mapM fun x => return (x, ← IO.asTask (having root x []) .dedicated)
  let took ← tookAt root o.use fun f => folders.any fun d => (⟨d, false⟩ : Area).hasFile f
  let names := o.names ++ o.to.toList
  -- To read names costs little, and to solve the values costs the most. The names have the tests too.
  let named ← IO.mkRef (none : Option Wired)
  let declared (n : String) : IO Bool := do
    let w ← match ← named.get with
      | some w => pure w
      | none => do let w ← wired root ((took.map (·.all)).elim o.use (·.uses)) (direct := true) (names := true); named.set (some w); pure w
    return !(w.look n).isEmpty || !(w.hidden n).isEmpty || !w.failed.isEmpty
  -- With several names, one that is not there takes no answer away from the others.
  if o.lang.isEmpty && names.length == 1 + o.to.toList.length then for n in names do
    if !spelled n then continue
    let some t := found.lookup (word (withDots (tidy ((n.splitOn ":").getLastD "")))) | continue
    if (← IO.ofExcept (← IO.wait t)) != some [] then continue
    if ← declared n then continue
    let some w ← named.get | continue
    if w.files.any fun f => (f.splitOn (word n)).length > 1 then continue
    throw (.userError (← nothing w root n [] (unique (w.files.filterMap w.reading.why)) []))
  let asked ← readersOf o.lang
  let names := o.names ++ o.to.toList
  -- Only the values say who sends an operation: no source names one.
  let calls := o.direct && !names.any (·.startsWith "operation:")
  let home ← IO.mkRef (none : Option Asker)
  let wide (only : List String) := do wired root (took.elim o.use (·.uses)) (direct := o.direct && o.back) (names := calls) (only := only) (home := ← home.get)
  let guessed ← if !asked.isEmpty || !uses || o.direct != calls then pure none else do
    let text ← if ← System.FilePath.pathExists s!"{root}/mitos.toml" then IO.FS.readFile s!"{root}/mitos.toml" else pure ""
    let own ← Config.load "mitos.toml" text (took.elim o.use (·.uses))
    if own.extensions.isEmpty then declaredIn root (if took.isSome then [] else own.readers) folders names else pure none
  let here ← if o.direct then pure [] else files root
  -- A walk needs the languages that can call each other, and the other ones only if it comes to what they share.
  -- With files of one language only there is no other side, so nobody has to look for the names: that starts the compiler of TypeScript once for each of them.
  let side ← if o.direct || !asked.isEmpty || !folders.isEmpty || (spoken.filter fun (r, _, _) => reads here r).length ≤ 1 then pure none else do
    let text ← if ← System.FilePath.pathExists s!"{root}/mitos.toml" then IO.FS.readFile s!"{root}/mitos.toml" else pure ""
    let use := took.elim o.use (·.uses)
    let own ← Config.load "mitos.toml" text use
    if !own.extensions.isEmpty then pure none else do
      let some (langs, []) := ← declaredIn root own.readers [] names | pure none
      -- `mitos.toml` names some languages, and the name can be one of another one.
      let use := use ++ ((spoken.filter fun (r, _, _) => langs.contains r && !own.readers.contains r).map (·.2.2)).eraseDups
      let all := (← Config.load "mitos.toml" text use).readers.filter (reads (← files root) ·)
      let (ts, rest) := all.partition (· == "ts")
      let side := if langs.all ts.contains then ts else if langs.all rest.contains then rest else []
      if side.isEmpty || side.length == all.length then pure none else do
        let away := (spoken.filter fun (r, _, _) => all.contains r && !side.contains r).map (·.2.1)
        let began ← IO.monoMsNow
        let w ← wired root use (only := side) (others := true)
        -- The other side is asked too if the walk comes to it. It can be much larger than this one, such as the pages beside a server.
        -- The tests say here how many milliseconds more.
        let more := ((← IO.getEnv "MITOS_OTHER_SIDE_MS").bind (·.toNat?)).getD 60000
        let took := (← IO.monoMsNow) - began
        home.set (some { readers := side, limit := if more == 0 then 0 else took + more })
        let found := names.map w.look
        let from_ := if o.to.isSome then found.take 1 else found
        if !w.failed.isEmpty || found.any (·.isEmpty) || (← from_.flatten.anyM (crosses w · o.back)) then pure none else pure (some (side, w, away))
  let first ← match side with | some (_, w, _) => pure w | none => wide ((guessed.map (·.1)).getD asked)
  -- An operation has users in each language, and a name that is not found can be one of a language that was not read.
  let sure := guessed.any fun _ => names.all fun n => let all := first.look n; !all.isEmpty && all.all fun s => ["code", "declaration"].contains s.point
  let only := if let some (side, _, _) := side then side else if sure then (guessed.map (·.1)).getD [] else asked
  let w ← if guessed.isNone || sure then pure first else wide asked
  let others := (guessed.map (·.2)).getD []
  let took := if only.isEmpty then took else none
  -- A name that is not there can be one of a language that was not read. One with a `*` stands for names of each.
  let more := took.any fun t => !t.rest.isEmpty && (o.names ++ o.to.toList).any fun n => n.contains '*' || (w.look n).isEmpty
  -- Else it can still have the same name, or use it. Then the line on stderr says so, and nobody waits.
  let seen ← match took with
    | some t => if more || t.rest.isEmpty then pure (some []) else
        (unique ((o.names ++ o.to.toList).map word)).mapM (m := OptionT IO) (fun x => do return (x, ← OptionT.mk (having root x t.ends))) |>.run
    | none => pure (some [])
  let more := more || seen.isNone
  let took := if more then took.map (·.all) else took
  let use := took.elim o.use (·.uses)
  let w ← if more then wired root use (direct := o.direct && o.back) (names := calls) else pure w
  -- What a test uses is a fair question too, and only then its facts are needed.
  -- `mitos.toml` names some languages, and the name can be one of another one. To read that costs less than to ask again.
  let lost := (o.names ++ o.to.toList).filter fun n => !n.contains '*' && (w.look n).isEmpty && (w.hidden n).isEmpty
  let unread ← if took.isSome || !o.use.isEmpty || !o.lang.isEmpty || lost.isEmpty || !w.failed.isEmpty then pure [] else spoken.filterM fun (r, _, _) => do
    if w.config.readers.contains r || !reads w.files r then return false
    lost.anyM fun n => do match ← (match found.lookup (word (withDots (tidy ((n.splitOn ":").getLastD "")))) with | some t => do IO.ofExcept (← IO.wait t) | none => pure none) with
      | some fs => return fs.any (codeFor r ·)
      | none => return false
  let use := use ++ unread.map (·.2.2) |>.eraseDups
  let only := if unread.isEmpty then only else []
  let w ← if unread.isEmpty then pure w else wired root use (direct := o.direct && o.back) (names := calls)
  let inTests ← if o.direct && o.back then pure false else (o.names ++ o.to.toList).anyM fun n => do
    if n.contains '*' || !(w.look n).isEmpty then return false
    if spelled n then declared n else return true
  let w ← if inTests then wired root use (direct := true) (names := calls) (only := only) else pure w
  if let some t := took then IO.eprintln s!"mitos: {t.said w (seen.getD [])}"
  else unless w.lost.isEmpty do IO.eprintln s!"mitos: Not read: {reasons (w.lost.map (·.2))}"
  -- The word is in code of a language that was not read. No use is missing for that, and the name can be another one that was meant. A word without a declaration says so
  -- only if nobody uses what was found, and the question was one word.
  let elsewhere (nobody : Bool) : IO Unit := do
    unless sure && !o.json do return
    let asked := unique (names.map fun n => word (withDots (tidy ((n.splitOn ":").getLastD ""))))
    let mut said := []
    for (r, language, _) in spoken do
      -- Of a function of C the answer speaks itself too.
      if only.contains r || only.contains "c" || !reads w.files r && !others.any (·.1 == r) then continue
      let says (f : String) (what : String) (more : Nat) := s!"{language} {what} too, in {f}{if more == 0 then "" else s!" and {more} more"} (--lang {langOf language})"
      if let some (_, f) := others.find? (·.1 == r) then said := said ++ [says f s!"declares {", ".intercalate asked}" 0]; continue
      -- Of these the answer speaks itself (`Asking.seam`).
      if r == "c" || !nobody then continue
      for x in asked.filter names.contains do
        let fs := ((← match found.lookup x with | some t => do IO.ofExcept (← IO.wait t) | none => pure none).getD []).filter fun f => codeFor r f && !aside f
        let fs ← fs.filterM fun f => return (← textOf s!"{root}/{f}").any fun t => !isXml f t && writes f t x
        if let f :: more := fs then said := said ++ [says f s!"has the word {x}" more.length]
    unless said.isEmpty do IO.eprintln s!"mitos: not in this answer: {"; ".intercalate said}"
  let folders := folders.map fun f => { at_ := f, isFile := w.files.contains f : Area }
  for f in folders do unless w.files.any f.hasFile do throw (.userError s!"no file of this repository is in {f.at_}")
  let scope := Scope.of folders
  let away := (side.map (·.2.2)).getD []
  let asking : Asking := { o, w, root, scope, homes := w.homes root, unsaid := took.isSome, reading := w.reading, found, tests := o.direct && o.back || inTests, elsewhere := away, apart := !only.isEmpty, byValue := wired root use (direct := true) (names := false) (only := only) }
  -- A variable or a type is no step of a run, so a walk does not have it. Who uses it is what was asked for.
  if !uses && o.back && !o.direct && o.to.isNone && !took.any (!·.rest.isEmpty) then if let [n] := o.names then
    if (w.hidden n).isEmpty && (← asking.named n).1.isEmpty && (inside (w.part (withDots (tidy n))).2 w.spots).isEmpty then
      -- Only of a language that was read it is known that the name is no function.
      if let some (langs, _) ← declaredIn root w.config.readers (folders.map (·.at_)) [n] then if w.failed.isEmpty && langs.all w.config.readers.contains then
        IO.eprintln s!"mitos: {n} is no function, so nothing runs it. This is who uses it, as `mitos uses {n}`"
        return ← askNamed "uses" (args.filter (· != "--back"))
  -- What an answer always rests on is for `--all`. "missing" stays, and "wrong" if something is unsure.
  let short (r : Report) : Report := let r := if o.all then r else gathered r; let r := { r with groups := r.groups.map fun g => { g with lines := onceEach g.lines } }; if !uses || o.all then r else { r with basis := [], weak := r.weak.filter fun (w, _) => w.fits + w.wide > 0 }
  let mut (means, heads) := ([], [])
  for n in unique o.names do
    let (each, said) ← asking.spread n
    means := means ++ each
    heads := heads ++ said
  let names := unique means
  let plain := !o.json && !["name", "line"].contains o.form
  for h in heads do if plain then IO.println (h ++ "\n") else IO.eprintln s!"mitos: {h}"
  let isEmpty (j : Lean.Json) := ((j.getObjVal? "uses").toOption.bind (·.getArr?.toOption)).any (·.isEmpty)
  if let [name] := names then
    let (r, j) ← asking.answer name
    elsewhere (isEmpty j)
    if ["name", "line"].contains o.form then
      let (rows, why) ← rowsFor root o.form w.spans o.all name j
      for l in rows do IO.println l
      return ← sayOpen why
    IO.println (if o.json then (forPrograms w o.all j).pretty else (short r).text o.all)
    return 0
  -- With several names, one that is not there takes no answer away from the others.
  if ["name", "line"].contains o.form then
    let mut (rows, why, lost) := ([], [], false)
    for name in names do
      match ← (asking.answer name).toBaseIO with
      | .ok (_, j) => let (a, b) ← rowsFor root o.form w.spans o.all name j; (rows, why) := (rows ++ a, why ++ b)
      | .error e => (why, lost) := (why ++ [toString e], true)
    for l in unique rows do IO.println l
    let code ← sayOpen why
    return if lost then 1 else code
  elsewhere false
  let mut (reports, all, lost) := (#[], #[], false)
  for name in names do
    match ← (asking.answer name).toBaseIO with
    | .ok (r, j) => (reports, all) := (reports.push (.ok (short r)), all.push ((forPrograms w o.all j).setObjVal! "asked" name))
    | .error e => (reports, all, lost) := (reports.push (.error (toString e)), all.push (.mkObj [("asked", name), ("error", toString e)]), true)
  IO.println (if o.json then (Lean.Json.arr all).pretty else together reports.toList o.all)
  return if lost then 1 else 0

end Cli.Commands
