module

public import Cli.Repo
public import Lean.Data.Json
public import Mitos.Ledger

public section

/-!
# What a reader found, in the terms of the ledger
-/

namespace Cli
open Mitos

/-- The lines of a declaration, in the text with the hash `of` that the compiled file was made from. -/
structure Span where
  name : String
  file : String
  first : Nat
  last : Nat
  of : String
  deriving DecidableEq

/-- As Lake makes it: line ends do not count. The reader for Lean has the same. -/
def textHash (text : String) : String :=
  let h := mixHash 1723 (hash (text.replace "\r\n" "\n"))
  let digits := String.ofList (Nat.toDigits 16 h.toNat)
  "".pushn '0' (16 - digits.length) ++ digits

/-- Where something was seen. Line 0 is the whole file. -/
structure Place where
  path : String
  line : Nat := 0
  deriving DecidableEq, Hashable, Repr

def Place.text (p : Place) : String := if p.line == 0 then p.path else s!"{p.path}:{p.line}"

/-- Each place of a link: `a.go:3,8` is two. There is always one. -/
def Place.all (s : String) : List Place :=
  match s.splitOn ":" with
  | [f, n] => if (n.splitOn ",").length > 1 then (n.splitOn ",").map fun n => ⟨f, n.toNat?.getD 0⟩ else [⟨f, n.toNat?.getD 0⟩]
  | _ => [⟨s, 0⟩]

def Place.of (s : String) : Place := (Place.all s).headD ⟨s, 0⟩

#guard Place.all "a.go:3,8" == [⟨"a.go", 3⟩, ⟨"a.go", 8⟩] && Place.of "a.go:3,8" == ⟨"a.go", 3⟩ && Place.all "topic" == [⟨"topic", 0⟩]

def _root_.Mitos.Link.place (l : Link) : Place := .of l.at_

/-- Some of the names that a reader listed. A name has to pass each of these. -/
structure Group where
  /-- It starts with one of the folders of each list. -/
  under : List (List String) := []
  /-- The files that they come from, or none for every file. -/
  files : Option (Std.HashSet String) := none
  /-- It has the registered names of these files. -/
  registered : Bool := false
  /-- It has these names. -/
  names : Option (Std.HashSet String) := none
  /-- It has the names that end with one of these words. With none of the three, it has every name of these files. -/
  words : Option (Std.HashSet String) := none
  /-- The words are compared by their `spelling`. -/
  loosely : Bool := false
  /-- It has only names of the language that the reader reads: what another reader lists and this one does not is no such name. -/
  own : Bool := false

/-- A name without what a generator of code changes in it: `ListAPIKeys`, `listApiKeys` and `list_api_keys` are one. -/
def spelling (name : String) : String := String.ofList ((name.toList.filter fun c => c != '_' && c != '$').map Char.toLower)

#guard ["ListAPIKeys", "listApiKeys", "list_api_keys", "listApiKeys$"].all (spelling · == "listapikeys")

/-- No program has code of two of these files, such as two files of tests that a runner gives a program each. -/
structure Alone where
  /-- As in `Program`. -/
  rels : List String
  files : Std.HashSet String

/-- No program has code of the package `name` and of one of `without`. A package is what is in front of the names in it. -/
structure Program where
  name : String
  /-- Links of these relations never lead from one program to another. -/
  rels : List String
  without : Std.HashSet String

/-- What a reader printed, in the terms of the ledger. -/
structure Found where
  parts : List Part := []
  /-- The calls that an extension asked for, as the reader printed them. -/
  calls : List Lean.Json := []
  /-- The functions of which a call can be missing, each with the reason. -/
  lostCalls : List (String × String) := []
  /-- Each name that the reader has read, by a relation that has such names at its `from` end. -/
  names : List (String × String) := []
  spans : List Span := []
  /-- The file that has each name. -/
  homes : Std.HashMap String String := {}
  /-- The other files of a name that was listed with more than one. -/
  also : Std.HashMap String (List String) := {}
  /-- What a reader says of a name. An answer about who uses it has this line, if it is complete. -/
  notes : Std.HashMap String String := {}
  /-- Names that only something general leads to, and what that is. -/
  apart : Std.HashMap String String := {}
  /-- For the reason of a hole, the sentence that has to be true so that no link is missing there. It only changes how an answer says it. -/
  sentences : Std.HashMap String String := {}
  /-- The same for a question about who uses a thing directly. -/
  directSentences : Std.HashMap String String := {}
  /-- The reasons, each with its sentence, of holes that only stand where a name can be used and nobody resolved it. A walk that meets no other hole says what was resolved. -/
  aside : Std.HashMap String String := {}
  /-- What resolved all that is here, if an answer about who uses a name can say no more than that. -/
  resolves : Option String := none
  /-- Names that a source can use without writing them. -/
  registered : Std.HashSet String := {}
  groups : Std.HashMap String Group := {}
  /-- The names that each of the other readers lists and this one does not. -/
  strangers : Std.HashSet String := {}
  /-- Files that were read whole, also if no link comes from them. What is not known of one is a hole. -/
  files : List String := []
  programs : List Program := []
  /-- Files that run alone. No program has code of two of them. -/
  alone : List Alone := []
  /-- Why it read nothing at all. -/
  failed : Option String := none

/-- The end of a name, as a source writes it. -/
def lastPart (name : String) : String := (((name.splitOn "/").getLastD "").splitOn ".").getLastD ""

/-- Whether a name is in a folder, or in one below it. -/
def inFolder (name folder : String) : Bool :=
  (name.dropPrefix? folder).any fun rest => rest.startsWith "." || rest.startsWith "/"

#guard inFolder "api/client.Client.Get" "api/client"
#guard inFolder "api/client/proto.Get" "api/client"
#guard !inFolder "api/clients.Get" "api/client"

/-- Each once, in the order of the first. -/
def unique {α : Type} [BEq α] [Hashable α] (xs : List α) : List α :=
  (xs.foldl (init := ((∅ : Std.HashSet α), #[])) fun (seen, out) x =>
    if seen.contains x then (seen, out) else (seen.insert x, out.push x)).2.toList

/-- Each file that a name was listed with. -/
def Found.homesOf (f : Found) (n : String) : List String := (f.homes[n]?).toList ++ f.also.getD n []

/-- A name whose file nobody listed could be in any file, and be registered. It has the word that a text needs, or not. -/
def Found.inside (f : Found) (group : String) (n : Name) : Bool :=
  match f.groups[group]? with
  | none => true
  | some g => let homes := f.homesOf n
    !(g.own && f.strangers.contains n) && g.under.all (·.any (inFolder n)) && (homes.isEmpty || homes.any fun h => g.files.all (·.contains h)) &&
      (g.words.isNone && !g.registered && g.names.isNone || g.registered && (homes.isEmpty || f.registered.contains n) ||
        g.names.any (fun ns => homes.isEmpty || ns.contains n) || g.words.any (·.contains (if g.loosely then spelling (lastPart n) else lastPart n)))

/-- **A place of one language hides nothing of another one.** A group that has only names of its own language does not have a name that this reader does not list and another one
does. So `x.check()` in TypeScript is no place where a `check` of Go can be used. Over HTTP or gRPC it can, and those groups have operations. -/
theorem Found.inside_own {f : Found} {k : String} {g : Group} {n : Name} (hg : f.groups[k]? = some g) (ho : g.own = true) (hn : f.strangers.contains n = true) : f.inside k n = false := by
  simp only [Found.inside, hg, ho, hn, Bool.and_self, Bool.not_true, Bool.false_and]

/-- info: 'Cli.Found.inside_own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Found.inside_own

/-- Each reader gets to know what only other ones list. -/
def apartFrom (fs : List Found) : List Found :=
  if fs.length < 2 then fs else
  let all := fs.map fun f => (f, f.names.map (·.2))
  all.map fun (f, own) =>
    let own := Std.HashSet.ofList own
    { f with strangers := .ofList ((all.flatMap (·.2)).filter (!own.contains ·)) }

private def two_ := apartFrom [{ names := [("uses", "web/c.f"), ("uses", "both")], groups := .ofList [("ts", { own := true }), ("operations", {})] }, { names := [("uses", "shop.check"), ("uses", "both")] }]
#guard two_.map (fun f => ["web/c.f", "both", "shop.check", "nobody"].map (f.inside "ts")) == [[true, true, false, true], [true, true, true, true]]
#guard (two_.map (·.inside "operations" "shop.check")).all id

/-- A reader that fails has read nothing, and that opens each answer that needs it. -/
def Found.fail (what name : String) (rels : List String) (why : String) : Found :=
  let why := s!"the {what} {name} failed: {why}"
  { parts := [{ unit := name, read := rels, holes := rels.map fun rel => { rel, why } }], failed := some why }

/-- Whether the reader says something of this name. -/
def Found.knows (f : Found) (n : Name) : Bool := f.homes.contains n || f.names.any (·.2 == n) || f.spans.any (·.name == n) || f.parts.any (·.links.any fun l => l.src == n || l.dst == n)

/-- The HTTP operations. The name of one starts with its method, or with `*` if a server takes each. -/
def httpOperations : String × Group :=
  ("HTTP operations", { under := [["GET ", "HEAD ", "OPTIONS ", "POST ", "PUT ", "PATCH ", "DELETE ", "CONNECT ", "TRACE ", "QUERY ", "* "]] })

/-- A reader that fails where the code can send or serve HTTP requests, and nothing else that code of another language can see. An answer about gRPC does not need it. -/
def Found.failHttp (what name : String) (rels : List String) (why : String) : Found :=
  let why := s!"the {what} {name} failed: {why}"
  { parts := [{ unit := name, read := rels, holes := ["sends", "serves"].map fun rel => { rel, dst := .group httpOperations.1, why } }], groups := .ofList [httpOperations], failed := some why }

def Found.links (f : Found) : List Link := f.parts.flatMap (·.links)
def Found.holes (f : Found) : List Hole := f.parts.flatMap (·.holes)

end Cli
