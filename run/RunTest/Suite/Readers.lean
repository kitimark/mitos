module

public import MitosRun
public import Mitos.Core.Fact
public import Mitos.Core.Spec.Run
public import MitosRun.Tables
public import MitosRun.Git
public import MitosRun.View
public import MitosRun.Extract
public import MitosRun.Report
public import MitosRun.Cli

/-!
The pure readers of `MitosRun`, at run time. Each refusal class of each reader has a line.
-/

public section

namespace RunTest.Suite.Readers

open MitosRun Mitos
open Lean (Json)

def isErr {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

def isOk {α : Type} : Except String α → Bool
  | .ok _ => true
  | .error _ => false

def errIs {α : Type} : Except String α → String → Bool
  | .error e, m => e == m
  | .ok _, _ => false

def okEq {α : Type} [BEq α] : Except String α → α → Bool
  | .ok x, a => x == a
  | .error _, _ => false

def oid1 : String := "0123456789abcdef0123456789abcdef01234567"
def tk (n : Nat) (s : String) : String := String.ofList (s.toList.take n)
def dp (n : Nat) (s : String) : String := String.ofList (s.toList.drop n)
def dr (n : Nat) (s : String) : String := String.ofList (s.toList.take (s.length - n))
def oid2 : String := "89abcdef0123456789abcdef0123456789abcdef"

def entry (mode ty oid path : String) : String := s!"{mode} {ty} {oid}\t{path}\x00"

def treeEntry (mode : Mode) (oid path : String) : TreeEntry := ⟨mode, oid, path⟩

/-! ### Names, ids, URLs and licences -/

def validators : List (String × Bool) :=
  [ ("validName: a plain name", validName "argo-cd" && validName "a_b" && validName "Z9"),
    ("validName refuses the empty name", !validName ""),
    ("validName refuses `.` and `..`", !validName "." && !validName ".."),
    ("validName refuses a slash", !validName "a/b"),
    ("validName refuses a leading dash", !validName "-x"),
    ("validName refuses a space", !validName "a b"),
    ("validName refuses a control character", !validName "a\x01b" && !validName "a\nb"),
    ("validName refuses a NUL", !validName "a\x00b"),
    ("validName refuses 65 characters", !validName (String.ofList (List.replicate 65 'a'))),
    ("validName accepts 64 characters", validName (String.ofList (List.replicate 64 'a'))),
    ("validName refuses a non-ASCII letter", !validName "é" && !validName "aé"),
    ("validOid: 40 lowercase hex digits", validOid oid1),
    ("validOid refuses 39 digits", !validOid (tk 39 oid1)),
    ("validOid refuses 41 digits", !validOid (oid1 ++ "a")),
    ("validOid refuses upper case", !validOid oid1.toUpper),
    ("validOid refuses a g", !validOid ("g" ++ dp 1 oid1)),
    ("validOid refuses a branch name", !validOid "main" && !validOid "v1.2.3"),
    ("validUrl: https", validUrl "https://github.com/spf13/cobra"),
    ("validUrl: an absolute file URL", validUrl "file:///tmp/x/web"),
    ("validUrl refuses http", !validUrl "http://github.com/x"),
    ("validUrl refuses ssh", !validUrl "ssh://git@github.com/x"),
    ("validUrl refuses ext::", !validUrl "ext::sh -c id"),
    ("validUrl refuses an option", !validUrl "-uhttps://x" && !validUrl "--upload-pack=x"),
    ("validUrl refuses a space", !validUrl "https://github.com/a b"),
    ("validUrl refuses a newline", !validUrl "https://github.com/a\nb"),
    ("validUrl refuses a relative file URL", !validUrl "file://relative/x"),
    ("validUrl refuses 2049 characters",
      !validUrl ("https://" ++ String.ofList (List.replicate 2041 'a'))),
    ("validLicence: SPDX ids", validLicence "Apache-2.0" && validLicence "BSD-3-Clause" &&
      validLicence "MIT"),
    ("validLicence refuses a space, the empty id and a leading dash",
      !validLicence "MIT OR X" && !validLicence "" && !validLicence "-MIT") ]

/-! ### Table rows -/

def reposText (rows : List String) : String := reposHeader ++ "\n" ++ String.join (rows.map (· ++ "\n"))

def goodRow (name : String) (url : String := s!"https://example.com/{name}") : String :=
  s!"{name}\t{url}\t{oid1}\tMIT"

def tables : List (String × Bool) :=
  [ ("readRepos reads a table", okEq (readRepos (reposText [goodRow "a", goodRow "b"]))
      [⟨"a", "https://example.com/a", oid1, "MIT"⟩, ⟨"b", "https://example.com/b", oid1, "MIT"⟩]),
    ("readRepos refuses a missing final newline",
      isErr (readRepos (reposHeader ++ "\n" ++ goodRow "a"))),
    ("readRepos refuses another header", isErr (readRepos ("# x\n" ++ goodRow "a" ++ "\n"))),
    ("readRepos refuses a row of three cells",
      isErr (readRepos (reposText [s!"a\thttps://example.com/a\t{oid1}"]))),
    ("readRepos refuses a name twice", isErr (readRepos (reposText [goodRow "a", goodRow "a" "https://example.com/z"]))),
    ("readRepos refuses a URL twice",
      isErr (readRepos (reposText [goodRow "a", goodRow "b" "https://example.com/a"]))),
    ("readRepos refuses a row twice", isErr (readRepos (reposText [goodRow "a", goodRow "a"]))),
    ("readRepos refuses a short commit",
      isErr (readRepos (reposText [s!"a\thttps://example.com/a\t{tk 39 oid1}\tMIT"]))),
    ("readRepos refuses a name that leaves the clones folder",
      isErr (readRepos (reposText [goodRow "../x"])) && isErr (readRepos (reposText [goodRow ".."]))),
    ("readRepos refuses an ssh URL",
      isErr (readRepos (reposText [s!"a\tssh://git@x/a\t{oid1}\tMIT"]))),
    ("readRepos reads the empty table", okEq (readRepos (reposHeader ++ "\n")) ([] : List Repo)),
    ("readPins reads a row",
      okEq (readPins (pinsHeader ++ "\ncase1\tgo.mod\thttps://example.com/a\t" ++ oid1 ++ "\tMIT\n")) [⟨"case1", "go.mod", "https://example.com/a", oid1, "MIT"⟩]),
    ("readPins refuses a path that is empty",
      isErr (readPins (pinsHeader ++ "\ncase1\t\thttps://example.com/a\t" ++ oid1 ++ "\tMIT\n"))),
    ("readPins refuses a case that is not a name",
      isErr (readPins (pinsHeader ++ "\n../x\tgo.mod\thttps://example.com/a\t" ++ oid1 ++ "\tMIT\n"))),
    ("readFetchedPins reads a row as a pin, its repository column the case",
      okEq (readFetchedPins (fetchedPinsHeader ++ "\ncobra\thttps://example.com/a\t" ++ oid1 ++ "\tgo.mod\t" ++ oid2 ++ "\tMIT\n"))
        [(⟨"cobra", "go.mod", "https://example.com/a", oid1, "MIT"⟩, oid2)]),
    ("readFetchedPins refuses a blob that is no object id",
      ["b0", "-", ""].all fun b =>
        isErr (readFetchedPins (fetchedPinsHeader ++ "\ncobra\thttps://example.com/a\t" ++ oid1 ++ "\tgo.mod\t" ++ b ++ "\tMIT\n"))),
    ("readFetchedPins refuses a case that is not a name",
      isErr (readFetchedPins (fetchedPinsHeader ++ "\n../x\thttps://example.com/a\t" ++ oid1 ++ "\tgo.mod\t" ++ oid2 ++ "\tMIT\n"))),
    ("readFetchedPins refuses a corpus's pins.tsv",
      isErr (readFetchedPins (pinsHeader ++ "\ncase1\tgo.mod\thttps://example.com/a\t" ++ oid1 ++ "\tMIT\n"))),
    ("readPairs reads two names",
      okEq (readPairs (pairsHeader ++ "\nweb\tsdk\n")) [("web", "sdk")]),
    ("readPairs refuses a row twice", isErr (readPairs (pairsHeader ++ "\nweb\tsdk\nweb\tsdk\n"))),
    ("readPairs refuses a name that is not a name", isErr (readPairs (pairsHeader ++ "\nweb\t../x\n"))),
    ("readPairs refuses three cells", isErr (readPairs (pairsHeader ++ "\nweb\tsdk\tx\n"))),
    ("joinPin: the same URL, commit and licence",
      okEq (joinPin [⟨"a", "https://example.com/a", oid1, "MIT"⟩]
        ⟨"c", "go.mod", "https://example.com/a", oid1, "MIT"⟩)
        ⟨"c", ⟨"a", "https://example.com/a", oid1, "MIT"⟩, "go.mod"⟩),
    ("joinPin refuses another commit",
      isErr (joinPin [⟨"a", "https://example.com/a", oid1, "MIT"⟩]
        ⟨"c", "go.mod", "https://example.com/a", oid2, "MIT"⟩)),
    ("joinPin refuses another licence",
      isErr (joinPin [⟨"a", "https://example.com/a", oid1, "MIT"⟩]
        ⟨"c", "go.mod", "https://example.com/a", oid1, "ISC"⟩)),
    ("joinPin refuses a URL no row has",
      isErr (joinPin [⟨"a", "https://example.com/a", oid1, "MIT"⟩]
        ⟨"c", "go.mod", "https://example.com/b", oid1, "MIT"⟩)) ]

/-! ### Tree lines -/

def trees : List (String × Bool) :=
  [ ("parseTree reads a file, an executable, a link and a submodule",
      okEq (parseTree (entry "100644" "blob" oid1 "a.go" ++ entry "100755" "blob" oid2 "b.sh" ++
          entry "120000" "blob" oid1 "c" ++ entry "160000" "commit" oid2 "d"))
        [treeEntry .file oid1 "a.go", treeEntry .exec oid2 "b.sh", treeEntry .link oid1 "c",
          treeEntry .submodule oid2 "d"]),
    ("parseTree reads a path with a tab after the first",
      okEq (parseTree (entry "100644" "blob" oid1 "a\tb")) [treeEntry .file oid1 "a\tb"]),
    ("parseTree reads the empty tree", okEq (parseTree "") ([] : List TreeEntry)),
    ("parseTree refuses an upper-case object id",
      isErr (parseTree (entry "100644" "blob" oid1.toUpper "a"))),
    ("parseTree refuses a tree entry", isErr (parseTree (entry "040000" "tree" oid1 "d"))),
    ("parseTree refuses a blob whose type says commit",
      isErr (parseTree (entry "100644" "commit" oid1 "a"))),
    ("parseTree refuses a missing final NUL",
      isErr (parseTree "100644 blob 0123456789abcdef0123456789abcdef01234567\ta")),
    ("parseTree refuses an empty path", isErr (parseTree (entry "100644" "blob" oid1 ""))),
    ("parseTree refuses a path twice with the same id",
      errIs (parseTree (entry "100644" "blob" oid1 "a" ++ entry "100644" "blob" oid1 "a"))
        "a path is listed twice"),
    ("parseTree refuses a path twice with two ids",
      errIs (parseTree (entry "100644" "blob" oid1 "a" ++ entry "100644" "blob" oid2 "a"))
        "a path is listed twice"),
    ("parseTree refuses a path repeated after another path",
      errIs (parseTree (entry "100644" "blob" oid1 "a" ++ entry "100644" "blob" oid2 "b" ++
        entry "100755" "blob" oid2 "a")) "a path is listed twice"),
    ("parseTree accepts a path that is another's prefix",
      isOk (parseTree (entry "100644" "blob" oid1 "a" ++ entry "100644" "blob" oid2 "a/b"))) ]

/-! ### `extract select` -/

def selects : List (String × Bool) :=
  [ ("parseSelect reads the asked lines in order",
      okEq (parseSelect "P" ["a", "b", "c"] "a\tP\tsource\nc\tP\ttest\n")
        [("a", .source), ("c", .test)]),
    ("parseSelect reads each class but other",
      (MitosProtocol.PathClass.all.filter fun c => (parseSelect "P" ["a"] s!"a\tP\t{c.tag}\n").isOk) ==
        [.source, .test, .example, .generated, .vendoredSource, .fixture, .vendored, .testdata, .ignored]),
    ("parseSelect reads the empty answer", okEq (parseSelect "P" ["a"] "") ([] : List Pick)),
    ("parseSelect refuses a line for another plugin", isErr (parseSelect "P" ["a"] "a\tQ\tsource\n")),
    ("parseSelect refuses a role for a path the model does not read",
      isErr (parseSelect "P" ["a"] "a\tP\tother\n")),
    ("parseSelect refuses an unknown class", isErr (parseSelect "P" ["a"] "a\tP\tproduction\n")),
    ("parseSelect refuses a line without a class", isErr (parseSelect "P" ["a"] "a\tP\n")),
    ("parseSelect refuses a path not asked", isErr (parseSelect "P" ["a"] "b\tP\tsource\n")),
    ("parseSelect refuses a path twice",
      isErr (parseSelect "P" ["a"] "a\tP\tsource\na\tP\tsource\n")),
    ("parseSelect refuses a path in two classes",
      isErr (parseSelect "P" ["a"] "a\tP\tsource\na\tP\ttest\n")),
    ("parseSelect refuses a reordered answer",
      isErr (parseSelect "P" ["a", "b"] "b\tP\tsource\na\tP\tsource\n")),
    ("parseSelect refuses a missing final newline", isErr (parseSelect "P" ["a"] "a\tP\tsource")),
    ("parseSelect refuses a line without a tab", isErr (parseSelect "P" ["a"] "a\n")),
    ("askable refuses a tab and a newline", !askable "a\tb" && !askable "a\nb" && askable "a b") ]

/-! ### Marks -/

def scopes : List Scope := [.runtime, .dev, .test, .build]

def goMark (module : Nat) : Run.Mark := ⟨"go.module", [("module", ⟨module, 15⟩)]⟩
def reqMark (module : Nat) (len : Nat := 15) (version : Nat := module + 16) : Run.Mark :=
  ⟨"go.requirement", [("module", ⟨module, len⟩), ("version", ⟨version, 2⟩)]⟩

def allMarks : List Run.Mark :=
  [goMark 7, reqMark 7 13 21, ⟨"go.import", [("alias", ⟨9, 1⟩), ("package", ⟨2, 3⟩)]⟩, ⟨"none", []⟩]

def parseLine (s : String) : Except String Run.Mark := Json.parse s >>= parseMark

def line (extra : String := "") (start : String := "0") (name : String := "\"module\"") : String :=
  "{\"type\":\"go.module\",\"fields\":[{\"name\":" ++ name ++ ",\"start\":" ++ start ++
    ",\"len\":1" ++ extra ++ "}]" ++ extra ++ "}"

/-- Whether marks named `name` with spans of `n` pass `ResultCache.JsonExact`. -/
def jsonExact (name : String) (n : Nat) : Bool :=
  let ms : List Run.Mark := [⟨name, [(name, ⟨n, n⟩), (name, ⟨0, n⟩)]⟩, ⟨"", []⟩]
  !(ResultCache.marksText ms).contains '\n' && okEq (ResultCache.readMarks (ResultCache.marksText ms)) ms

/-- Every character, 256 to a name. -/
def allChars : List String :=
  (List.range 0x1100).map fun b => String.ofList ((List.range 256).filterMap fun i =>
    if h : (b * 256 + i).isValidChar then some (Char.ofNatAux _ h) else none)

def marks : List (String × Bool) :=
  [ ("the marks of a saved result are one line that reads back, for every character and large numbers",
      (allChars.map String.length).sum == 1112064 && allChars.all (jsonExact · 7) &&
        ["", "\\u0041", "\\\"", "a\\nb"].all (jsonExact · 7) &&
        (List.range 400).all fun k => jsonExact "t" (2 ^ k) && jsonExact "t" (10 ^ k)),
    ("parseMark reads back each mark that markJson prints, its fields in order",
      allMarks.all fun m => okEq (parseMark (markJson m)) m),
    ("markJson prints the lines of the worker (gate/MitosGate/Wire.lean, Mark.toJson)",
      (allMarks.map fun m => (markJson m).compress) ==
        [ "{\"fields\":[{\"len\":15,\"name\":\"module\",\"start\":7}],\"type\":\"go.module\"}",
          "{\"fields\":[{\"len\":13,\"name\":\"module\",\"start\":7},{\"len\":2,\"name\":\"version\",\"start\":21}],\"type\":\"go.requirement\"}",
          "{\"fields\":[{\"len\":1,\"name\":\"alias\",\"start\":9},{\"len\":3,\"name\":\"package\",\"start\":2}],\"type\":\"go.import\"}",
          "{\"fields\":[],\"type\":\"none\"}" ]),
    ("the scope table holds each constructor once",
      (scopes.map Scope.tag) == ["runtime", "dev", "test", "build"] &&
        scopes.all (fun s => Scope.ofTag s.tag == some s) && Scope.ofTag "prod" == none),
    ("parseMark reads a line", okEq (parseLine line) ⟨"go.module", [("module", ⟨0, 1⟩)]⟩),
    ("parseMark refuses a negative start", isErr (parseLine (line (start := "-1")))),
    ("parseMark refuses a fractional start", isErr (parseLine (line (start := "1.5")))),
    ("parseMark refuses a string start", isErr (parseLine (line (start := "\"0\"")))),
    ("parseMark refuses a field name that is not a string", isErr (parseLine (line (name := "1")))),
    ("parseMark refuses a missing type, a missing length and missing fields",
      ["{\"fields\":[]}", "{\"type\":\"x\"}", "{\"type\":\"x\",\"fields\":[{\"name\":\"a\",\"start\":0}]}",
        "{\"type\":\"x\",\"fields\":[{\"start\":0,\"len\":1}]}", "{\"type\":\"x\",\"fields\":{}}",
        "{\"type\":\"x\",\"fields\":null}"].all fun l => isErr (parseLine l)),
    ("parseMark refuses a mark of the old protocol", isErr (parseLine
      "{\"kind\":\"requires\",\"identKind\":\"x\",\"start\":0,\"len\":1,\"scope\":\"dev\"}")),
    ("parseMark ignores an extra key, in a mark and in a field",
      okEq (parseLine (line ",\"extra\":1")) ⟨"go.module", [("module", ⟨0, 1⟩)]⟩),
    ("parseMark refuses a line that is not an object", isErr (Json.parse "[1]" >>= parseMark)) ]

/-! ### `extract run` -/

def runLine (file status : String) (ms : List Run.Mark := []) : String :=
  (Json.mkObj [("file", Lean.toJson file), ("status", Lean.toJson status),
    ("marks", Json.arr (ms.map markJson).toArray)]).compress ++ "\n"

def m1 : Run.Mark := reqMark 7 3 11
def m2 : Run.Mark := ⟨"go.module", [("module", ⟨20, 3⟩)]⟩

def runs : List (String × Bool) :=
  [ ("parseRun reads one line per file, in order",
      (match parseRun ["f1", "f2"] (runLine "f1" "ok" [m1, m2] ++ runLine "f2" "timeout") with
        | .ok rans => rans.map (fun r => (r.file, r.status, r.marks.length)) ==
            [("f1", "ok", 2), ("f2", "timeout", 0)]
        | .error _ => false)),
    ("parseRun refuses a status other than ok with marks", isErr (parseRun ["f1"] (runLine "f1" "timeout" [m1]))),
    ("parseRun refuses a line for another file", isErr (parseRun ["f1"] (runLine "f2" "ok"))),
    ("parseRun refuses another order", isErr (parseRun ["f1", "f2"] (runLine "f2" "ok" ++ runLine "f1" "ok"))),
    ("parseRun refuses a missing line", isErr (parseRun ["f1", "f2"] (runLine "f1" "ok"))),
    ("parseRun refuses a missing final newline", isErr (parseRun ["f1"] (dr 1 (runLine "f1" "ok")))),
    ("parseRun refuses a line that is not JSON", isErr (parseRun ["f1"] "not json\n")) ]

/-! ### Marks the runner takes -/

def keyed (kind field : String) (fields : List String) : Shape :=
  { fields, key := some ⟨kind, [.field field]⟩ }

/-- The types of `m1` and `m2`, as the GoMod model declares them. -/
def goModule : List ObsType :=
  [{ name := "go.module", scope := .runtime, site := "module", shapes := [keyed "go-module" "module" ["module"]] },
   { name := "go.requirement", scope := .runtime, site := "module",
     shapes := [keyed "go-module" "module" ["module", "version"]] }]

/-- One type in the shape and scope that no plugin of acme has, for the readers alone. -/
def one (name : String := "x") (scope : Scope := .dev) (gap : Bool := false) : ObsType :=
  { name, scope, gap, site := "at", shapes := [if gap then { fields := ["at"] } else keyed "k" "at" ["at"]] }

def plugP : Plugin := ⟨"P", oid1 ++ tk 24 oid1, goModule⟩
def goEnv : List ObsType :=
  [{ name := "go.env-read", scope := .runtime, site := "key", shapes := [keyed "env" "key" ["key"]] }]
def plugEnv : Plugin := { plugP with name := "GoEnv", types := goEnv }

def nMarks (n : Nat) : List Run.Mark := (List.range n).map fun i => ⟨"x", [("at", ⟨i, 1⟩)]⟩

def marksProblems : List (String × Bool) :=
  let two : List ObsType := [{ one with shapes := [keyed "k" "at" ["at"], keyed "k" "at" ["by", "at"]] }]
  [ ("marksProblem: 10,000 marks pass", marksProblem [one] (nMarks 10000) == none),
    ("marksProblem: 10,001 marks are too many", marksProblem [one] (nMarks 10001) == some (.tooMany 10001)),
    ("marksProblem: a mark twice", marksProblem goModule [m1, m1] == some .repeated),
    ("marksProblem: an out-of-order pair", marksProblem goModule [m2, m1] == some .outOfOrder),
    ("marksProblem: one type twice at one start is one occurrence told twice, whatever else differs",
      marksProblem goModule [m1, reqMark 7 5 11] == some .repeated &&
        marksProblem goModule [m1, reqMark 7 3 12] == some .repeated &&
        marksProblem two [⟨"x", [("at", ⟨7, 3⟩)]⟩, ⟨"x", [("by", ⟨0, 1⟩), ("at", ⟨7, 3⟩)]⟩] == some .repeated),
    ("marksProblem: two types at one start pass, in either order",
      marksProblem goModule [m1, goMark 7] == none && marksProblem goModule [goMark 7, m1] == none),
    ("marksProblem: the site gives the order, and no other field does",
      marksProblem goModule [reqMark 7 3 90, reqMark 20 3 11] == none &&
        marksProblem two [⟨"x", [("by", ⟨9, 1⟩), ("at", ⟨2, 1⟩)]⟩, ⟨"x", [("by", ⟨0, 1⟩), ("at", ⟨5, 1⟩)]⟩] == none &&
        marksProblem two [⟨"x", [("by", ⟨0, 1⟩), ("at", ⟨5, 1⟩)]⟩, ⟨"x", [("by", ⟨9, 1⟩), ("at", ⟨2, 1⟩)]⟩] ==
          some .outOfOrder),
    ("marksProblem: no marks pass", marksProblem goModule [] == none && marksProblem [] [] == none),
    ("marksProblem: another type is undeclared, wherever it stands",
      ["go.import", "", "Go.module", "go.modul", "go.module "].all fun t =>
        marksProblem goModule [m1, { m2 with type := t }] == some (.undeclared t ["module"])),
    ("marksProblem: another field list is undeclared: missing, extra, twice, renamed, reordered or none",
      [["module"], ["module", "version", "x"], ["module", "module"], ["module", "Version"], ["version", "module"],
        []].all fun ns =>
          marksProblem goModule [⟨"go.requirement", ns.map (·, ⟨7, 3⟩)⟩, m2] ==
            some (.undeclared "go.requirement" ns)),
    ("marksProblem: one declared type is not enough",
      marksProblem (goModule.take 1) [m1] == some (.undeclared "go.requirement" ["module", "version"])),
    ("marksProblem: a model that declares nothing admits no mark",
      marksProblem [] [m1] == some (.undeclared "go.requirement" ["module", "version"])) ]

/-! ### `extract types` -/

def typeLine (t : ObsType) : String := (typeJson t).compress ++ "\n"

/-- The line of `goModule`'s second type, as the worker prints it, with two texts to replace. -/
def requirementLine (key : String := "key") (scope : String := "runtime") : String :=
  "{\"gap\":false,\"name\":\"go.requirement\",\"scope\":\"" ++ scope ++
    "\",\"shapes\":[{\"fields\":[\"module\",\"version\"],\"" ++ key ++
    "\":{\"kind\":\"go-module\",\"parts\":[{\"field\":\"module\"}]}}],\"site\":\"module\"}\n"

def declarations : List (String × Bool) :=
  let provides := String.join ((goModule.take 1).map typeLine)
  let lit : ObsType := { one with shapes := [{ fields := ["at"], key := some ⟨"k", [.lit "a/", .field "at"]⟩ }] }
  let refusedTypes (ts : List ObsType) :=
    errIs (parseTypes (String.join (ts.map typeLine))) "the declared types contradict each other"
  [ ("parseTypes reads each declared type, in order", okEq (parseTypes (provides ++ requirementLine)) goModule),
    ("parseTypes reads fixed text in a key, a gap and a shape without a key",
      [lit, one (gap := true), { one with shapes := [{ fields := ["at"] }] }].all fun t =>
        okEq (parseTypes (typeLine t)) [t]),
    ("parseTypes reads each scope", scopes.all fun s => okEq (parseTypes (typeLine (one (scope := s)))) [one (scope := s)]),
    ("parseTypes refuses an empty declaration", isErr (parseTypes "") && isErr (parseTypes "\n")),
    ("parseTypes refuses a missing final newline", isErr (parseTypes (dr 1 provides))),
    ("parseTypes refuses a blank line", isErr (parseTypes (provides ++ "\n"))),
    ("parseTypes refuses a misspelled key, which would read as a shape without one",
      errIs (parseTypes (requirementLine (key := "kye"))) "a line is not a declaration"),
    ("parseTypes refuses a mark and an unknown scope",
      isErr (parseTypes ((markJson m1).compress ++ "\n")) &&
        errIs (parseTypes (requirementLine (scope := "prod"))) "unknown scope"),
    ("parseTypes refuses types that fail TypesOk: a name twice, no shape, a field list or a field twice",
      refusedTypes [one, one (scope := .test)] && refusedTypes [{ one with shapes := [] }] &&
        refusedTypes [{ one with shapes := [keyed "k" "at" ["at"], { fields := ["at"] }] }] &&
        refusedTypes [{ one with shapes := [keyed "k" "at" ["at", "at"]] }]),
    ("parseTypes refuses types that fail TypesOk: a site or a key field outside the shape, a key without a field",
      refusedTypes [{ one with site := "by" }] && refusedTypes [{ one with shapes := [keyed "k" "by" ["at"]] }] &&
        refusedTypes [{ one with shapes := [{ fields := ["at"], key := some ⟨"k", [.lit "a"]⟩ }] }]),
    ("parseTypes refuses types that fail TypesOk: a gap with a key", refusedTypes [{ one with gap := true }]),
    ("typesStep refuses a refused call and an unexpected exit, naming the plugin",
      errIs (typesStep "P" (.refused "x")) "plugin P: extract types: x" &&
        errIs (typesStep "P" (.unexpected 139)) "plugin P: extract types: exited 139"),
    ("typesStep refuses types that fail TypesOk, naming the plugin",
      errIs (typesStep "P" (.ok (typeLine one ++ typeLine one) 0))
        "plugin P: extract types: the declared types contradict each other"),
    ("calledOfExit types: 1 is unexpected, as no file ran", calledOfExit .types 1 "o" "e" == .unexpected 1) ]

/-! ### Chunks -/

-- Delimiters cannot be escaped. One entry with an embedded NUL lies outside the
-- domain even though the same bytes may encode two legitimate entries.
example : ¬ MitosProtocol.PathList.Valid ["a\x00b"] := by
  simp [MitosProtocol.PathList.Valid]

def chunkChecks : List (String × Bool) :=
  [ ("chunks cuts at the budget",
      chunks 10 (fun (s : String) => s.length) ["aaaa", "bbbb", "cc", "d"] == [["aaaa", "bbbb", "cc"], ["d"]]),
    ("chunks keeps a path longer than the budget as a chunk of one",
      chunks 3 (fun (s : String) => s.length) ["aaaaaa", "b"] == [["aaaaaa"], ["b"]]),
    ("chunks of the empty list is empty", chunks 3 (fun (s : String) => s.length) [] == ([] : List (List String))),
    ("a list file is each path and its NUL, a space kept",
      listText ["go.mod", "a b/go.mod"] == "go.mod\x00a b/go.mod\x00" && listText [] == ""),
    ("a list keeps UTF-8 bytes, newlines and duplicate paths in order",
      (listText ["é a\n", "b", "é a\n"]).toUTF8 ==
        ByteArray.mk #[0xc3, 0xa9, 32, 97, 10, 0, 98, 0, 0xc3, 0xa9, 32, 97, 10, 0]),
    ("a chunk can reach exactly 32 MiB and the next byte starts a new chunk",
      chunks listBudget id [33554430, 2, 1] == [[33554430, 2], [1]]),
    ("a path costs its bytes and its NUL", listCost "go.mod" == 7 && listCost "é" == 3),
    ("the list budget is half the worker's 64 MiB input cap", listBudget * 2 == 64 * 1024 * 1024) ]

/-! ### Exit codes -/

def codes : List UInt32 := [0, 1, 2, 3, 124, 126, 127, 137, 139, 255]

def calls : List (String × Bool) :=
  [ ("calledOfExit select: 0 is ok, 2 is refused, every other code is unexpected",
      codes.map (fun c => calledOfExit .select c "o" "e") ==
        [.ok "o" 0, .unexpected 1, .refused "e", .unexpected 3, .unexpected 124, .unexpected 126,
          .unexpected 127, .unexpected 137, .unexpected 139, .unexpected 255]),
    ("calledOfExit run: 0 and 1 are ok, 2 is refused, every other code is unexpected",
      codes.map (fun c => calledOfExit .run c "o" "e") ==
        [.ok "o" 0, .ok "o" 1, .refused "e", .unexpected 3, .unexpected 124, .unexpected 126,
          .unexpected 127, .unexpected 137, .unexpected 139, .unexpected 255]) ]

def srcOf (repo : Repo) (path text work : String) : Source :=
  { repo, path, text, work, role := .source, blob := oid2 }

def webRepo : Repo := ⟨"web", "https://example.com/web", oid1, "MIT"⟩
def sdkRepo : Repo := ⟨"sdk", "https://example.com/sdk", oid2, "MIT"⟩

def webText : String := "module example.com/web\nrequire example.com/sdk v1\n"
def sdkText : String := "module example.com/sdk\n"

def webSrc : Source := srcOf webRepo "go.mod" webText "w0"
def sdkSrc : Source := srcOf sdkRepo "go.mod" sdkText "w1"

def webMarks : List Run.Mark := [goMark 7, reqMark 31]
def sdkMarks : List Run.Mark := [goMark 7]

def twoLines (code : UInt32) (s1 s2 : String) : Called :=
  .ok (runLine "w0" s1 (if s1 == "ok" then webMarks else []) ++ runLine "w1" s2 (if s2 == "ok" then sdkMarks else [])) code

def endsAre (ends : List End) : Except String (List Row) → Bool
  | .ok rows => rows.map (·.ends) == ends
  | .error _ => false

def badMark : Run.Mark := reqMark 900 3

def settles : List (String × Bool) :=
  [ ("settle: every line ok and exit 0 gives each file its marks",
      endsAre [.read webMarks, .read sdkMarks] (settle plugP [webSrc, sdkSrc] (twoLines 0 "ok" "ok"))),
    ("settle refuses exit 137 with every line ok", isErr (settle plugP [webSrc, sdkSrc] (twoLines 137 "ok" "ok"))),
    ("settle refuses exit 1 with every line ok", isErr (settle plugP [webSrc, sdkSrc] (twoLines 1 "ok" "ok"))),
    ("settle refuses exit 0 with a line not ok", isErr (settle plugP [webSrc, sdkSrc] (twoLines 0 "ok" "timeout"))),
    ("settle: exit 1 with a line not ok gives its row",
      endsAre [.read webMarks, .failed "timeout"] (settle plugP [webSrc, sdkSrc] (twoLines 1 "ok" "timeout"))),
    ("settle refuses a line for another file",
      isErr (settle plugP [webSrc, sdkSrc] (.ok (runLine "w0" "ok" webMarks ++ runLine "w9" "ok") 0))),
    ("settle refuses a refused call, naming the plugin",
      errIs (settle plugP [webSrc] (.refused "changed inputs")) "plugin P: extract run: changed inputs"),
    ("settle refuses an unexpected exit, naming the plugin and the code",
      errIs (settle plugP [webSrc] (.unexpected 137)) "plugin P: extract run: exited 137"),
    ("selectStep reads the asked paths", okEq (selectStep "P" ["a", "b"] (.ok "a\tP\ttest\n" 0))
      [("a", .test)]),
    ("selectStep refuses a refused call, naming the plugin",
      errIs (selectStep "P" ["a"] (.refused "x")) "plugin P: extract select: x"),
    ("selectStep refuses an unexpected exit",
      errIs (selectStep "P" ["a"] (.unexpected 139)) "plugin P: extract select: exited 139"),
    ("selectStep refuses a path not asked", isErr (selectStep "P" ["a"] (.ok "b\tP\tsource\n" 0))),
    ("judgeOne: a refused mark list ends the file",
      (judgeOne plugP webSrc { file := "w0", status := "ok", marks := [m2, m1] }).ends == .refused .outOfOrder),
    ("judgeOne: a mark with a span that is no text of the file refuses the whole file and is named",
      (judgeOne plugP webSrc { file := "w0", status := "ok", marks := webMarks ++ [badMark] }).ends ==
        .refused (.unread 2)),
    ("judgeOne: a status not ok ends the file",
      (judgeOne plugP webSrc { file := "w0", status := "timeout", marks := [] }).ends == .failed "timeout") ]

/-! ### The snapshot of a run -/

def item (src : Source) (ends : End) (plugin : String := "P") : Item := .ran { plugin, src, ends }

/-- The record of a path that no worker was given. -/
def left (plugin : Option String) (path : String) (outcome : Snapshot.Outcome) : Item :=
  .left { extractor := plugin, repo := "sdk", path, outcome }

def cannedGathered : Gathered :=
  { repos := [webRepo, sdkRepo].map fun r => ⟨r.name, r.url, r.commit, r.licence, 0⟩, plugins := [plugP],
    items := [item webSrc (.read webMarks), item sdkSrc (.read sdkMarks)] }

/-- The canned run with more files after its own. -/
def withItems (is : List Item) : Gathered := { cannedGathered with items := cannedGathered.items ++ is }

def viewOf (g : Gathered) : View := view g.snapshot

/-- The same valid Go input with no environment lookup can still time out.
Exercise the worker protocol and the finished run together. -/
def goEnvOutcomes : List (String × Bool) :=
  let src := srcOf webRepo "main.go" "package main\n" "w0"
  let observe := fun call =>
    match settle plugEnv [src] call with
    | .error why => ((Outcome.aborted why).exitCode, [])
    | .ok rows =>
      let s := { cannedGathered with plugins := [plugEnv], items := rows.map .ran }.snapshot
      ((Outcome.finished s).exitCode, s.files.map (·.outcome))
  [ ("GoEnv accepts a confirmed empty reply",
      observe (.ok (runLine "w0" "ok") 0) == (0, [.read .source oid2 []])),
    ("GoEnv preserves a timeout even with no marks",
      observe (.ok (runLine "w0" "timeout") 1) == (1, [.failed .source oid2 "timeout"])),
    ("GoEnv preserves refused marks",
      let read : Run.Mark := ⟨"go.env-read", [("key", ⟨0, 7⟩)]⟩
      observe (.ok (runLine "w0" "ok" [read, read]) 0) == (1, [.refused .source oid2 .repeated]) &&
        observe (.ok (runLine "w0" "ok" [read, m1]) 0) ==
          (1, [.refused .source oid2 (.undeclared "go.requirement" ["module", "version"])])),
    ("GoEnv aborts on a refusal, a missing reply, a wrong path or an inconsistent exit",
      [Called.refused "inputs changed", .ok "" 0, .ok (runLine "w1" "ok") 0,
        .ok (runLine "w0" "timeout") 0].all fun call => observe call == (2, [])) ]

/-- A text with a 2-byte `é` at bytes 1-2 and a 4-byte emoji at bytes 5-8, 10 bytes in all. -/
def mbText : String := "aé b😀c"

/-- Every span of `mbText` from each start to each end, one byte past its end included. -/
def mbSpans : List Span :=
  (List.range (mbText.utf8ByteSize + 2)).flatMap fun i =>
    (List.range (mbText.utf8ByteSize + 2 - i)).map fun l => ⟨i, l⟩

/-- Each span as the site, and each beside a site that reads. -/
def mbMarks : List Run.Mark :=
  [false, true].flatMap fun whole => mbSpans.map fun sp =>
    ⟨"x", if whole then [("at", ⟨0, 1⟩), ("by", sp)] else [("at", sp)]⟩

def reads : List (String × Bool) :=
  let types : List ObsType := [{ one with shapes := [keyed "k" "at" ["at"], keyed "k" "at" ["at", "by"]] }]
  [("spanText: the bytes of `é` read as `é`", spanText ⟨1, 2⟩ mbText == some "é"),
   ("spanText: the emoji and the next byte", spanText ⟨5, 5⟩ mbText == some "😀c"),
   ("spanText: a span that starts inside `é` is refused", spanText ⟨2, 2⟩ mbText == none),
   ("spanText: a span that ends inside the emoji is refused", spanText ⟨3, 3⟩ mbText == none),
   ("spanText: a span past the end is refused", spanText ⟨9, 2⟩ mbText == none),
   ("spanText: an empty span at the end reads as empty",
      spanText ⟨mbText.utf8ByteSize, 0⟩ mbText == some ""),
   ("spanText reads what Span.text reads, on every span of a multi-byte text",
      mbSpans.all fun sp => spanText sp mbText == (sp.text mbText.toList).map String.ofList),
   ("readFast reads what Run.Mark.read reads, on every span of a multi-byte text",
      mbMarks.all fun m => readFast m mbText == m.read mbText),
   ("problem: a field that does not read refuses its file, whether or not it is the site",
      let read := (mbSpans.filter fun sp => (spanText sp mbText).isSome).length
      let bad := mbMarks.filter fun m => problem types mbText [m] == some (.unread 0)
      read != 0 && read != mbSpans.length && bad.length == 2 * (mbSpans.length - read) &&
        mbMarks.all fun m => (problem types mbText [m]).isNone == (m.read mbText).isSome)]

/-- Three observations at one file: a gap, one that the rules neither read nor ask about, and one that
they ask about and have no provider for. -/
def accounted : List (String × Bool) :=
  let types := [one "go.module" .runtime true, one "go.other" .runtime, one "gha.uses" .build]
  let src := srcOf webRepo "f" "abc" "0"
  let at' (type : String) (i : Nat) : Run.Mark := ⟨type, [("at", ⟨i, 1⟩)]⟩
  let ms := [at' "go.module" 0, at' "go.other" 1, at' "gha.uses" 2]
  let g : Gathered := { cannedGathered with plugins := [{ plugP with types }], items := [item src (.read ms)] }
  let v := viewOf g
  let report := Report.of v []
  [("rules: a gap and a type that no rule reads are reported and are no subject, and ids stay",
      problem types "abc" ms == none && v.observations.map (·.id) == [0, 1, 2] &&
        v.observations.map (fun p => (p.gap, p.ident, p.scope)) ==
          [(true, none, .runtime), (false, some ⟨"k", "b"⟩, .runtime), (false, some ⟨"k", "c"⟩, .build)] &&
        v.edges.isEmpty && v.unresolved == [2]),
   ("a gap is counted and listed as incomplete coverage, and the run stays clean",
      let out := String.intercalate "\n" (providerLines v)
      clean g.snapshot && v.gaps.map (·.id) == [0] && (mdLines report).contains "gaps: 1" &&
        (mdLines report).contains "observations: 3" && out.contains "unsupported forms 1" &&
        out.contains s!"Unsupported go.module at web@{oid1}:f bytes 0+1" &&
        out.contains "Incomplete coverage"),
   ("an observation that no rule reads is counted and listed as incomplete coverage",
      let out := String.intercalate "\n" (providerLines v)
      v.unused.map (·.id) == [1] && (mdLines report).contains "unused: 1" &&
        out.contains "outside the rules 1" && out.contains s!"Outside the rules go.other at web@{oid1}:f bytes 1+1"),
   ("two repositories of types that no rule reads give no edge, and each view says what is missing",
      let npm := [{ one "npm.package" .runtime with shapes := [keyed "npm" "at" ["at"]] },
        { one "npm.requirement" .runtime with shapes := [keyed "npm" "at" ["at"]] }]
      let file (repo : Repo) (type : String) : Item :=
        item (srcOf repo "package.json" "left-pad" repo.name) (.read [⟨type, [("at", ⟨0, 8⟩)]⟩])
      let g := { cannedGathered with
        plugins := [{ plugP with types := npm }], items := [file sdkRepo "npm.package", file webRepo "npm.requirement"] }
      let v := viewOf g
      let silent (ls : List String) := !(String.intercalate "\n" ls).contains "Incomplete coverage" ||
        (String.intercalate "\n" ls).contains "No matches"
      decide (TypesOk npm) && clean g.snapshot && v.edges.isEmpty && v.unresolved.isEmpty &&
        v.gaps.isEmpty && v.unused.length == 2 && (mdLines (Report.of v [])).contains "unused: 2" &&
        !silent (providerLines v) && !silent (Query.lines (.consumers "left-pad") v) &&
        !silent (Query.lines (.explain "web" "sdk") v) &&
        v.uncovered == some ("Incomplete coverage: 0 skipped, 0 non-UTF8 paths, 0 unsupported forms, " ++
          "2 observations outside the rules.") &&
        (viewOf cannedGathered).uncovered == none)]

def graphs : List (String × Bool) :=
  let v := viewOf cannedGathered
  let ps := v.observations
  let es := v.edges
  -- the same observations twice: ids repeat, so a lookup must give the first, as `List.find?` does
  let twice := ps ++ ps.map fun p => { p with repo := p.repo ++ "-copy" }
  [("evidence: the canned run's chains are Rules.evidence's",
      evidence ps es == Rules.evidence ps es && (evidence ps es).map (·.chain.map (·.id)) == [[1, 2]]),
   ("evidence: with repeated ids, the first observation of each id, as Rules.evidence finds it",
      evidence twice es == Rules.evidence twice es && evidence twice es == evidence ps es),
   ("evidence: an edge that names a missing observation has none, as in Rules.evidence",
      evidence [] es == Rules.evidence [] es && (evidence [] es).isEmpty)]

/-- What the scan could not read can hide another provider, so no answer beside it is confirmed. -/
def statuses : List (String × Bool) :=
  let of (g : Gathered) := (viewOf g).edges.map (·.status)
  let other := { sdkSrc with path := "b/go.mod" }
  let env : Plugin := { plugP with name := "E", types := [one "go.env-read" .runtime] }
  let skip (plugin : Option String) (why : Snapshot.Skip) : Gathered :=
    { withItems [left plugin "b/go.mod" (.skipped why)] with plugins := [plugP, env] }
  [("status: an edge of a scan that read everything is confirmed", of cannedGathered == [.confirmed]),
   ("status: a file whose worker failed or whose marks were refused leaves it inferred",
      [End.failed "timeout", .refused .outOfOrder, .refused (.unread 0)].all fun ends =>
        of (withItems [item other ends]) == [.inferred]),
   ("status: so does a skipped file that the plugin of the providers was to read, or any plugin",
      of (skip (some "P") .link) == [.inferred] && of (skip none .unaskable) == [.inferred] &&
        of (skip (some "unknown") .link) == [.inferred]),
   ("status: a skipped file of a plugin that finds no provider changes nothing",
      of (skip (some "E") .link) == [.confirmed]),
   ("status: a path that is not UTF-8 leaves it inferred, in whichever repository",
      [0, 1].all fun i => of { cannedGathered with
        repos := cannedGathered.repos.modify i ({ · with unnamed := 1 }) } == [.inferred]),
   ("status: a file that the policy leaves out changes nothing",
      of (withItems [left (some "P") "vendor/go.mod" (.excluded .vendored)]) == [.confirmed])]

/-- One run with every kind of record. -/
def oddGathered : Gathered :=
  { repos := [⟨"we b", "https://example.com/web", oid1, "MIT", 3⟩, ⟨"sdk", "https://example.com/sdk", oid2, "MIT", 1⟩]
    plugins := [plugP, ⟨"bad`name", "x<y>", goEnv⟩]
    items := [left none "a\tb" (.skipped .unaskable),
      item { webSrc with repo := { webRepo with name := "we b" } } (.read webMarks), item sdkSrc (.read sdkMarks),
      left (some "P") "vendor/a`b.go" (.excluded .vendored), left (some "P") "vendor/c.go" (.excluded .vendored),
      item { sdkSrc with path := "d.go" } (.failed "timeout") "bad`name",
      item { sdkSrc with path := "e.go" } (.refused (.unread 0)) "bad`name"] }

def assembles : List (String × Bool) :=
  let readBack (g : Gathered) := match encode g.snapshot with
    | some b => okEq (readSnapshot b) g.snapshot
    | none => false
  [ ("snapshot: the canned run is clean, with one edge web to sdk",
      clean cannedGathered.snapshot && (viewOf cannedGathered).edges.map (fun e => (e.requiringRepo, e.providingRepo)) ==
          [("web", "sdk")]),
    ("snapshot: the observations are in plugin, repository, path and mark order, with ids from 0",
      cannedGathered.snapshot.entries.map (fun e => (e.id, e.obs.fields.map fun f => (f.span.start, f.text))) ==
        [(0, [(7, "example.com/web")]), (1, [(31, "example.com/sdk"), (47, "v1")]), (2, [(7, "example.com/sdk")])]),
    ("snapshot: its observations are Run.admit's of the readings",
      [cannedGathered, oddGathered].all fun g => g.snapshot.scan.placed == Run.admit (readingsAll g) &&
        !g.snapshot.scan.placed.isEmpty),
    ("snapshot: each record keeps its place, and a run with every kind of record reads back",
      oddGathered.snapshot.files.map (·.path) ==
        ["a\tb", "go.mod", "go.mod", "vendor/a`b.go", "vendor/c.go", "d.go", "e.go"] &&
        readBack oddGathered && readBack cannedGathered),
    ("snapshot: a failed file and a refused mark list each make the run unclean",
      [End.failed "timeout", .refused .outOfOrder, .refused (.unread 0)].all fun ends =>
        !clean (withItems [item { sdkSrc with path := "x" } ends]).snapshot),
    ("snapshot: skipped and excluded files leave it clean",
      clean (withItems [left (some "P") "x" (.skipped .tooLarge), left (some "P") "y" (.excluded .ignored)]).snapshot),
    ("encode gives nothing for a run without a plugin, a repository or a listed one, or with a file twice",
      [{ cannedGathered with plugins := [] }, { cannedGathered with repos := [] },
        { cannedGathered with repos := cannedGathered.repos.take 1 },
        withItems [item sdkSrc (.read [])]].all fun g => (encode g.snapshot).isNone),
    ("a run is saved only when each row has its repository's commit, a called plugin and marks that pass in its text",
      cannedGathered.saved == some cannedGathered.snapshot &&
        [item { sdkSrc with repo := { sdkSrc.repo with commit := oid1 }, path := "x" } (.read []),
          item { sdkSrc with path := "x" } (.read []) "Other", item { sdkSrc with path := "x", text := "" } (.read sdkMarks),
          item { sdkSrc with path := "x" } (.read (sdkMarks ++ sdkMarks))].all fun i => (withItems [i]).saved.isNone),
    ("Outcome.exitCode: aborted is 2, clean 0, unclean 1",
      (Outcome.aborted "x").exitCode == 2 && (Outcome.finished cannedGathered.snapshot).exitCode == 0 &&
        (Outcome.finished oddGathered.snapshot).exitCode == 1) ]

/-! ### The evaluation's report -/

def pinWeb : Pinned × String := (⟨"web", webRepo, "go.mod"⟩, oid2)
def pinSdk : Pinned × String := (⟨"sdk", sdkRepo, "go.mod"⟩, oid2)

def reports : List (String × Bool) :=
  let v := viewOf cannedGathered
  let passes (pins : List (Pinned × String)) (want : Option (List (String × String))) :=
    (Report.of v pins).passes want
  [ ("report: a designated file with the blob that was read passes, and another blob, path or repository does not",
      passes [pinWeb, pinSdk] none && !passes [(pinWeb.1, oid1)] none &&
        !passes [({ pinWeb.1 with path := "go.sum" }, oid2)] none &&
        !passes [({ pinWeb.1 with repo := { webRepo with name := "other" } }, oid2)] none),
    ("report: a designated file that no worker read does not pass",
      !(Report.of (viewOf (withItems [left (some "P") "x" (.skipped .link)]))
        [({ pinSdk.1 with path := "x" }, oid2)]).passes none),
    ("report: the pairs between designated files are the expected ones, or it does not pass",
      passes [pinWeb, pinSdk] (some [("web", "sdk")]) && !passes [pinWeb, pinSdk] (some [("sdk", "web")]) &&
        !passes [pinWeb, pinSdk] (some []) && !passes [pinWeb] (some [("web", "sdk")])),
    ("report: a file whose worker failed does not pass",
      !(Report.of (viewOf oddGathered) []).passes none) ]

def mdChecks : List (String × Bool) :=
  let odd := Report.of (viewOf oddGathered) [(⟨"web", { webRepo with name := "we b" }, "go.mod"⟩, oid2)]
  [ ("renderMd prints no text of a repository, a plugin or a path",
      let md := renderMd odd
      !md.contains '`' && !md.contains '<' && !md.contains '[' && !md.contains '|' &&
        !md.contains '\t' && (md.splitOn "(not a name)").length > 1),
    ("renderMd: every character is a newline or printable ASCII",
      (renderMd odd).toList.all fun c => c == '\n' || (0x20 ≤ c.toNat && c.toNat ≤ 0x7e)),
    ("renderMd is its lines, each followed by a newline",
      renderMd odd == String.join ((mdLines odd).map (· ++ "\n"))),
    ("mdLines holds each count of report.json by name",
      ["repositories: 2", "plugins: 2", "observations: 3", "gaps: 0", "unused: 0", "edges: 1", "unresolved: 0",
        "files: 4", "skipped: 1", "excluded: 2", "notUtf8: 4", "pinned: 1", "pairs: 0"].all (mdLines odd).contains),
    ("renderMd: the golden file of the canned report",
      renderMd (Report.of (viewOf cannedGathered) []) ==
        "# mitos scan\n\nrepositories: 2\nplugins: 1\nobservations: 3\ngaps: 0\nunused: 0\nedges: 1\nunresolved: 0\nfiles: 2\nskipped: 0\nexcluded: 0\nnotUtf8: 0\npinned: 0\npairs: 0\n\n## plugins\n- P 0123456789abcdef0123456789abcdef012345670123456789abcdef01234567\n\n## repository pairs\n- web -> sdk: 1\n\n## pinned files\n\n## pinned pairs\n") ]

/-- The fields of report.json, one observation, and the file end that refuses an undeclared mark. -/
def reportShape : List (String × Bool) :=
  let report := Lean.toJson (Report.of (viewOf cannedGathered) [])
  let fields := ["edges", "excluded", "files", "notUtf8Paths", "observations", "pinned", "pinnedPairs", "plugins",
    "repos", "rules", "skipped", "unresolved"]
  let undeclared : FileEnd := .refused (.undeclared "x" ["a", "b"])
  let at' (key : String) (i : Nat) := (report.getObjVal? key >>= (·.getArrVal? i)).toOption
  [ ("report.json has these fields",
      match report with
        | .obj o => (o.toList.map (·.1)) == fields
        | _ => false),
    ("report.json writes a plugin with its digest and its declared types",
      (at' "plugins" 0).map (·.compress) == some ("{\"inputs\":\"" ++ oid1 ++ tk 24 oid1 ++
        "\",\"name\":\"P\",\"types\":[{\"gap\":false,\"name\":\"go.module\",\"scope\":\"runtime\",\"shapes\":" ++
        "[{\"fields\":[\"module\"],\"key\":{\"kind\":\"go-module\",\"parts\":[{\"field\":{\"name\":\"module\"}}]}}]," ++
        "\"site\":\"module\"},{\"gap\":false,\"name\":\"go.requirement\",\"scope\":\"runtime\",\"shapes\":" ++
        "[{\"fields\":[\"module\",\"version\"],\"key\":{\"kind\":\"go-module\",\"parts\":[{\"field\":" ++
        "{\"name\":\"module\"}}]}}],\"site\":\"module\"}]}")),
    ("report.json writes an observation with its type and the text and span of each field",
      (at' "observations" 1).map (·.compress) == some ("{\"gap\":false,\"id\":1,\"ident\":{\"key\":" ++
        "\"example.com/sdk\",\"kind\":\"go-module\"},\"obs\":{\"fields\":[{\"name\":\"module\",\"span\":" ++
        "{\"len\":15,\"start\":31},\"text\":\"example.com/sdk\"},{\"name\":\"version\",\"span\":{\"len\":2," ++
        "\"start\":47},\"text\":\"v1\"}],\"type\":\"go.requirement\"},\"origin\":{\"extractor\":{\"name\":\"P\"}}," ++
        "\"path\":\"go.mod\",\"repo\":\"web\",\"rev\":\"" ++ oid1 ++
        "\",\"role\":\"source\",\"scope\":\"runtime\",\"site\":{\"len\":15,\"start\":31}}")),
    ("report.json writes an edge with its rule and the ids of its chain, and the types of each rule's steps",
      (at' "edges" 0).map (·.compress) == some ("{\"assumes\":[{\"extractor\":{\"name\":\"P\"}}],\"ident\":{\"key\":\"example.com/sdk\",\"kind\":\"go-module\"}," ++
        "\"key\":{\"param\":[],\"rule\":\"go.require\",\"support\":[1,2]},\"providingRepo\":\"sdk\"," ++
        "\"requiringRepo\":\"web\",\"scope\":\"runtime\",\"status\":\"confirmed\",\"through\":[]}") &&
      (report.getObjVal? "rules").toOption.map (·.compress) == some (
        "[{\"name\":\"go.require\",\"param\":[],\"steps\":[[\"go.requirement\"],[\"go.module\"]]}," ++
        "{\"name\":\"go.import-root\",\"param\":[],\"steps\":[[\"go.import\"],[\"go.module\"]]}]")),
    ("report.json names the undeclared type and fields of a refused file",
      (Lean.toJson undeclared).compress ==
        "{\"refused\":{\"why\":{\"undeclared\":{\"fields\":[\"a\",\"b\"],\"type\":\"x\"}}}}") ]

/-! ### The commands' views -/

def providerChecks : List (String × Bool) :=
  let text (v : View) := String.intercalate "\n" (providerLines v)
  let of (g : Gathered) := text (viewOf g)
  let v := viewOf cannedGathered
  let empty : Gathered := { cannedGathered with items := cannedGathered.items.drop 1 }
  let gap (g : Gathered) := (of g).contains "Incomplete" && !(of g).contains "No matches"
  let more (i : Item) : Gathered := { empty with items := empty.items ++ [i] }
  let other := { sdkSrc with path := "b/go.mod" }
  [ ("providers: read the saved bytes with both spans and assumptions",
      let out := match encode cannedGathered.snapshot with
        | some b => ((readSnapshot b).toOption.map (text ∘ view)).getD ""
        | none => ""
      out.contains "web -> sdk  example.com/sdk" &&
        out.contains s!"web@{oid1}:go.mod bytes 31+15" &&
        out.contains s!"sdk@{oid2}:go.mod bytes 7+15" && out.contains "extractor"),
    ("providers: count distinct consumers across edges",
      (text { v with edges := v.edges ++ v.edges }).contains "Provider sdk | consumers (1): web"),
    ("providers: removing sdk leaves an unresolved requirement",
      let missing := of { cannedGathered with items := cannedGathered.items.take 1 }
      missing.contains "Unresolved example.com/sdk" && !missing.contains "No matches"),
    ("providers: only complete empty results say no matches",
      (of empty).contains "No matches" && gap { empty with repos := empty.repos.map ({ · with unnamed := 1 }) } &&
        gap (more (left none "a\tb" (.skipped .unaskable))) && gap (more (item other (.refused .outOfOrder))) &&
        gap (more (item other (.refused (.unread 0)))) && gap (more (item other (.failed "timeout")))),
    ("providers: policy exclusions are counted and are no gap",
      let v := of (more (left (some "P") "vendor/go.mod" (.excluded .vendored)))
      v.contains "excluded by policy 1" && v.contains "No matches" && !v.contains "Incomplete"),
    ("the commands refuse a report of version 1 to 4 and a later snapshot by the version, and ask for a scan",
      let old (n : Nat) := s!"\{\"facts\":[],\"version\":{n}}\n".toUTF8
      let later (n : Nat) := s!"\{\"version\":{n},\"rules\":1}\n".toUTF8
      ([1, 2, 3, 4].all fun n => errIs (readSnapshot (old n)) s!"unsupported_snapshot_version: the file has version {n} and this mitos reads version 5, so scan again") &&
        errIs (readSnapshot (later 6)) "unsupported_snapshot_version: the file has version 6 and this mitos reads version 5, so scan again" &&
        errIs (readSnapshot "{\"version\":5,\"rules\":2,}".toUTF8) "unsupported_snapshot_version: the scan was made for version 2 of the rules and this mitos has version 1, so scan again"),
    ("the commands refuse what is no snapshot",
      ["", "{}", "null\n"].all fun t => errIs (readSnapshot t.toUTF8) "not a snapshot as mitos scan writes it") ]

/-- Multiple origins, repeated consumers and ambiguous providers. Expected
names and observations below are independent of the query implementation. -/
def queryChecks : List (String × Bool) :=
  let key := "example.com/sdk"
  let byKey := MitosRun.Query.Request.consumers key
  let pair := MitosRun.Query.Request.explain "web" "sdk"
  let canned := viewOf cannedGathered
  let seen (id : Nat) (repo plugin path type kind : String) : Run.Placed :=
    { id, repo, path, rev := oid1, origin := .extractor plugin, role := .source, scope := .runtime,
      gap := false, ident := some ⟨kind, key⟩, site := ⟨0, 15⟩, obs := ⟨type, [⟨"f", ⟨0, 15⟩, key⟩]⟩ }
  let sdk := seen 1 "sdk" "GoMod" "go.mod" "go.module" "go-module"
  let observations := [sdk, { sdk with id := 2, repo := "also" }, seen 3 "web" "GoMod" "go.mod" "go.requirement" "go-module",
    seen 4 "web" "GoImport" "a.go" "go.import" "go-package", seen 5 "web" "GoEnv" "env.go" "go.env-read" "env",
    seen 6 "web" "GhaUses" "test.yml" "gha.uses" "gha-uses"]
  let S : Rules.Scan := { placed := observations }
  let found := Impl.Rules.resolve table S .dependency
  let g := { canned with
    observations, edges := Impl.Rules.edgesOf S found
    unresolved := (found.filter (·.answers.isEmpty)).map (·.subject) }
  let view (q : MitosRun.Query.Request) (v : View) := String.intercalate "\n" (Query.lines q v)
  let all := view byKey g
  let why := view pair g
  let gap (snapshot : Snapshot) :=
    let s := view (.consumers "unknown") { g with snapshot }
    s.contains "Incomplete coverage" && !s.contains "No matches"
  [ ("consumers: show both providers and count a repeated consumer once",
      all.contains "Ambiguous provider" && all.contains "web -> also" && all.contains "web -> sdk" &&
        all.contains "Consumers (1): web"),
    ("consumers: ambiguity requires distinct providers for one typed identity",
      observations.length == 6 && (observations.take 1).all fun p => !Query.ambiguous [p, p, { p with
        id := 7, repo := "elsewhere", ident := some ⟨"other", key⟩ }]),
    ("explain: only the requested direction and provider, distinguish declaration from source",
      why.contains "web -> sdk" && !why.contains "web -> also" &&
        why.contains "Go module declaration [go-module]" && why.contains "Go source import [go-package]" &&
        !(view (.explain "sdk" "web") g).contains "web -> sdk"),
    ("explain: missing references have their own types and no claimed provider",
      why.contains "unassigned to any provider (2 of 2)" && why.contains "environment read [env]" &&
        why.contains "workflow reference [gha-uses]"),
    ("consumers: literal keys, no prefix matching",
      (view (.consumers "example.com/s") g).contains "No matches in this view."),
    ("consumers: a declared provider without matches is present",
      let s := view (.consumers "example.com/web") canned
      s.contains "Provider " && s.contains "No matches" && !s.contains "No provider"),
    ("consumers: gaps never become a clean negative",
      gap (withItems [left none "a\tb" (.skipped .unaskable)]).snapshot &&
        gap (Gathered.snapshot { cannedGathered with repos := cannedGathered.repos.map ({ · with unnamed := 1 }) }) &&
        gap (withItems [item { sdkSrc with path := "x" } (.failed "failed")]).snapshot) ]

/-! ### Arguments -/

def argChecks : List (String × Bool) :=
  [ ("parseArgs: the defaults",
      (parseArgs ["graph", "--repos", "r.tsv", "--out", "o"]).toOption.map (fun a =>
        (a.workspace.toString, a.mitosRoot.toString, a.workerCache)) == some ("examples/acme", ".", none)),
    ("parseArgs reads --worker-cache",
      (parseArgs ["graph", "--repos", "r", "--out", "o", "--worker-cache", "c"]).toOption.map
        (·.workerCache.map (·.toString)) == some (some "c")),
    ("parseArgs refuses a flag twice", isErr (parseArgs ["graph", "--repos", "r", "--repos", "s", "--out", "o"])),
    ("parseArgs refuses a flag with no value", isErr (parseArgs ["graph", "--repos", "r", "--out"])),
    ("parseArgs refuses a flag whose value is a flag", isErr (parseArgs ["graph", "--repos", "r", "--out", "--clones", "c"])),
    ("parseArgs refuses an unknown flag", isErr (parseArgs ["graph", "--repos", "r", "--out", "o", "--keep", "x"])),
    ("parseArgs refuses no --repos", isErr (parseArgs ["graph", "--out", "o"])),
    ("parseArgs refuses no --out", isErr (parseArgs ["graph", "--repos", "r"])),
    ("parseArgs refuses no graph", isErr (parseArgs ["--repos", "r", "--out", "o"])),
    ("parseArgs refuses the designated files and pairs, which only the evaluation takes",
      [["--pinned", "p"], ["--expect", "e"]].all fun flag =>
        isErr (parseArgs (["graph", "--repos", "r", "--out", "o"] ++ flag))) ]

def askChecks : List (String × Bool) :=
  [ ("askPaths: sorted, once each, askable only",
      askPaths ["b", "a", "a\tc", "b", "c\nd", "a"] == ["a", "b"]) ]

def checks : IO (List (String × Bool)) :=
  return validators ++ tables ++ trees ++ selects ++ marks ++ runs ++ marksProblems ++ declarations ++ reportShape ++ chunkChecks ++
    calls ++ settles ++ goEnvOutcomes ++ reads ++ accounted ++ statuses ++ graphs ++ assembles ++ reports ++ mdChecks ++ providerChecks ++ queryChecks ++ argChecks ++ askChecks

end RunTest.Suite.Readers
