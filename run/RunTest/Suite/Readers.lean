module

public import MitosRun
public import Mitos.Core.Fact
public import Mitos.Core.Spec.Run
public import MitosRun.Tables
public import MitosRun.Git
public import MitosRun.Graph
public import MitosRun.Extract
public import MitosRun.Output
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
      okEq (readFetchedPins (fetchedPinsHeader ++ "\ncobra\thttps://example.com/a\t" ++ oid1 ++ "\tgo.mod\tb0\tMIT\n"))
        [⟨"cobra", "go.mod", "https://example.com/a", oid1, "MIT"⟩]),
    ("readFetchedPins refuses a case that is not a name",
      isErr (readFetchedPins (fetchedPinsHeader ++ "\n../x\thttps://example.com/a\t" ++ oid1 ++ "\tgo.mod\tb0\tMIT\n"))),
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

def marks : List (String × Bool) :=
  [ ("parseMark reads back each mark that markJson prints, its fields in order",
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
  { repo, path, text, work, role := .source }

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

def isRowCount (n : Nat) : Except String (List (FileRow × Option (Source × List Run.Mark))) → Bool
  | .ok rows => rows.length == n
  | .error _ => false

def settles : List (String × Bool) :=
  [ ("settle: every line ok and exit 0 gives a row per file",
      isRowCount 2 (settle plugP [webSrc, sdkSrc] (twoLines 0 "ok" "ok"))),
    ("settle refuses exit 137 with every line ok", isErr (settle plugP [webSrc, sdkSrc] (twoLines 137 "ok" "ok"))),
    ("settle refuses exit 1 with every line ok", isErr (settle plugP [webSrc, sdkSrc] (twoLines 1 "ok" "ok"))),
    ("settle refuses exit 0 with a line not ok", isErr (settle plugP [webSrc, sdkSrc] (twoLines 0 "ok" "timeout"))),
    ("settle: exit 1 with a line not ok gives its row",
      (match settle plugP [webSrc, sdkSrc] (twoLines 1 "ok" "timeout") with
        | .ok rows => rows.map (·.1.ends) == [.read 2, .ended "timeout"]
        | .error _ => false)),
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
      (judgeOne plugP webSrc { file := "w0", status := "ok", marks := [m2, m1] }).1.ends ==
        .refused .outOfOrder),
    ("judgeOne: a status not ok ends the file",
      (judgeOne plugP webSrc { file := "w0", status := "timeout", marks := [] }).1.ends == .ended "timeout") ]

/-! ### `assemble` -/

def fileRow (src : Source) (n : Nat) : FileRow :=
  { plugin := "P", repo := src.repo.name, path := src.path, ends := .read n }

def cannedGathered : Gathered :=
  { repos := [webRepo, sdkRepo], plugins := [plugP],
    judged := [(fileRow webSrc 2, some (webSrc, webMarks)), (fileRow sdkSrc 1, some (sdkSrc, sdkMarks))],
    skipped := [], excluded := [], notUtf8Paths := 0, pins := [], expected := none, pinned := [] }

/-- The same valid Go input with no environment lookup can still time out.
Exercise the worker protocol and the finished report together. -/
def goEnvOutcomes : List (String × Bool) :=
  let src := srcOf webRepo "main.go" "package main\n" "w0"
  let observe := fun call =>
    match settle plugEnv [src] call with
    | .error why => ((Outcome.aborted why).exitCode, [])
    | .ok rows =>
      let report := assemble { cannedGathered with plugins := [plugEnv], judged := rows }
      ((Outcome.finished report).exitCode, report.files.map (·.ends))
  [ ("GoEnv accepts a confirmed empty reply",
      observe (.ok (runLine "w0" "ok") 0) == (0, [.read 0])),
    ("GoEnv preserves a timeout even with no marks",
      observe (.ok (runLine "w0" "timeout") 1) == (1, [.ended "timeout"])),
    ("GoEnv preserves refused marks",
      let read : Run.Mark := ⟨"go.env-read", [("key", ⟨0, 7⟩)]⟩
      observe (.ok (runLine "w0" "ok" [read, read]) 0) == (1, [.refused .repeated]) &&
        observe (.ok (runLine "w0" "ok" [read, m1]) 0) ==
          (1, [.refused (.undeclared "go.requirement" ["module", "version"])])),
    ("GoEnv aborts on a refusal, a missing reply, a wrong path or an inconsistent exit",
      [Called.refused "inputs changed", .ok "" 0, .ok (runLine "w1" "ok") 0,
        .ok (runLine "w0" "timeout") 0].all fun call => observe call == (2, [])) ]

def badMark : Run.Mark := reqMark 900 3

/-- A text with a 2-byte `é` at bytes 1-2 and a 4-byte emoji at bytes 5-8, 10 bytes in all. -/
def mbText : String := "aé b😀c"

def mbReading (start len : Nat) (whole : Bool := false) : Run.Reading :=
  let types : List ObsType := [{ one with shapes := [keyed "k" "at" ["at"], keyed "k" "at" ["at", "by"]] }]
  { repo := "r", rev := "c", path := "p", text := mbText, origin := .extractor "P", role := .source, types,
    mark := ⟨"x", if whole then [("at", ⟨0, 1⟩), ("by", ⟨start, len⟩)] else [("at", ⟨start, len⟩)]⟩ }

/-- Every span of `mbText` from each start to each end, one byte past its end included. -/
def mbSpans : List Span :=
  (List.range (mbText.utf8ByteSize + 2)).flatMap fun i =>
    (List.range (mbText.utf8ByteSize + 2 - i)).map fun l => ⟨i, l⟩

/-- Each span as the site, and each beside a site that reads. -/
def mbReadings : List Run.Reading :=
  [false, true].flatMap fun whole => mbSpans.map fun sp => mbReading sp.start sp.len whole

def admits : List (String × Bool) :=
  let odd : List Run.Reading :=
    [{ mbReading 0 1 with mark := ⟨"y", [("at", ⟨0, 1⟩)]⟩ }, { mbReading 0 1 with mark := ⟨"x", []⟩ },
     { mbReading 0 1 with types := [] }, { mbReading 0 1 with types := [{ one with site := "by" }] }]
  [("spanText: the bytes of `é` read as `é`", spanText ⟨1, 2⟩ mbText == some "é"),
   ("spanText: the emoji and the next byte", spanText ⟨5, 5⟩ mbText == some "😀c"),
   ("spanText: a span that starts inside `é` is refused", spanText ⟨2, 2⟩ mbText == none),
   ("spanText: a span that ends inside the emoji is refused", spanText ⟨3, 3⟩ mbText == none),
   ("spanText: a span past the end is refused", spanText ⟨9, 2⟩ mbText == none),
   ("spanText: an empty span at the end reads as empty",
      spanText ⟨mbText.utf8ByteSize, 0⟩ mbText == some ""),
   ("spanText reads what Span.text reads, on every span of a multi-byte text",
      mbSpans.all fun sp => spanText sp mbText == (sp.text mbText.toList).map String.ofList),
   ("admitSplit: the observations are Run.admit's, on every span of a multi-byte text",
      (admitSplit mbReadings).1 == Run.admit mbReadings),
   ("admitSplit: a field that does not read refuses its observation, whether or not it is the site",
      let read := (mbSpans.filter fun sp => (spanText sp mbText).isSome).length
      read != 0 && read != mbSpans.length && (admitSplit mbReadings).1.length == 2 * read &&
        (admitSplit mbReadings).2.length == 2 * (mbSpans.length - read)),
   ("admitSplit: an undeclared type, shape or site is refused, as Run.admit does",
      (admitSplit odd).1.isEmpty && (Run.admit odd).isEmpty && (admitSplit odd).2.map (·.2) == [0, 1, 2, 3]),
   ("build: the refused rows are refusedIds' rows, on every span of a multi-byte text",
      (build (fun _ => []) mbReadings).refused == (refusedIds mbReadings).filterMap (refusedRow mbReadings))]

/-- Three observations at one file: a gap, one that the rules neither read nor ask about, and one that
they ask about and have no provider for. -/
def accounted : List (String × Bool) :=
  let types := [one "go.module" .runtime true, one "go.other" .runtime, one "gha.uses" .build]
  let src := srcOf webRepo "f" "abc" "0"
  let at' (type : String) (i : Nat) : Run.Mark := ⟨type, [("at", ⟨i, 1⟩)]⟩
  let ms := [at' "go.module" 0, at' "go.other" 1, at' "gha.uses" 2]
  let r := assemble { cannedGathered with
    plugins := [{ plugP with types }], judged := [(fileRow src 3, some (src, ms))] }
  let g := GraphJson.ofReport r
  [("rules: a gap and a type that no rule reads are reported and are no subject, and ids stay",
      marksProblem types ms == none && r.graph.observations.map (·.id) == [0, 1, 2] &&
        g.observations.map (fun p => (p.gap, p.ident, p.scope)) ==
          [(true, none, .runtime), (false, some ⟨"k", "b"⟩, .runtime), (false, some ⟨"k", "c"⟩, .build)] &&
        g.edges.isEmpty && r.graph.unresolved == [2]),
   ("a gap is counted and listed as incomplete coverage, and the run stays clean",
      let out := String.intercalate "\n" (providerLines g)
      r.clean && g.gaps.map (·.id) == [0] && (mdLines r).contains "gaps: 1" &&
        (mdLines r).contains "observations: 3" && out.contains "unsupported forms 1" &&
        out.contains s!"Unsupported go.module at web@{oid1}:f bytes 0+1" &&
        out.contains "Incomplete coverage"),
   ("an observation that no rule reads is counted and listed as incomplete coverage",
      let out := String.intercalate "\n" (providerLines g)
      g.unused.map (·.id) == [1] && (mdLines r).contains "unused: 1" &&
        out.contains "outside the rules 1" && out.contains s!"Outside the rules go.other at web@{oid1}:f bytes 1+1"),
   ("two repositories of types that no rule reads give no edge, and each view says what is missing",
      let npm := [{ one "npm.package" .runtime with shapes := [keyed "npm" "at" ["at"]] },
        { one "npm.requirement" .runtime with shapes := [keyed "npm" "at" ["at"]] }]
      let file (repo : Repo) (type : String) : FileRow × Option (Source × List Run.Mark) :=
        let s := srcOf repo "package.json" "left-pad" repo.name
        (fileRow s 1, some (s, [⟨type, [("at", ⟨0, 8⟩)]⟩]))
      let r := assemble { cannedGathered with
        plugins := [{ plugP with types := npm }], judged := [file sdkRepo "npm.package", file webRepo "npm.requirement"] }
      let g := GraphJson.ofReport r
      let silent (ls : List String) := !(String.intercalate "\n" ls).contains "Incomplete coverage" ||
        (String.intercalate "\n" ls).contains "No matches"
      decide (TypesOk npm) && r.clean && g.edges.isEmpty && g.unresolved.isEmpty &&
        g.gaps.isEmpty && g.unused.length == 2 && (mdLines r).contains "unused: 2" &&
        !silent (providerLines g) && !silent (Query.lines (.consumers "left-pad") g) &&
        !silent (Query.lines (.explain "web" "sdk") g) &&
        g.uncovered == some ("Incomplete coverage: 0 skipped, 0 non-UTF8 paths, 0 unsupported forms, " ++
          "2 observations outside the rules.") &&
        (GraphJson.ofReport (assemble cannedGathered)).uncovered == none),
   ("graph.json reads back with a gap, which has no key",
      match (Json.parse (Lean.toJson g).compress).bind Verify.decode with
      | .ok back => back == g && back.observations.map (·.ident) == [none, some ⟨"k", "b"⟩, some ⟨"k", "c"⟩]
      | .error _ => false)]

def graphs : List (String × Bool) :=
  let report := GraphJson.ofReport (assemble cannedGathered)
  let ps := report.observations
  let es := report.edges
  -- the same observations twice: ids repeat, so a lookup must give the first, as `List.find?` does
  let twice := ps ++ ps.map fun p => { p with repo := p.repo ++ "-copy" }
  let edit (f : Rules.Edge → Rules.Edge) := (Lean.toJson { report with edges := es.map f }).compress
  let refused (f : Rules.Edge → Rules.Edge) :=
    errIs (readGraphJson (edit f)) "an edge of graph.json is not what its chain says"
  [("evidence: the canned run's chains are Rules.evidence's",
      evidence ps es == Rules.evidence ps es && (evidence ps es).map (·.chain.map (·.id)) == [[1, 2]]),
   ("evidence: with repeated ids, the first observation of each id, as Rules.evidence finds it",
      evidence twice es == Rules.evidence twice es && evidence twice es == evidence ps es),
   ("evidence: an edge that names a missing observation has none, as in Rules.evidence",
      evidence [] es == Rules.evidence [] es && (evidence [] es).isEmpty),
   ("the readers refuse an edge without its whole chain, or unlike it",
      okEq (readGraphJson (edit id)) report &&
        refused ({ · with key.support := [1, 9] }) && refused ({ · with key.support := [] }) &&
        refused ({ · with requiringRepo := "sdk" }) && refused ({ · with providingRepo := "web" }) &&
        refused ({ · with ident.key := "x" }) && refused ({ · with scope := .build }) &&
        refused ({ · with through := ["web"] })),
   ("the readers refuse an edge of an unknown rule, and one whose rule takes other observations",
      let unruled (f : Rules.Edge → Rules.Edge) :=
        errIs (readGraphJson (edit f)) "an edge of graph.json does not follow its rule"
      unruled ({ · with key.rule := "made.up" }) && unruled ({ · with key.param := ["x"] }) &&
        unruled ({ · with key.support := [1], providingRepo := (es.map (·.requiringRepo)).headD "",
                          through := [] }))]

/-- What the scan could not read can hide another provider, so no answer beside it is confirmed. -/
def statuses : List (String × Bool) :=
  let of (g : Gathered) := (assemble g).graph.edges.map (·.status)
  let failed (plugin : String) (ends : FileEnd) := { cannedGathered with
    judged := cannedGathered.judged ++ [({ fileRow sdkSrc 0 with plugin, path := "b/go.mod", ends }, none)] }
  let env : Plugin := { plugP with name := "E", types := [one "go.env-read" .runtime] }
  let skip (plugin : Option String) : Gathered := { cannedGathered with
    plugins := [plugP, env], skipped := [{ plugin, repo := "sdk", path := "b/go.mod", why := .unaskable }] }
  [("status: an edge of a scan that read everything is confirmed", of cannedGathered == [.confirmed]),
   ("status: a file whose worker failed or whose marks were refused leaves it inferred",
      of (failed "P" (.ended "timeout")) == [.inferred] && of (failed "P" (.refused .outOfOrder)) == [.inferred]),
   ("status: so does a skipped file that the plugin of the providers was to read, or any plugin",
      of (skip (some "P")) == [.inferred] && of (skip none) == [.inferred] &&
        of (skip (some "unknown")) == [.inferred]),
   ("status: a skipped file of a plugin that finds no provider changes nothing",
      of (skip (some "E")) == [.confirmed]),
   ("status: a refused mark and a path that is not UTF-8 leave it inferred",
      of { cannedGathered with judged := cannedGathered.judged ++
        [({ fileRow sdkSrc 1 with path := "b/go.mod" }, some ({ sdkSrc with path := "b/go.mod" }, [badMark]))] } ==
          [.inferred] &&
        of { cannedGathered with notUtf8Paths := 1 } == [.inferred]),
   ("status: a file that the policy leaves out changes nothing",
      of { cannedGathered with excluded := [{ plugin := "P", repo := "sdk", path := "vendor/go.mod", why := .vendored }] } ==
        [.confirmed])]

def assembles : List (String × Bool) :=
  [ ("assemble: the canned run is clean, with one edge web to sdk",
      (assemble cannedGathered).clean &&
        (assemble cannedGathered).graph.edges.map (fun e => (e.requiringRepo, e.providingRepo)) ==
          [("web", "sdk")] && (assemble cannedGathered).readings == 3),
    ("assemble: the readings are in plugin, repository, path and mark order",
      (readingsAll cannedGathered).map (fun r => (r.repo, r.path, r.mark.fields.map (·.2.start))) ==
        [("web", "go.mod", [7]), ("web", "go.mod", [31, 47]), ("sdk", "go.mod", [7])]),
    ("assemble: a refused file makes the run unclean",
      !(assemble { cannedGathered with
        judged := cannedGathered.judged ++ [({ fileRow sdkSrc 0 with ends := .ended "timeout" }, none)] }).clean),
    ("assemble: a refused mark list makes the run unclean",
      !(assemble { cannedGathered with
        judged := cannedGathered.judged ++ [({ fileRow sdkSrc 0 with ends := .refused .outOfOrder }, none)] }).clean),
    ("assemble: a refused reading makes the run unclean",
      !(assemble { cannedGathered with
        judged := (fileRow webSrc 3, some (webSrc, webMarks ++ [badMark])) :: (cannedGathered.judged.drop 1).take 1 }).clean),
    ("assemble: a pin that differs makes the run unclean",
      !(assemble { cannedGathered with pins := [{ case := "web", repo := "web", path := "go.mod", same := false }] }).clean),
    ("assemble: a pin that matches keeps the run clean",
      (assemble { cannedGathered with pins := [⟨"web", "web", "go.mod", true⟩] }).clean),
    ("assemble: no plugin makes the run unclean", !(assemble { cannedGathered with plugins := [] }).clean),
    ("assemble: pinned pairs that differ from --expect make the run unclean",
      !(assemble { cannedGathered with expected := some [("sdk", "web")], pinned := [⟨"web", webRepo, "go.mod"⟩, ⟨"sdk", sdkRepo, "go.mod"⟩] }).clean),
    ("assemble: the expected pairs make it clean",
      (assemble { cannedGathered with expected := some [("web", "sdk")], pinned := [⟨"web", webRepo, "go.mod"⟩, ⟨"sdk", sdkRepo, "go.mod"⟩] }).clean),
    ("assemble: the refused reading is listed by position",
      (assemble { cannedGathered with
        judged := (fileRow webSrc 3, some (webSrc, webMarks ++ [badMark])) :: (cannedGathered.judged.drop 1).take 1 }).graph.refused.map (·.id) == [2]),
    ("Outcome.exitCode: aborted is 2, clean 0, unclean 1",
      (Outcome.aborted "x").exitCode == 2 && (Outcome.finished (assemble cannedGathered)).exitCode == 0 &&
        (Outcome.finished (assemble { cannedGathered with plugins := [] })).exitCode == 1) ]

/-! ### graph.md -/

def oddReport : Report :=
  let g : Gathered :=
    { cannedGathered with
      repos := [{ webRepo with name := "we b" }, sdkRepo],
      plugins := [{ plugP with name := "GoMod" }, ⟨"bad`name", "x<y>", []⟩],
      judged := cannedGathered.judged.map fun (fr, row) => ({ fr with plugin := "GoMod" }, row),
      skipped := [{ plugin := none, repo := "web", path := "a\tb", why := .unaskable }],
      excluded := ["vendor/a`b.go", "vendor/c.go"].map fun path =>
        { plugin := "GoImport", repo := "web", path, why := .vendored },
      notUtf8Paths := 4,
      pins := [{ case := "web", repo := "we b", path := "go.mod", same := true }] }
  assemble g

def mdChecks : List (String × Bool) :=
  [ ("renderMd prints no text of a repository, a plugin or a path",
      let md := renderMd oddReport
      !md.contains '`' && !md.contains '<' && !md.contains '[' && !md.contains '|' &&
        !md.contains '\t' && (md.splitOn "(not a name)").length > 1),
    ("renderMd: every character is a newline or printable ASCII",
      (renderMd oddReport).toList.all fun c => c == '\n' || (0x20 ≤ c.toNat && c.toNat ≤ 0x7e)),
    ("renderMd is its lines, each followed by a newline",
      renderMd oddReport == String.join ((mdLines oddReport).map (· ++ "\n"))),
    ("mdLines holds each count of graph.json by name",
      let r := oddReport
      let all := mdLines r
      all.contains "observations: 3" && all.contains "gaps: 0" && all.contains "unused: 0" && all.contains "readings: 3" && all.contains "refused: 0" &&
        all.contains "edges: 1" && all.contains "unresolved: 0" && all.contains "files: 2" &&
        all.contains "skipped: 1" && all.contains "excluded: 2" && all.contains "notUtf8: 4" && all.contains "repositories: 2" &&
        all.contains "plugins: 2" && all.contains "pinned: 1" && all.contains "pairs: 0"),
    ("renderMd: the counts are all different where the fields differ",
      let counts := [3, 3, 0, 1, 0, 2, 1, 4]
      counts.length == 8),
    ("renderMd: the golden file of the canned report", 
      renderMd (assemble cannedGathered) ==
        "# mitos-run graph\n\nrepositories: 2\nplugins: 1\nreadings: 3\nobservations: 3\ngaps: 0\nunused: 0\nrefused: 0\nedges: 1\nunresolved: 0\nfiles: 2\nskipped: 0\nexcluded: 0\nnotUtf8: 0\npinned: 0\npairs: 0\n\n## plugins\n- P 0123456789abcdef0123456789abcdef012345670123456789abcdef01234567\n\n## repository pairs\n- web -> sdk: 1\n\n## pinned files\n\n## pinned pairs\n") ]

def providerChecks : List (String × Bool) :=
  let report := GraphJson.ofReport (assemble cannedGathered)
  let view (g : GraphJson) := String.intercalate "\n" (providerLines g)
  let empty := GraphJson.ofReport (assemble { cannedGathered with judged := cannedGathered.judged.drop 1 })
  let missing := GraphJson.ofReport (assemble { cannedGathered with judged := cannedGathered.judged.take 1 })
  let refused := GraphJson.ofReport (assemble { cannedGathered with
    judged := [(fileRow webSrc 1, some (webSrc, [badMark]))] })
  let gap (g : GraphJson) := (view g).contains "Incomplete" && !(view g).contains "No matches"
  [ ("providers: read the emitted JSON with both spans and assumptions",
      let result := readProviders (Lean.toJson report).compress
      let out := String.intercalate "\n" (result.toOption.getD [])
      out.contains "web -> sdk  example.com/sdk" &&
        out.contains s!"web@{oid1}:go.mod bytes 31+15" &&
        out.contains s!"sdk@{oid2}:go.mod bytes 7+15" && out.contains "extractor"),
    ("providers: count distinct consumers across edges",
      (view { report with edges := report.edges ++ report.edges }).contains "Provider sdk | consumers (1): web"),
    ("providers: the pair alone cannot select a different file",
      let pins := [PinRow.mk "web" "web" "nested/go.mod" true, PinRow.mk "sdk" "sdk" "go.mod" true]
      !(view { report with pinned := pins, pinnedPairs := [("web", "sdk")] }).contains "web -> sdk"),
    ("providers: removing sdk leaves an unresolved requirement",
      (view missing).contains "Unresolved example.com/sdk" && !(view missing).contains "No matches"),
    ("providers: only complete empty results say no matches",
      (view empty).contains "No matches" && gap refused && gap { empty with notUtf8Paths := 1 } &&
        gap { empty with skipped := oddReport.skipped } &&
        gap { empty with files := [{ fileRow sdkSrc 0 with ends := .refused .outOfOrder }] } &&
        gap { empty with files := [{ fileRow sdkSrc 0 with ends := .ended "timeout" }] }),
    ("providers: policy exclusions are counted and are no gap",
      let v := view { empty with excluded := oddReport.excluded }
      v.contains "excluded by policy 2" && v.contains "No matches" && !v.contains "Incomplete"),
    ("providers: an older or newer report is refused by its version, not by a field it lacks",
      [1, 2, 3, 5].all fun v => errIs (readProviders s!"\{\"version\":{v},\"facts\":[\{}]}")
        s!"unsupported graph.json version {v}, scan again to write version 4"),
    ("providers: reject malformed and unsupported reports",
      isErr (readProviders "{}") &&
        [1, 2, 3, 5].all fun v => isErr (readProviders (Lean.toJson { report with version := v }).compress)) ]

/-- The fields of graph.json version 4, one observation, and the file end that refuses an undeclared
mark. -/
def reportShape : List (String × Bool) :=
  let report := Lean.toJson (GraphJson.ofReport (assemble cannedGathered))
  let fields := ["edges", "excluded", "files", "notUtf8Paths", "observations", "pinned", "pinnedPairs", "plugins",
    "readings", "refused", "repos", "rules", "skipped", "unresolved", "version"]
  let undeclared : FileEnd := .refused (.undeclared "x" ["a", "b"])
  let at' (key : String) (i : Nat) := (report.getObjVal? key >>= (·.getArrVal? i)).toOption
  [ ("graph.json has the version 4 fields",
      (match report with
        | .obj o => (o.toList.map (·.1)) == fields
        | _ => false) &&
      (report.getObjVal? "version").toOption == some (4 : Nat)),
    ("graph.json writes a plugin with its digest and its declared types",
      (at' "plugins" 0).map (·.compress) == some ("{\"digest\":\"" ++ oid1 ++ tk 24 oid1 ++
        "\",\"name\":\"P\",\"types\":[{\"gap\":false,\"name\":\"go.module\",\"scope\":\"runtime\",\"shapes\":" ++
        "[{\"fields\":[\"module\"],\"key\":{\"kind\":\"go-module\",\"parts\":[{\"field\":{\"name\":\"module\"}}]}}]," ++
        "\"site\":\"module\"},{\"gap\":false,\"name\":\"go.requirement\",\"scope\":\"runtime\",\"shapes\":" ++
        "[{\"fields\":[\"module\",\"version\"],\"key\":{\"kind\":\"go-module\",\"parts\":[{\"field\":" ++
        "{\"name\":\"module\"}}]}}],\"site\":\"module\"}]}")),
    ("graph.json writes an observation with its type and the text and span of each field",
      (at' "observations" 1).map (·.compress) == some ("{\"gap\":false,\"id\":1,\"ident\":{\"key\":" ++
        "\"example.com/sdk\",\"kind\":\"go-module\"},\"obs\":{\"fields\":[{\"name\":\"module\",\"span\":" ++
        "{\"len\":15,\"start\":31},\"text\":\"example.com/sdk\"},{\"name\":\"version\",\"span\":{\"len\":2," ++
        "\"start\":47},\"text\":\"v1\"}],\"type\":\"go.requirement\"},\"origin\":{\"extractor\":{\"name\":\"P\"}}," ++
        "\"path\":\"go.mod\",\"repo\":\"web\",\"rev\":\"" ++ oid1 ++
        "\",\"role\":\"source\",\"scope\":\"runtime\",\"site\":{\"len\":15,\"start\":31}}")),
    ("graph.json writes an edge with its rule and the ids of its chain, and the types of each rule's steps",
      (at' "edges" 0).map (·.compress) == some ("{\"assumes\":[{\"extractor\":{\"name\":\"P\"}}],\"ident\":{\"key\":\"example.com/sdk\",\"kind\":\"go-module\"}," ++
        "\"key\":{\"param\":[],\"rule\":\"go.require\",\"support\":[1,2]},\"providingRepo\":\"sdk\"," ++
        "\"requiringRepo\":\"web\",\"scope\":\"runtime\",\"status\":\"confirmed\",\"through\":[]}") &&
      (report.getObjVal? "rules").toOption.map (·.compress) == some (
        "[{\"name\":\"go.require\",\"param\":[],\"steps\":[[\"go.requirement\"],[\"go.module\"]]}," ++
        "{\"name\":\"go.import-root\",\"param\":[],\"steps\":[[\"go.import\"],[\"go.module\"]]}]")),
    ("graph.json names the undeclared type and fields of a refused file, and reads them back",
      (Lean.toJson undeclared).compress ==
        "{\"refused\":{\"p\":{\"undeclared\":{\"fields\":[\"a\",\"b\"],\"type\":\"x\"}}}}" &&
      (Lean.fromJson? (Lean.toJson undeclared)).toOption == some undeclared) ]

/-- Multiple origins, repeated consumers and ambiguous providers. Expected
names and observations below are independent of the query implementation. -/
def queryChecks : List (String × Bool) :=
  let key := "example.com/sdk"
  let byKey := Query.Request.consumers key
  let pair := Query.Request.explain "web" "sdk"
  let report := GraphJson.ofReport (assemble cannedGathered)
  let seen (id : Nat) (repo plugin path type kind : String) : Run.Placed :=
    { id, repo, path, rev := oid1, origin := .extractor plugin, role := .source, scope := .runtime,
      gap := false, ident := some ⟨kind, key⟩, site := ⟨0, 15⟩, obs := ⟨type, [⟨"f", ⟨0, 15⟩, key⟩]⟩ }
  let sdk := seen 1 "sdk" "GoMod" "go.mod" "go.module" "go-module"
  let observations := [sdk, { sdk with id := 2, repo := "also" }, seen 3 "web" "GoMod" "go.mod" "go.requirement" "go-module",
    seen 4 "web" "GoImport" "a.go" "go.import" "go-package", seen 5 "web" "GoEnv" "env.go" "go.env-read" "env",
    seen 6 "web" "GhaUses" "test.yml" "gha.uses" "gha-uses"]
  let S : Rules.Scan := { placed := observations }
  let found := Impl.Rules.resolve table S .dependency
  let g := { report with
    observations, edges := Impl.Rules.edgesOf S found
    unresolved := (found.filter (·.answers.isEmpty)).map (·.subject) }
  let view (q : Query.Request) (j : GraphJson) := String.intercalate "\n" (Query.lines q j)
  let all := view byKey g
  let why := view pair g
  let pinned := view byKey { g with pinned := [⟨"web", "web", "go.mod", true⟩, ⟨"sdk", "sdk", "go.mod", true⟩] }
  let gap (j : GraphJson) :=
    let s := view (.consumers "unknown") j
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
    ("consumers: both endpoints and unresolved references respect pins",
      pinned.contains "web -> sdk" && !pinned.contains "web -> also" && !pinned.contains "Ambiguous" &&
        !pinned.contains "source import" && !pinned.contains "Unresolved for this key"),
    ("consumers: literal keys, no prefix matching",
      (view (.consumers "example.com/s") g).contains "No matches in this view."),
    ("consumers: a declared provider without matches is present",
      let s := view (.consumers "example.com/web") report
      s.contains "Provider " && s.contains "No matches" && !s.contains "No provider"),
    ("consumers: gaps never become a clean negative",
      gap { g with plugins := [] } && gap { g with skipped := oddReport.skipped } &&
        gap { g with notUtf8Paths := 1 } && gap { g with files := [{ fileRow webSrc 0 with ends := .ended "failed" }] } &&
        gap { g with pinned := [⟨"sdk", "sdk", "go.mod", false⟩] }) ]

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
    ("parseArgs refuses --expect without --pinned",
      isErr (parseArgs ["graph", "--repos", "r", "--out", "o", "--expect", "e"])),
    ("parseArgs: --pinned and --expect together",
      isOk (parseArgs ["graph", "--repos", "r", "--out", "o", "--pinned", "p", "--expect", "e"])) ]

def askChecks : List (String × Bool) :=
  [ ("askPaths: sorted, once each, askable only",
      askPaths ["b", "a", "a\tc", "b", "c\nd", "a"] == ["a", "b"]) ]

def checks : IO (List (String × Bool)) :=
  return validators ++ tables ++ trees ++ selects ++ marks ++ runs ++ marksProblems ++ declarations ++ reportShape ++ chunkChecks ++
    calls ++ settles ++ goEnvOutcomes ++ admits ++ accounted ++ statuses ++ graphs ++ assembles ++ mdChecks ++ providerChecks ++ queryChecks ++ argChecks ++ askChecks

end RunTest.Suite.Readers
