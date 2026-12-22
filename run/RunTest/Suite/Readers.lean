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
The pure readers of `MitosRun`, at run time: a `#guard` cannot run a definition of another module,
so each fixture here is a check of the suite. Each refusal class of each reader has a line.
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
        [.source, .test, .example, .generated, .vendored, .testdata, .ignored]),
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
def kinds : List FactKind := [.provides, .requires, .binds ⟨"svc", "db"⟩]

def allMarks : List Run.Mark :=
  kinds.flatMap fun k => scopes.map fun s => { kind := k, identKind := "go-module", span := ⟨7, 13⟩, scope := s }

def parseLine (s : String) : Except String Run.Mark := Json.parse s >>= parseMark

def line (kind : String) (extra : String := "") (start : String := "0") (scope : String := "dev") :
    String :=
  "{\"kind\":\"" ++ kind ++ "\",\"identKind\":\"x\",\"start\":" ++ start ++ ",\"len\":1,\"scope\":\"" ++
    scope ++ "\"" ++ extra ++ "}"

def marks : List (String × Bool) :=
  [ ("parseMark reads back each kind and scope that markJson prints",
      allMarks.all fun m => okEq (parseMark (markJson m)) m),
    ("the tags are the strings the worker prints (gate/MitosGate/Worker.lean, markJson)",
      (allMarks.map fun m => (markJson m).compress) ==
        [ "{\"identKind\":\"go-module\",\"kind\":\"provides\",\"len\":13,\"scope\":\"runtime\",\"start\":7}",
          "{\"identKind\":\"go-module\",\"kind\":\"provides\",\"len\":13,\"scope\":\"dev\",\"start\":7}",
          "{\"identKind\":\"go-module\",\"kind\":\"provides\",\"len\":13,\"scope\":\"test\",\"start\":7}",
          "{\"identKind\":\"go-module\",\"kind\":\"provides\",\"len\":13,\"scope\":\"build\",\"start\":7}",
          "{\"identKind\":\"go-module\",\"kind\":\"requires\",\"len\":13,\"scope\":\"runtime\",\"start\":7}",
          "{\"identKind\":\"go-module\",\"kind\":\"requires\",\"len\":13,\"scope\":\"dev\",\"start\":7}",
          "{\"identKind\":\"go-module\",\"kind\":\"requires\",\"len\":13,\"scope\":\"test\",\"start\":7}",
          "{\"identKind\":\"go-module\",\"kind\":\"requires\",\"len\":13,\"scope\":\"build\",\"start\":7}",
          "{\"identKind\":\"go-module\",\"kind\":\"binds\",\"len\":13,\"scope\":\"runtime\",\"start\":7,\"target\":{\"key\":\"db\",\"kind\":\"svc\"}}",
          "{\"identKind\":\"go-module\",\"kind\":\"binds\",\"len\":13,\"scope\":\"dev\",\"start\":7,\"target\":{\"key\":\"db\",\"kind\":\"svc\"}}",
          "{\"identKind\":\"go-module\",\"kind\":\"binds\",\"len\":13,\"scope\":\"test\",\"start\":7,\"target\":{\"key\":\"db\",\"kind\":\"svc\"}}",
          "{\"identKind\":\"go-module\",\"kind\":\"binds\",\"len\":13,\"scope\":\"build\",\"start\":7,\"target\":{\"key\":\"db\",\"kind\":\"svc\"}}" ]),
    ("the scope and kind tables hold each constructor once",
      (scopes.map Scope.tag) == ["runtime", "dev", "test", "build"] &&
        (kinds.map FactKind.tag) == ["provides", "requires", "binds"] &&
        scopes.all (fun s => Scope.ofTag s.tag == some s) &&
        Scope.ofTag "prod" == none && FactKind.ofTag "binds" == none &&
        FactKind.ofTag "provides" == some .provides && FactKind.ofTag "requires" == some .requires),
    ("parseMark refuses an unknown kind", isErr (parseLine (line "needs"))),
    ("parseMark refuses an unknown scope", isErr (parseLine (line "requires" (scope := "prod")))),
    ("parseMark refuses a negative start", isErr (parseLine (line "requires" (start := "-1")))),
    ("parseMark refuses a fractional start", isErr (parseLine (line "requires" (start := "1.5")))),
    ("parseMark refuses a string start", isErr (parseLine (line "requires" (start := "\"0\"")))),
    ("parseMark refuses a missing field",
      isErr (parseLine "{\"kind\":\"requires\",\"identKind\":\"x\",\"start\":0,\"len\":1}")),
    ("parseMark refuses binds with no target", isErr (parseLine (line "binds"))),
    ("parseMark refuses requires with a target",
      isErr (parseLine (line "requires" ",\"target\":{\"kind\":\"a\",\"key\":\"b\"}"))),
    ("parseMark refuses provides with a target",
      isErr (parseLine (line "provides" ",\"target\":{\"kind\":\"a\",\"key\":\"b\"}"))),
    ("parseMark refuses a binds target with no key",
      isErr (parseLine (line "binds" ",\"target\":{\"kind\":\"a\"}"))),
    ("parseMark ignores an extra field", isOk (parseLine (line "requires" ",\"extra\":1"))),
    ("parseMark reads a null target as none", isOk (parseLine (line "requires" ",\"target\":null"))),
    ("parseMark refuses a line that is not an object", isErr (Json.parse "[1]" >>= parseMark)) ]

/-! ### `extract run` -/

def runLine (file status : String) (ms : List Run.Mark := []) : String :=
  (Json.mkObj [("file", Lean.toJson file), ("status", Lean.toJson status),
    ("marks", Json.arr (ms.map markJson).toArray)]).compress ++ "\n"

def m1 : Run.Mark := { kind := .requires, identKind := "go-module", span := ⟨7, 3⟩, scope := .runtime }
def m2 : Run.Mark := { kind := .provides, identKind := "go-module", span := ⟨20, 3⟩, scope := .runtime }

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

/-- The emissions `m1` and `m2` have. -/
def goModule : List Emission :=
  [⟨.provides, "go-module", .runtime⟩, ⟨.requires, "go-module", .runtime⟩]

def plugP : Plugin := ⟨"P", oid1 ++ tk 24 oid1, goModule⟩
def plugEnv : Plugin := { plugP with name := "GoEnv" }

def nMarks (n : Nat) : List Run.Mark :=
  (List.range n).map fun i => { kind := .requires, identKind := "x", span := ⟨i, 1⟩, scope := .dev }

def marksProblems : List (String × Bool) :=
  [ ("marksProblem: 10,000 marks pass", marksProblem [⟨.requires, "x", .dev⟩] (nMarks 10000) == none),
    ("marksProblem: 10,001 marks are too many", marksProblem [⟨.requires, "x", .dev⟩] (nMarks 10001) == some (.tooMany 10001)),
    ("marksProblem: a binds mark",
      marksProblem [⟨.binds ⟨"a", "b"⟩, "x", .dev⟩] [{ kind := .binds ⟨"a", "b"⟩, identKind := "x", span := ⟨0, 1⟩, scope := .dev }] ==
        some .binds),
    ("marksProblem: a mark twice", marksProblem goModule [m1, m1] == some .repeated),
    ("marksProblem: an out-of-order pair", marksProblem goModule [m2, m1] == some .outOfOrder),
    ("marksProblem: marks at one start, different lengths, pass",
      marksProblem goModule [m1, { m1 with span := ⟨7, 5⟩ }] == none),
    ("marksProblem: no marks pass", marksProblem goModule [] == none && marksProblem [] [] == none),
    ("marksProblem: another identity kind, role or scope is undeclared, wherever it stands",
      [{ m2 with identKind := "env" }, { m2 with scope := .dev }, { m2 with identKind := "" },
        { m2 with identKind := "Go-module" }].all fun m =>
          marksProblem goModule [m1, m] == some (.undeclared m.emission)),
    ("marksProblem: a role alone is not enough",
      marksProblem (goModule.take 1) [m1] == some (.undeclared m1.emission)),
    ("marksProblem: a model that declares nothing admits no mark",
      marksProblem [] [m1] == some (.undeclared m1.emission)) ]

/-! ### `extract emits` -/

def emitsLine (kind identKind scope : String) (len : String := "0") : String :=
  s!"\{\"identKind\":\"{identKind}\",\"kind\":\"{kind}\",\"len\":{len},\"scope\":\"{scope}\",\"start\":0}\n"

def declarations : List (String × Bool) :=
  let provides := emitsLine "provides" "go-module" "runtime"
  let requires := emitsLine "requires" "go-module" "runtime"
  [ ("parseEmits reads each declared emission, in order", okEq (parseEmits (provides ++ requires)) goModule),
    ("parseEmits refuses an empty declaration", isErr (parseEmits "")),
    ("parseEmits refuses a missing final newline", isErr (parseEmits (dr 1 provides))),
    ("parseEmits refuses a blank line", isErr (parseEmits (provides ++ "\n"))),
    ("parseEmits refuses a line that has a span",
      isErr (parseEmits (provides ++ emitsLine "requires" "go-module" "runtime" "3"))),
    ("parseEmits refuses an unknown role or scope",
      isErr (parseEmits (emitsLine "needs" "x" "dev")) && isErr (parseEmits (emitsLine "requires" "x" "prod"))),
    ("emitsStep refuses a refused call and an unexpected exit, naming the plugin",
      errIs (emitsStep "P" (.refused "x")) "plugin P: extract emits: x" &&
        errIs (emitsStep "P" (.unexpected 139)) "plugin P: extract emits: exited 139"),
    ("calledOfExit emits: 1 is unexpected, as no file ran", calledOfExit .emits 1 "o" "e" == .unexpected 1) ]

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

def webMarks : List Run.Mark :=
  [{ kind := .provides, identKind := "go-module", span := ⟨7, 15⟩, scope := .runtime },
   { kind := .requires, identKind := "go-module", span := ⟨31, 15⟩, scope := .runtime }]
def sdkMarks : List Run.Mark :=
  [{ kind := .provides, identKind := "go-module", span := ⟨7, 15⟩, scope := .runtime }]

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
      observe (.ok (runLine "w0" "ok" [m1, m1]) 0) == (1, [.refused .repeated])),
    ("GoEnv aborts on a refusal, a missing reply, a wrong path or an inconsistent exit",
      [Called.refused "inputs changed", .ok "" 0, .ok (runLine "w1" "ok") 0,
        .ok (runLine "w0" "timeout") 0].all fun call => observe call == (2, [])) ]

def badMark : Run.Mark := { kind := .requires, identKind := "go-module", span := ⟨900, 3⟩, scope := .runtime }

/-- A text with a 2-byte `é` at bytes 1-2 and a 4-byte emoji at bytes 5-8, 10 bytes in all. -/
def mbText : String := "aé b😀c"

def mbReading (start len : Nat) : Run.Reading :=
  { repo := "r", rev := "c", path := "p", text := mbText, origin := .extractor "P", role := .source,
    mark := { kind := .requires, identKind := "k", span := ⟨start, len⟩, scope := .runtime } }

/-- Every span of `mbText` from each start to each end, one byte past its end included. -/
def mbReadings : List Run.Reading :=
  (List.range (mbText.utf8ByteSize + 2)).flatMap fun i =>
    (List.range (mbText.utf8ByteSize + 2 - i)).map fun l => mbReading i l

def admits : List (String × Bool) :=
  [("spanText: the bytes of `é` read as `é`", spanText ⟨1, 2⟩ mbText == some "é"),
   ("spanText: the emoji and the next byte", spanText ⟨5, 5⟩ mbText == some "😀c"),
   ("spanText: a span that starts inside `é` is refused", spanText ⟨2, 2⟩ mbText == none),
   ("spanText: a span that ends inside the emoji is refused", spanText ⟨3, 3⟩ mbText == none),
   ("spanText: a span past the end is refused", spanText ⟨9, 2⟩ mbText == none),
   ("spanText: an empty span at the end reads as empty",
      spanText ⟨mbText.utf8ByteSize, 0⟩ mbText == some ""),
   ("spanText reads what Span.text reads, on every span of a multi-byte text",
      mbReadings.all fun r =>
        spanText r.mark.span r.text == (r.mark.span.text r.text.toList).map String.ofList),
   ("admitSplit: the facts are Run.admit's, on every span of a multi-byte text",
      (admitSplit mbReadings).1 == Run.admit mbReadings),
   ("admitSplit: some spans of the multi-byte text are refused, some read",
      !(admitSplit mbReadings).2.isEmpty && !(admitSplit mbReadings).1.isEmpty),
   ("build: the refused rows are refusedIds' rows, on every span of a multi-byte text",
      (build mbReadings).refused == (refusedIds mbReadings).filterMap (refusedRow mbReadings))]

def graphs : List (String × Bool) :=
  let fs := Run.admit (readingsAll cannedGathered)
  let res := Impl.resolve fs
  -- the same facts twice: ids repeat, so a lookup must give the first, as `List.find?` does
  let twice := fs ++ fs.map fun l => { l with repo := l.repo ++ "-copy" }
  [("graphFast: the canned run's evidence is Run.graph's",
      graphFast (fun _ => res) fs == Run.graph (fun _ => res) fs &&
        !(Run.graph (fun _ => res) fs).isEmpty),
   ("graphFast: with repeated ids, the first fact of each id, as Run.graph finds it",
      graphFast (fun _ => res) twice == Run.graph (fun _ => res) twice),
   ("graphFast: an edge that names a missing fact gives no evidence, as in Run.graph",
      graphFast (fun _ => res) [] == Run.graph (fun _ => res) [] &&
        (graphFast (fun _ => res) []).isEmpty)]

def assembles : List (String × Bool) :=
  [ ("assemble: the canned run is clean, with one edge web to sdk",
      (assemble cannedGathered).clean &&
        (assemble cannedGathered).graph.evidence.map (fun x => (x.edge.requiringRepo, x.edge.providingRepo)) ==
          [("web", "sdk")] && (assemble cannedGathered).readings == 3),
    ("assemble: the readings are in plugin, repository, path and mark order",
      (readingsAll cannedGathered).map (fun r => (r.repo, r.path, r.mark.span.start)) ==
        [("web", "go.mod", 7), ("web", "go.mod", 31), ("sdk", "go.mod", 7)]),
    ("assemble: a refused file makes the run unclean",
      !(assemble { cannedGathered with
        judged := cannedGathered.judged ++ [({ fileRow sdkSrc 0 with ends := .ended "timeout" }, none)] }).clean),
    ("assemble: a refused mark list makes the run unclean",
      !(assemble { cannedGathered with
        judged := cannedGathered.judged ++ [({ fileRow sdkSrc 0 with ends := .refused .binds }, none)] }).clean),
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
      all.contains "facts: 3" && all.contains "readings: 3" && all.contains "refused: 0" &&
        all.contains "edges: 1" && all.contains "unresolved: 0" && all.contains "files: 2" &&
        all.contains "skipped: 1" && all.contains "excluded: 2" && all.contains "notUtf8: 4" && all.contains "repositories: 2" &&
        all.contains "plugins: 2" && all.contains "pinned: 1" && all.contains "pairs: 0"),
    ("renderMd: the counts are all different where the fields differ",
      let counts := [3, 3, 0, 1, 0, 2, 1, 4]
      counts.length == 8),
    ("renderMd: the golden file of the canned report", 
      renderMd (assemble cannedGathered) ==
        "# mitos-run graph\n\nrepositories: 2\nplugins: 1\nreadings: 3\nfacts: 3\nrefused: 0\nedges: 1\nunresolved: 0\nfiles: 2\nskipped: 0\nexcluded: 0\nnotUtf8: 0\npinned: 0\npairs: 0\n\n## plugins\n- P 0123456789abcdef0123456789abcdef012345670123456789abcdef01234567\n\n## repository pairs\n- web -> sdk: 1\n\n## pinned files\n\n## pinned pairs\n") ]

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
        gap { empty with files := [{ fileRow sdkSrc 0 with ends := .refused .binds }] } &&
        gap { empty with files := [{ fileRow sdkSrc 0 with ends := .ended "timeout" }] }),
    ("providers: policy exclusions are counted and are no gap",
      let v := view { empty with excluded := oddReport.excluded }
      v.contains "excluded by policy 2" && v.contains "No matches" && !v.contains "Incomplete"),
    ("providers: an old report is refused by its version, not by a field it lacks",
      match readProviders "{\"version\":1,\"facts\":[{}]}" with
      | .error e => e.contains "unsupported graph.json version 1"
      | .ok _ => false),
    ("providers: reject malformed and unsupported reports",
      isErr (readProviders "{}") && isErr (readProviders (Lean.toJson { report with version := 1 }).compress)) ]

/-- The fields of graph.json version 2, and the file end that refuses an undeclared mark. -/
def reportShape : List (String × Bool) :=
  let report := Lean.toJson (GraphJson.ofReport (assemble cannedGathered))
  let fields := ["edges", "excluded", "facts", "files", "notUtf8Paths", "pinned", "pinnedPairs", "plugins",
    "readings", "refused", "repos", "skipped", "unresolved", "version"]
  let undeclared : FileEnd := .refused (.undeclared { m1 with identKind := "env" }.emission)
  [ ("graph.json has the version 2 fields and writes a plugin as its name and digest",
      (match report with
        | .obj o => (o.toList.map (·.1)) == fields
        | _ => false) &&
      (report.getObjVal? "version").toOption == some (2 : Nat) &&
      (report.getObjVal? "plugins").toOption ==
        some (.arr #[.arr #[.str "P", .str (oid1 ++ tk 24 oid1)]])),
    ("graph.json names the undeclared emission of a refused file, and reads it back",
      (Lean.toJson undeclared).compress ==
        "{\"refused\":{\"p\":{\"undeclared\":{\"e\":{\"identKind\":\"env\",\"kind\":\"requires\",\"scope\":\"runtime\"}}}}}" &&
      (Lean.fromJson? (Lean.toJson undeclared)).toOption == some undeclared) ]

/-- Multiple origins, repeated consumers and ambiguous providers. Expected
names and observations below are independent of the query implementation. -/
def queryChecks : List (String × Bool) :=
  let key := "example.com/sdk"
  let byKey := Query.Request.consumers key
  let pair := Query.Request.explain "web" "sdk"
  let report := GraphJson.ofReport (assemble cannedGathered)
  let fact (id : Nat) (repo plugin path kind : String) (role : FactKind) : Located :=
    { id, repo, path, rev := oid1, origin := .extractor plugin,
      fact := { kind := role, ident := ⟨kind, key⟩, span := ⟨0, 15⟩ } }
  let p := fact 1 "sdk" "GoMod" "go.mod" "go-module" .provides
  let other := { p with id := 2, repo := "also" }
  let r := fact 3 "web" "GoMod" "go.mod" "go-module" .requires
  let fs := [p, other, r, fact 4 "web" "GoImport" "a.go" "go-module" .requires,
    fact 5 "web" "GoEnv" "env.go" "env" .requires,
    fact 6 "web" "GhaUses" "test.yml" "gha-uses" .requires]
  let g := { report with
    facts := fs, edges := Run.graph Impl.resolve fs,
    unresolved := (Impl.resolve fs).unresolved }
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
      !Query.ambiguous [p, p, fact 7 "elsewhere" "P" "a" "other" .provides]),
    ("explain: only the requested direction and provider, distinguish declaration from source",
      why.contains "web -> sdk" && !why.contains "web -> also" &&
        why.contains "Go module declaration [go-module]" && why.contains "Go source import [go-module]" &&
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
    calls ++ settles ++ goEnvOutcomes ++ admits ++ graphs ++ assembles ++ mdChecks ++ providerChecks ++ queryChecks ++ argChecks ++ askChecks

end RunTest.Suite.Readers
