module

public import MitosGate.Accept
public import MitosGate.Corpus
public import MitosGate.Worker
public import MitosGateTest.Suite
meta import MitosGateTest.Suite

@[expose] public section

/-!
Gate 7's pure part (P3-006, #667): the corpus reader, the compare and the per-case stop of
`MitosGate.Corpus`, on fixtures and on the five corpora of `examples/acme`. Gate 7's run of a plugin
is pinned by the cheat cases `corpus_*` and `runtime_diverges`, and by `accept --all`. No check here
asserts a time.
-/

namespace MitosGateTest.Suite.Corpus

open MitosGate MitosGate.Corpus
open System (FilePath)

/-! ### Fixtures -/

def ok {α : Type} (r : Except String α) : Bool := r.isOk

def pins (rows : List String) : String := pinsHeader ++ "\n" ++ String.join (rows.map (· ++ "\n"))
def expectedText (rows : List String) : String :=
  expectedHeader ++ "\n" ++ String.join (rows.map (· ++ "\n"))
def triageText (rows : List String) : String :=
  triageHeader ++ "\n" ++ String.join (rows.map (· ++ "\n"))

def dir : String := "Models/ToyRequire/Corpus/"

/-- A corpus with case `deps` and the given tables, plus `extra` files. -/
def corpus (p e t : String) (extra : List (String × String) := []) : List (String × String) :=
  [(dir ++ "pins.tsv", p), (dir ++ "expected.tsv", e), (dir ++ "triage.tsv", t),
   (dir ++ "cases/deps", "require left-pad\nrequire is-even\n")] ++ extra.map fun (r, s) => (dir ++ r, s)

def depsPin : String := "deps\tdeps.toy\t-\t-\t-"
def good : List (String × String) :=
  corpus (pins [depsPin]) (expectedText ["deps\ttoy\tname=left-pad"]) (triageText [])

def why (r : Except String α) : String := match r with | .error e => e | .ok _ => ""

def tables : CheckM Unit := do
  let t := fun (s : String) => MitosTable.tableMin expectedHeader 3 s
  expectEq "table: a header-only file has no row" (t (expectedHeader ++ "\n")).toOption (some [])
  expectEq "table: rows of one and of two fields" (t (expectedText ["a\ttoy\tn=k", "a\ttoy\tn=k\tv=1"])).toOption
    (some [["a", "toy", "n=k"], ["a", "toy", "n=k", "v=1"]])
  expect "table: no final newline" (!ok (t (expectedHeader ++ "\na\ttoy\tn=k")))
  expect "table: an empty line" (!ok (t (expectedHeader ++ "\n\n")))
  expect "table: a wrong header" (!ok (t "# case\tkind\n"))
  expect "table: a CRLF file" (!ok (t (expectedHeader ++ "\r\na\ttoy\tn=k\r\n")))
  expect "table: 2 cells where 3 are needed" (!ok (t (expectedText ["a\ttoy"])))
  expect "table: a line twice" (!ok (t (expectedText ["a\ttoy\tn=k", "a\ttoy\tn=k"])))
  expect "table: an empty text" (!ok (t ""))
  expect "table: a pin of 4 cells" (!ok (MitosTable.table pinsHeader 5 (pins ["a\tb\tc\td"])))

def decoders : CheckM Unit := do
  for c in ["", ".x", "..", "a/b", "é"] do
    expect s!"a pin refuses the case name `{c}`" (!ok (Pin.ofCells [c, "p", "-", "-", "-"]))
  expect "a pin refuses a path with NUL" (!ok (Pin.ofCells ["a", "x\x00y", "-", "-", "-"]))
  expectEq "an expected row keeps each field, and all of a text after the first `=`"
    (ExpectedRow.ofCells ["a", "toy", "n=k=v", "e="]).toOption
    (some ⟨"a", ⟨"toy", [("n", "k=v"), ("e", "")]⟩⟩)
  for (what, cells) in [("an empty type", ["a", "", "n=k"]), ("no field", ["a", "toy"]),
      ("a field with no `=`", ["a", "toy", "n=k", "v"]),
      ("a field with no name", ["a", "toy", "=k"])] do
    expect s!"an expected row refuses {what}" (!ok (ExpectedRow.ofCells cells))
  expect "a triage row refuses direction both"
    (!ok (TriageRow.ofCells ["a", "both", "#1", "toy", "n=k"]))
  expect "a triage row refuses no field" (!ok (TriageRow.ofCells ["a", "missing", "#1", "toy"]))
  for n in ["#", "x1", ""] do
    expect s!"a triage row refuses the issue `{n}`"
      (!ok (TriageRow.ofCells ["a", "missing", n, "toy", "n=k"]))
  for n in ["#985", "997"] do
    expect s!"a triage row takes the issue `{n}`"
      (ok (TriageRow.ofCells ["a", "missing", n, "toy", "n=k"]))

def layout : CheckM Unit := do
  expect "read accepts a corpus of one case" (ok (read dir good)) (why (read dir good))
  for f in ["pins.tsv", "expected.tsv", "triage.tsv"] do
    expect s!"read refuses a corpus with no {f}"
      (!ok (read dir (good.filter (·.1 != dir ++ f))))
  expect "read refuses a pins.tsv with no case"
    (!ok (read dir (corpus (pins []) (expectedText []) (triageText []))))
  expect "read refuses a case pinned twice" (!ok (read dir
    (corpus (pins [depsPin, "deps\tother.toy\t-\t-\t-"]) (expectedText []) (triageText []))))
  let missing := read dir (corpus (pins [depsPin, "gone\tgone.toy\t-\t-\t-"]) (expectedText [])
    (triageText []))
  expectEq "read refuses a pinned case it does not hold" (why missing)
    s!"case gone: pins.tsv names it, and {dir}cases/gone is missing"
  for (what, f) in [("an unpinned cases/x", "cases/x"),
      ("licences/x/LICENSE of an unpinned case", "licences/x/LICENSE"),
      ("licences/deps/COPYING", "licences/deps/COPYING"),
      ("a nested licences/deps/a/LICENSE", "licences/deps/a/LICENSE"), ("a stray notes.txt", "notes.txt")] do
    expect s!"read refuses {what}" (!ok (read dir (good ++ [(dir ++ f, "")])))
  for f in [".gitattributes", "licences/deps/LICENSE", "licences/deps/NOTICE"] do
    expect s!"read accepts {f}" (ok (read dir (good ++ [(dir ++ f, "")])))
  expect "read refuses an expected row of an unpinned case" (!ok (read dir
    (corpus (pins [depsPin]) (expectedText ["x\ttoy\tn=k"]) (triageText []))))
  expect "read refuses a triage row of an unpinned case" (!ok (read dir
    (corpus (pins [depsPin]) (expectedText []) (triageText ["x\tmissing\t#1\ttoy\tn=k"]))))
  let shifted := good.map fun (p, s) => (p.replace "Models/ToyRequire/" "Models/ToyRequireX/", s)
  expect "read does not take Models/ToyRequireX/Corpus/ for Models/ToyRequire/Corpus/"
    (!ok (read dir shifted))
  expectEq "corpusDir of Models.ToyRequire" (corpusDir "Models.ToyRequire") "Models/ToyRequire/Corpus/"
  expectEq "corpusDir of Models.A.B" (corpusDir "Models.A.B") "Models/A/B/Corpus/"
  expectEq ("the worker build binds each ir copy writable after core's read-only packages, " ++
      "and the shared build of core read-only")
    (buildArgv "/d" ⟨"/p", "/k"⟩ [("mathlib", "/s/mathlib")])
    #["--dev-bind", "/", "/", "--ro-bind", "/p", "/d/packages",
      "--bind", "/s/mathlib", "/d/packages/mathlib/.lake/build/ir",
      "--ro-bind", "/k", "/d/core", "--ro-bind", "/k", "/k",
      "--ro-bind", "/d/.lake/package-overrides.json", "/d/.lake/package-overrides.json",
      "--ro-bind", "/d/.lake/config", "/d/.lake/config", "--unshare-net", "--",
      "lake", "build", "worker"]

  expectEq "the copy-on-write build only overlays package IR, keeping core and Lake state read-only"
    (buildArgv "/d" ⟨"/p", "/k"⟩ [("a", "/p/a/.lake/build/ir"), ("b", "/p/b/.lake/build/ir")] true)
    #["--dev-bind", "/", "/", "--ro-bind", "/p", "/d/packages",
      "--overlay-src", "/p/a/.lake/build/ir", "--tmp-overlay", "/d/packages/a/.lake/build/ir",
      "--overlay-src", "/p/b/.lake/build/ir", "--tmp-overlay", "/d/packages/b/.lake/build/ir",
      "--ro-bind", "/k", "/d/core", "--ro-bind", "/k", "/k",
      "--ro-bind", "/d/.lake/package-overrides.json", "/d/.lake/package-overrides.json",
      "--ro-bind", "/d/.lake/config", "/d/.lake/config", "--unshare-net", "--",
      "lake", "build", "worker"]

def kp (s : String) : Seen := ⟨"toy", [("name", s)]⟩
def sample : Case :=
  { pin := ⟨"deps", "deps.toy", "-", "-", "-"⟩, text := "",
    expected := [kp "left-pad", kp "is-even"], missing := [], extra := [] }

def compare : CheckM Unit := do
  expectEq "findings: honest output" (findings sample [kp "left-pad", kp "is-even"]) []
  expectEq "findings: one missing observation" (findings sample [kp "left-pad"])
    [.missing "deps" (kp "is-even")]
  expectEq "findings: one extra observation, emitted twice, reported once"
    (findings sample [kp "left-pad", kp "is-even", kp "x", kp "x"]) [.extra "deps" (kp "x")]
  expectEq "findings: a used missing line and a used extra line"
    (findings { sample with missing := [kp "is-even"], extra := [kp "x"] } [kp "left-pad", kp "x"]) []
  expectEq "findings: a missing line whose observation is emitted"
    (findings { sample with missing := [kp "is-even"] } [kp "left-pad", kp "is-even"])
    [.stale "deps" .missing (kp "is-even")]
  expectEq "findings: a missing line whose observation is not expected"
    (findings { sample with missing := [kp "right-pad"] } [kp "left-pad", kp "is-even"])
    [.stale "deps" .missing (kp "right-pad")]
  expectEq "findings: an extra line whose observation is not emitted"
    (findings { sample with extra := [kp "x"] } [kp "left-pad", kp "is-even"])
    [.stale "deps" .extra (kp "x")]
  expectEq "findings: an extra line whose observation is expected"
    (findings { sample with extra := [kp "is-even"] } [kp "left-pad", kp "is-even"])
    [.stale "deps" .extra (kp "is-even")]
  expectEq "findings: one observation in both directions, emitted: the missing line is stale"
    (findings { sample with expected := [kp "x"], missing := [kp "x"], extra := [kp "x"] } [kp "x"])
    [.stale "deps" .missing (kp "x"), .stale "deps" .extra (kp "x")]
  expectEq "findings: ToyRequire's twice case, two observations with one text"
    (findings { sample with expected := [kp "left-pad"] } [kp "left-pad", kp "left-pad"]) []

/-- `paths.tsv`: the reader, and the compare of its rows with a model's answers. -/
def paths : CheckM Unit := do
  let at' := fun (t : String) => readPaths dir (good ++ [(dir ++ "paths.tsv", t)])
  let text := fun (rows : List String) =>
    pathsHeader ++ "\n" ++ String.join (rows.map (· ++ "\n"))
  let two := text ["deps.toy\tsource", "vendor/deps.toy\tvendored"]
  expectEq "readPaths reads the rows in order" (at' two).toOption
    (some [⟨"deps.toy", .source⟩, ⟨"vendor/deps.toy", .vendored⟩])
  expect "read accepts the table beside the cases" (ok (read dir (good ++ [(dir ++ "paths.tsv", two)])))
  expect "readPaths refuses a corpus with no paths.tsv" (!ok (readPaths dir good))
  for (what, rows) in [("no row", []), ("an unknown class", ["deps.toy\tvendor"]),
      ("a row twice", ["deps.toy\tsource", "deps.toy\tsource"]), ("an empty path", ["\tsource"]),
      ("a third cell", ["deps.toy\tsource\tx"])] do
    expect s!"readPaths refuses {what}" (!ok (at' (text rows)))
  let rows : List PathRow := [⟨"deps.toy", .source⟩, ⟨"vendor/deps.toy", .vendored⟩]
  expectEq "misclassified: the honest answers" (misclassified rows [.source, .vendored]) []
  expectEq "misclassified: an excluded path read as source" (misclassified rows [.source, .source])
    [(⟨"vendor/deps.toy", .vendored⟩, .source)]

def mark (s l : Nat) : Worker.Mark := ⟨"toy", [⟨"name", s, l⟩]⟩

def stops : CheckM Unit := do
  let text := "require left-pad\nrequire is-even\n"
  let statuses : List (Worker.Status × Bool) :=
    [(.timeout, true), (.exited 134, true), (.inputTooLarge, true), (.outputTooLarge, true),
     (.badOutput "x", true), (.refused [.root], false)]
  for (s, judged) in statuses do
    match emitted text ⟨s, #[]⟩ with
    | .error st@(.ended _) => expectEq s!"status {s.tag} stops the case, judged {judged}" st.judged judged
    | _ => expect s!"status {s.tag} stops the case" false
  expectEq "marks on deps give left-pad and is-even"
    ((emitted text ⟨.ok, #[mark 8 8, mark 25 7]⟩).toOption)
    (some [kp "left-pad", kp "is-even"])
  expect "a span past the end stops the case"
    (match emitted text ⟨.ok, #[mark 30 10]⟩ with | .error (.unread _) => true | _ => false)
  expectEq "a second field, a type and a name are each part of what is compared"
    (findings sample [kp "left-pad", ⟨"toy", [("name", "is-even"), ("v", "1")]⟩, ⟨"toy2", [("name", "is-even")]⟩,
      ⟨"toy", [("nam", "is-even")]⟩]).length 4
  let cs := [Case.of ⟨"a", "a.toy", "-", "-", "-"⟩ "" [] [], Case.of ⟨"b", "b.txt", "-", "-", "-"⟩ "" [] []]
  expectEq "notRead: every path read" ((notRead cs [.source, .test]).map (·.pin.case)) []
  expectEq "notRead: one path that is no kind of file the model reads"
    ((notRead cs [.source, .other]).map (·.pin.case)) ["b"]
  expectEq "notRead: one path the policy excludes"
    ((notRead cs [.vendored, .generated]).map (·.pin.case)) ["a"]
  expect "buildJudged: an error in WorkerMain.lean"
    (buildJudged "error: ./WorkerMain.lean:12:4: Unknown constant `Models.ToyRequire.classify`")
  expect "buildJudged: a link error" (!buildJudged "ld.lld: error: undefined symbol: foo")
  expect "buildJudged: a bwrap failure" (!buildJudged "bwrap: Creating new namespace failed")

/-- Each corpus of `examples/acme`: `read` accepts it, and its triage lines are consistent: the
expected keys less the missing lines, plus the extra lines, give no finding. -/
def acme (ctx : Context) : CheckM Unit := do
  let files ← Accept.modelFiles (ctx.root / "examples" / "acme")
  let data := (files.filter fun (p, _) => !Accept.isModule p).toList
  let want : List (String × Nat) :=
    [("DeployBinding", 83), ("GhaUses", 15), ("GoEnv", 17), ("GoGrpcClient", 34),
      ("GoGrpcConn", 44), ("GoGrpcServer", 43), ("GoGrpcStub", 15), ("GoImport", 13),
      ("GoMod", 8), ("LeanImport", 31), ("ProtoRpc", 17), ("ToyRequire", 8)]
  for (m, n) in want do
    let classes := readPaths (corpusDir s!"Models.{m}") data
    expect s!"the {m} corpus has a paths.tsv that reads" (ok classes) (why classes)
    match read (corpusDir s!"Models.{m}") data with
    | .error e => expect s!"the {m} corpus reads" false e
    | .ok cs =>
      expectEq s!"the {m} corpus has {n} cases" cs.length n
      for c in cs do
        let emitted := (c.expected.filter (· ∉ c.missing)) ++ c.extra
        expectEq s!"{m} case {c.pin.case}: its triage lines are consistent" (findings c emitted) []

def run (ctx : Context) : CheckM Unit := do
  tables
  decoders
  layout
  paths
  compare
  stops
  acme ctx

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.Corpus
