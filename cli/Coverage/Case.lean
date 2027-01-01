module

public import Cli.Case.Words
public import Coverage.C
public import Coverage.Edit
public import Coverage.Grpc
public import Coverage.Http
public import Coverage.LeanJudge
import all Cli.Case.Words

public section

/-!
# A case: a small program, and whether it really gets from `start` to `target`

A case is one text (`Cli/Case/Text.lean`). Its file `case` has one row in each line:

    form: <text>        what kind of code it is
    true: yes           the program gets to `target`, or `no`
    truth: hand         a person decided that, because the program cannot show it. It can be left out
    truth: change       only in `lean/`: with another number for `target`, `start` is another one or does not compile
    start: <name>       another function than `start`. It can be left out
    target: <name>      a longer name than `target`, such as `A.target`. It can be left out
    same: <name>        the method of an interface that counts as one with `target`. It can be left out
    compile: yes        a form of TypeScript that Node cannot run by only taking out the types, such as a decorator. It can be left out
    cause: <id>         why `mitos` cannot do it: a row of `causes.tsv`. It can be left out
    issue: #<number>    can be left out. Not needed next to a cause that has it
    asks: name          in `go-uses/`, `go-tests/` and `ts-uses/`: `start` uses `target` if only another name for it is an error there. Then `mitos uses target` is
                        asked, and else `mitos uses target --signature`. It can be left out
    note: <text>        can be left out
-/

namespace Coverage
open Cli.Case (File)

/-- What decides if `start` leads to `target`. A program stands with its arguments. -/
inductive Judge where
  /-- This program prints `HIT`. -/
  | run (program : (start target : String) → String × Array String)
  /-- This compiler finds an error in `start` when `target` changes (`Coverage/Edit.lean`), and `mitos uses` is asked. `parameter` is one that nobody uses. -/
  | edit (compiler : String × Array String) (parameter : String)

private def go : List File := [⟨"go.mod", ["module a", "", "go 1.23"]⟩, ⟨"mitos.toml", ["use = [\"grpc\"]"]⟩]

private def ts : List File := [⟨"package.json", ["{\"type\": \"module\"}"]⟩, ⟨"mitos.toml", ["use = [\"grpc\"]"]⟩,
  ⟨"tsconfig.json", ["{\"compilerOptions\": {\"strict\": true, \"target\": \"es2022\", \"module\": \"nodenext\", \"noEmit\": true, \"allowImportingTsExtensions\": true}}"]⟩]

/-- npm keeps the compiler in its own cache. It is the version that the reader of `mitos` has. -/
private def tsc (options : Array String) : String × Array String :=
  ("npm", #["exec", "--yes", "--package=typescript@6.0.3", "--", "tsc", "--pretty", "false", "--skipLibCheck"] ++ options)

/-- Compile a case in TypeScript, and then run it. What the compiler wrote goes away again, so `mitos` never sees it. -/
private def compiled : String × Array String :=
  let (npm, args) := tsc #["--noEmit", "false", "--allowImportingTsExtensions", "false", "--rewriteRelativeImportExtensions", "--jsx", "react", "--outDir", ".out"]
  ("bash", #["-c", "\"$@\" && node .out/a.js; code=$?; rm -rf .out; exit $code", "compiled", npm] ++ args)

/-- `def target : Nat := 7` gets another number in a copy. `start` needs it if `A.lean` then does not compile, or if the program `o` prints something else. -/
private def changed : String × Array String := ("bash", #["-c", "set -e
lake build
value() { if [ -e O.lean ]; then lake build o >&2 && .lake/build/bin/o; else lake build +A >&2; fi; }
was=$(value)
cp -r . ../changed && cd ../changed
where=$(grep -rlx --include=*.lean 'def target : Nat := 7' .)
sed -i 's/^def target : Nat := 7$/def target : Nat := 8/' $where
if now=$(value 2> /dev/null) && [ \"$now\" = \"$was\" ]; then echo the same; else echo HIT; fi"])

/-- Start the server in Go, and then run `web/page.ts` against it. In a browser a path without a host goes to the server of the page, so `fetch` gets one here. That is no
file, since `mitos` would read it. `serve` in `Coverage/Http.lean` prints the address. -/
private def visited : String × Array String := ("bash", #["-c", "set -e
go build -o .out/server .
.out/server > .out/said 2>&1 &
trap 'kill $! 2> /dev/null; rm -rf .out' EXIT
for i in $(seq 200); do grep -q ^http .out/said && break; sleep 0.05; done
ORIGIN=$(grep -m1 ^http .out/said) node --no-warnings --import 'data:text/javascript,const f = fetch; globalThis.fetch = (u, o) => f(new URL(u, process.env.ORIGIN), o)' web/page.ts
cat .out/said"])

/-- A language that a case can be in. Its name is the folder of the case. -/
structure Language where
  name : String
  /-- The files that a case gets if it has none with this name. -/
  common : List File
  judge : Judge

/-- What `mitos` is asked about a case, as words. The second question goes the other way. -/
def Language.questions (l : Language) : String × String := match l.judge with
  | .run _ => ("ask start --to target", "ask target --back")
  | .edit .. => ("ask start --direct", "uses target")

def languages : List Language := [
  { name := "go", common := go, judge := .run fun _ _ => ("go", #["run", "."]) },
  { name := "ts", common := ts, judge := .run fun _ _ => ("node", #["--no-warnings", "a.ts"]) },
  { name := "c", common := cFiles, judge := .run fun _ _ => built " *.c" },
  { name := "cpp", common := cppFiles, judge := .run fun _ _ => built " --driver-mode=g++ -std=c++20 *.cpp" },
  { name := "c-uses", common := [⟨"mitos.toml", ["use = [\"grpc\"]"]⟩], judge := .edit (checked "") "int _" },
  { name := "cpp-uses", common := [⟨"mitos.toml", ["use = [\"grpc\"]"]⟩, ⟨"compile_flags.txt", ["-std=c++20"]⟩], judge := .edit (checked " -std=c++20") "int _" },
  { name := "go-grpc", common := ⟨"mitos.toml", ["use = [\"grpc\"]"]⟩ :: grpcFiles, judge := .run fun _ _ => ("go", #["run", "."]) },
  { name := "http", common := go ++ ts.filter (·.path != "mitos.toml") ++ httpFiles, judge := .run fun _ _ => visited },
  { name := "go-uses", common := go, judge := .edit ("go", #["build", "-gcflags=-e", "-o", "/dev/null", "./..."]) "_ int" },
  -- `go build` leaves out tests, and `go vet` stops at the first error. No test runs, but `TestMain` does.
  { name := "go-tests", common := go, judge := .edit ("go", #["test", "-run", "^$", "-vet=off", "-gcflags=-e", "./..."]) "_ int" },
  { name := "ts-uses", common := ts, judge := .edit (tsc #[]) "_: number" },
  { name := "lean", judge := .run fun start target => ("bash", #["-c", "lake build && printf %s \"$0\" | START=\"$1\" TARGET=\"$2\" lake env lean --stdin", leanJudge, start, target])
    common := [⟨"lakefile.toml", ["name = \"a\"", "defaultTargets = [\"A\"]", "", "[[lean_lib]]", "name = \"A\""]⟩, ⟨"lean-toolchain", [Lean.toolchain]⟩,
      ⟨".gitignore", [".lake/"]⟩, ⟨"mitos.toml", ["use = [\"lean\"]"]⟩] }]

structure Case where
  /-- The folder and the file, such as `go/closure`. -/
  name : String
  language : Language
  form : String
  /-- Whether the program gets to `target`. -/
  gets : Bool
  /-- A person says so, and the program shows nothing. -/
  hand : Bool
  /-- Whether `gets` is known before the program runs. It is not for a program that a seed made. -/
  decided : Bool := true
  start : String
  target : String
  same : Option String
  cause : Option String
  /-- Only another name for `target` counts, and no other signature. -/
  byName : Bool
  issue : Option String
  files : List File
  /-- So no file is written outside of the folder of the case. -/
  inside : ∀ f ∈ files, Cli.Case.pathFits f.path

/-- Where a path leads to, one part after the other. -/
def step (folder : List String) (part : String) : List String :=
  if part == ".." then folder.dropLast else if part == "" || part == "." then folder else folder ++ [part]

private theorem lower {p : String} (h : p.toList.map Char.toLower = p.toList) : p.toLower = p :=
  String.toList_inj.1 (by simp [String.toLower, String.toList_map, h])

private theorem step_fits {p : String} (h : (!["", ".", "..", ".git"].contains p.toLower) = true) (folder : List String) :
    step folder p = folder ++ [p] := by
  have h1 : p ≠ ".." := by rintro rfl; rw [lower (by decide)] at h; exact absurd h (by decide)
  have h2 : p ≠ "" := by rintro rfl; rw [lower (by decide)] at h; exact absurd h (by decide)
  have h3 : p ≠ "." := by rintro rfl; rw [lower (by decide)] at h; exact absurd h (by decide)
  simp [step, h1, h2, h3]

/-- **A file of a case is below its folder,** at each part of its path. -/
theorem Case.stays (c : Case) {f : File} (hf : f ∈ c.files) (folder : List String) {front back : List String}
    (h : f.path.splitOn "/" = front ++ back) : front.foldl step folder = folder ++ front := by
  have fits := c.inside f hf
  simp only [Cli.Case.pathFits, h, List.all_append, Bool.and_eq_true] at fits
  replace fits := fits.1
  clear h
  induction front generalizing folder with
  | nil => simp
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at fits
    simp [step_fits fits.1, ih _ fits.2]

private def known := ["form", "true", "truth", "start", "target", "same", "asks", "compile", "cause", "issue", "note"]

/-- The rows of the file `case`. A row that is misspelled or there twice is an error, since it would change the case without a word. -/
def rowsOf (lines : List String) : Except String (List (String × String)) :=
  (lines.filter (· != "")).foldlM (init := []) fun rows l => do
    let key := (l.takeWhile (· != ':')).copy
    let value := (l.drop (key.length + 1)).trimAscii.copy
    unless known.contains key do throw s!"the row `{l}` does not start with one of {", ".intercalate known}"
    if rows.any (·.1 == key) then throw s!"the row `{key}` is there twice"
    if value == "" then throw s!"nothing stands after `{key}:`"
    return rows ++ [(key, value)]

/-- `name` is the folder and the file without `.txt`. -/
def readCase (name text : String) : Except String Case := do
  let folder := (name.splitOn "/").headD ""
  let some language := languages.find? (·.name == folder)
    | throw s!"no language has the folder {folder}. There are {", ".intercalate (languages.map (·.name))}"
  let some fs := Cli.Case.parse text | throw "it has text before the first line `== <file>`"
  if let some f := fs.find? fun f => (fs.filter (·.path == f.path)).length > 1 then throw s!"the file {f.path} is there twice"
  let some about := fs.find? (·.path == "case") | throw "it has no file `case`"
  let rows ← rowsOf about.lines
  let need (key : String) : Except String String := match rows.lookup key with
    | some v => pure v
    | none => throw s!"the file `case` has no row `{key}`"
  let gets ← match ← need "true" with
    | "yes" => pure true
    | "no" => pure false
    | v => throw s!"`true: {v}` is neither yes nor no"
  let hand ← match rows.lookup "truth" with
    | none => pure false
    | some "hand" => pure true
    | some "change" => if folder == "lean" then pure false else throw "`truth: change` is only for a case in lean/"
    | some v => throw s!"`truth: {v}` can only be hand or change. Without this row the program decides"
  let byName ← match rows.lookup "asks", language.judge with
    | none, _ => pure false
    | some "name", .edit .. => pure true
    | some v, _ => throw s!"`asks: {v}` can only be name, and only in go-uses/, go-tests/ and ts-uses/"
  let judge ← match rows.lookup "compile" with
    | none => pure (if rows.lookup "truth" == some "change" then .run fun _ _ => changed else language.judge)
    | some "yes" => if folder == "ts" then pure (.run fun _ _ => compiled) else throw s!"`compile: yes` is only for a case in ts/"
    | some v => throw s!"`compile: {v}` can only be yes. Without this row nothing is compiled first"
  let own := fs.filter (·.path != "case")
  let files := own ++ language.common.filter fun f => own.all (·.path != f.path)
  if h : files.all (Cli.Case.pathFits ·.path) then
    return { name, language := { language with judge }, form := ← need "form", gets, hand, start := (rows.lookup "start").getD "start", target := (rows.lookup "target").getD "target"
             same := rows.lookup "same", byName, cause := rows.lookup "cause", issue := rows.lookup "issue", files
             inside := List.all_eq_true.1 h }
  else throw s!"a file is not below the folder of the case: {", ".intercalate ((files.filter (!Cli.Case.pathFits ·.path)).map (·.path))}"

end Coverage
