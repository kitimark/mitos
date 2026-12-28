module

import Diff.Go
import Diff.Pins

/-!
The `lake test` driver of `eval/diff/`, `testDriver` in `eval/diff/lakefile.toml`:
`lake --dir eval/diff test`. It runs `mitos-diff pins` (`Diff.checkPins`) on the live `pins.tsv`
and `licences.tsv` with the fetched fixture `eval/oracle/testdata/upstream/GoMod`, and on scratch
copies of the `cobra` and `grpc` rows and of their fixture rows and fetched files
(`repos/<case>/go.mod`): the cases of the `check-pins.sh` part of the old `selftest.sh` that still
apply, as S1 to S14 in its order, then the cases of what the script did that the selftest did not
test, and of what the Lean command does beyond it (N1 to N19, J1, F1 to F5, O1 to O11), and of the
command line (C1 to C4). The fixture's files must be fetched first, with
`eval/oracle/trace/fetch-pins.sh`. Then `mitos-diff --refresh` (`Diff.refresh`) on a scratch copy of
the GoMod corpus, and `mitos-diff --refresh-upstream` (`Diff.refreshUpstream`) on a scratch copy of
the fixture, with the real `go` on `PATH` (R1 to R9, U1 to U4): a missing or other Go fails the
suite. No licence text is committed, so the scratch `licences.tsv` names the hash of a stand-in
text that the stand-in `curl` serves.

`--online` runs only against a stand-in `curl` that serves files from the scratch folder and logs
its arguments, so the suite needs no network. It proves the logic around the fetch, not the fetch:
the nightly `diff` job runs the real one. Each check prints `ok   <name>` or `FAIL <name>: ...`, and
the driver exits 0 only when every check passed.
-/

open System (FilePath)
open Diff

namespace DiffTest

/-- The scratch folders of one run, `eval/diff`, whose rows the copies take, the fetched fixture,
whose rows and files they take, and the GoMod corpus, which `--refresh` reads. -/
structure Fx where
  src : FilePath
  fixture : FilePath
  corpus : FilePath
  tmp : FilePath

def lookupUrl (m v : String) : String := s!"https://sum.golang.org/lookup/{m}@{v}"

/-- A sum.golang.org lookup body for `m@v`: the module's zip hash, then `goMod`, its go.mod lines. -/
def lookupBody (m v : String) (goMod : List String) : String :=
  s!"1234\n{m} {v} h1:zipzipzipzipzipzipzipzipzipzipzipzipzip0=\n" ++
    String.join (goMod.map fun h => s!"{m} {v}/go.mod {h}\n") ++ "\ngo.sum database tree\n1\nabc=\n"

namespace Fx

def dir (fx : Fx) : FilePath := fx.tmp / "d"
/-- The scratch fixture of `mitos-diff pins`: its `pins.tsv` and `repos/<case>/go.mod`. -/
def cor (fx : Fx) : FilePath := fx.tmp / "c"
def web (fx : Fx) : FilePath := fx.tmp / "web"
def log (fx : Fx) : FilePath := fx.tmp / "curl.log"
def curl (fx : Fx) : FilePath := fx.tmp / "bin" / "curl"
def tools (fx : Fx) : Tools := { curl := fx.curl.toString }

/-- The stand-in `curl`: `--version` exits 0; otherwise it logs its arguments and prints the file
the URL names under `web/`, or exits 22 as `curl -f` does on a 404. -/
def stub (fx : Fx) : String :=
  "#!/usr/bin/env bash\n" ++
  "[ \"$1\" = --version ] && exit 0\n" ++
  s!"printf '%s\\n' \"$*\" >> '{fx.log}'\n" ++
  "url=${!#}\n" ++
  s!"f='{fx.web}/'\"$\{url#https://}\"\n" ++
  "[ -f \"$f\" ] || { echo 'curl: (22) The requested URL returned error: 404' >&2; exit 22; }\n" ++
  "cat \"$f\"\n"

/-- The field `k` (from 0) of the row of `c` in `eval/diff/<file>`. -/
def field (fx : Fx) (file c : String) (k : Nat) : IO String := do
  for l in (← IO.FS.readFile (fx.src / file)).splitOn "\n" do
    let fs := l.splitOn "\t"
    if fs.headD "" == c then return fs.getD k ""
  throw <| IO.userError s!"eval/diff/{file} has no row for {c}"

/-- The stand-in text that the stand-in `curl` serves for the licence source `name` of case `c`. -/
def sourceText (c name : String) : ByteArray := s!"{name} of {c}, a stand-in\n".toUTF8

/-- The rows of `cases` in `file`, in its order. -/
def rowsIn (file : FilePath) (cases : List String) : IO (List String) :=
  return ((← IO.FS.readFile file).splitOn "\n").filter fun l => cases.contains ((l.splitOn "\t").headD "")

/-- A scratch copy of `cases`: their rows of `pins.tsv` and `licences.tsv`, in the files' order,
with each licence hash set to that of its stand-in text, and a scratch fixture of their fixture rows
and fetched `go.mod` files. -/
def fresh (fx : Fx) (cases : List String) : IO Unit := do
  for d in [fx.dir, fx.cor] do
    if ← d.pathExists then IO.FS.removeDirAll d
  IO.FS.createDirAll fx.dir
  IO.FS.writeFile (fx.dir / "pins.tsv") (String.join ((← Fx.rowsIn (fx.src / "pins.tsv") cases).map (· ++ "\n")))
  let mut licences := #[]
  for l in ← Fx.rowsIn (fx.src / "licences.tsv") cases do
    let fs := l.splitOn "\t"
    let c := fs.headD ""
    let lic ← sha256Hex {} (sourceText c "LICENSE")
    let fs := fs.set 5 lic
    let fs ← if fs.getD 6 "-" == "-" then pure fs else
      pure (fs.set 7 (← sha256Hex {} (sourceText c "NOTICE")))
    licences := licences.push ("\t".intercalate fs)
  IO.FS.writeFile (fx.dir / "licences.tsv") (String.join (licences.toList.map (· ++ "\n")))
  let rows ← Fx.rowsIn (fx.fixture / "pins.tsv") cases
  IO.FS.createDirAll fx.cor
  IO.FS.writeFile (fx.cor / "pins.tsv") (String.join (rows.map (· ++ "\n")))
  for l in rows do
    let fs := l.splitOn "\t"
    let rel := (fs.headD "") ++ "/" ++ fs.getD 3 ""
    let dest := fx.cor / "repos" / rel
    if let some d := dest.parent then IO.FS.createDirAll d
    IO.FS.writeBinFile dest (← IO.FS.readBinFile (fx.fixture / "repos" / rel))

def edit (fx : Fx) (file : String) (f : String → String) : IO Unit := do
  let p := fx.dir / file
  IO.FS.writeFile p (f (← IO.FS.readFile p))

/-- Set the field `k` (from 0) of the row of `c` in the copy's `file`. -/
def setField (fx : Fx) (file c : String) (k : Nat) (value : String) : IO Unit :=
  fx.edit file fun text => "\n".intercalate ((text.splitOn "\n").map fun l =>
    let fs := l.splitOn "\t"
    if fs.headD "" == c then "\t".intercalate (fs.set k value) else l)

/-- Set the field `k` (from 0) of the row of `c` in the scratch fixture's `pins.tsv`. -/
def setFixture (fx : Fx) (c : String) (k : Nat) (value : String) : IO Unit := do
  let p := fx.cor / "pins.tsv"
  IO.FS.writeFile p ("\n".intercalate (((← IO.FS.readFile p).splitOn "\n").map fun l =>
    let fs := l.splitOn "\t"
    if fs.headD "" == c then "\t".intercalate (fs.set k value) else l))

/-- Change every line of the copy's `file`. -/
def eachLine (fx : Fx) (file : String) (f : String → String) : IO Unit :=
  fx.edit file fun text => "\n".intercalate ((text.splitOn "\n").map fun l =>
    if l.isEmpty then l else f l)

/-- The copy's fetched `go.mod` of case `c`, which `cobra` and `grpc` keep at the root. -/
def modFile (fx : Fx) (c : String) : FilePath := fx.cor / "repos" / c / "go.mod"

/-- Where the stand-in keeps the file it serves at `url`. -/
def served (fx : Fx) (url : String) : FilePath :=
  fx.web / String.ofList (url.toList.drop "https://".length)

/-- Serve `bytes` at `url` from the stand-in. -/
def serve (fx : Fx) (url : String) (bytes : ByteArray) : IO Unit := do
  let p := fx.served url
  if let some d := p.parent then IO.FS.createDirAll d
  IO.FS.writeBinFile p bytes

/-- The web the stand-in serves when every source of `cobra` and `grpc` matches. -/
def webOk (fx : Fx) : IO Unit := do
  if ← fx.web.pathExists then IO.FS.removeDirAll fx.web
  for c in ["cobra", "grpc"] do
    let m ← fx.field "pins.tsv" c 1
    let v ← fx.field "pins.tsv" c 2
    fx.serve (lookupUrl m v) (lookupBody m v [← fx.field "pins.tsv" c 3]).toUTF8
    fx.serve (← fx.field "licences.tsv" c 4) (sourceText c "LICENSE")
  fx.serve (← fx.field "licences.tsv" "grpc" 6) (sourceText "grpc" "NOTICE")

def clearLog (fx : Fx) : IO Unit := do
  if ← fx.log.pathExists then IO.FS.removeFile fx.log

def curlCalls (fx : Fx) : IO (List String) := do
  if ← fx.log.pathExists then
    return ((← IO.FS.readFile fx.log).splitOn "\n").filter (!·.isEmpty)
  return []

end Fx

/-- Each check's name, whether it passed, and what it saw when it did not. -/
abbrev Results := IO.Ref (Array (String × Bool × String))

abbrev CheckM := ReaderT Results IO

def expect (name : String) (ok : Bool) (detail : String) : CheckM Unit := do
  (← read).modify (·.push (name, ok, detail))

/-- `mitos-diff pins` on the copy exits `code` and prints exactly `want`. -/
def check (fx : Fx) (name : String) (code : UInt32) (want : List String) (online : Bool := false)
    (tools : Option Tools := none) : CheckM Unit := do
  let (got, lines) ← checkPins fx.dir fx.cor online (tools.getD fx.tools)
  expect name (got == code && lines.toList == want)
    s!"exit {got}, lines {repr lines}; want exit {code}, lines {repr want}"

def tool (msg : String) : String := s!"mitos-diff pins: {msg}"

def allowMsg (c l : String) : String :=
  s!"{c}: licence {l} is not one of the four the design allows; the owner decides"

/-- The `h1:` of cobra's `go.mod` with one more newline, as `check-pins.sh`'s `openssl` and
`base64` pipeline printed it on main. -/
def cobraChangedH1 : String := "h1:dw3yR0xAKj9QB09K7Id2O+BE6WzRl9UoRTiG//mMNjY="

/-! ## The cases -/

/-- The `check-pins.sh` cases of the old `selftest.sh`, in its order, as S1 to S14, each named after its
`ok:` line. S6, S8 and S9 checked committed licence texts, which are no longer committed: `--online`
checks the sources (O7 to O9). -/
def selftestCases (fx : Fx) : CheckM Unit := do
  let cobraH1 ← fx.field "pins.tsv" "cobra" 3
  fx.fresh ["cobra"]
  check fx "S1 accepts a pin as fetched" 0 []
  fx.fresh ["cobra"]
  IO.FS.writeBinFile (fx.modFile "cobra")
    ((← IO.FS.readBinFile (fx.modFile "cobra")) ++ "\n".toUTF8)
  check fx "S2 refuses a changed go.mod" 1
    [s!"cobra: pins.tsv says {cobraH1}, repos/cobra/go.mod hashes to {cobraChangedH1}"]
  fx.fresh ["cobra"]
  fx.setField "pins.tsv" "cobra" 5 "GPL-3.0"
  let gpl := ["cobra: pin does not match reviewed licence metadata", allowMsg "cobra" "GPL-3.0"]
  check fx "S3 refuses a licence outside the four" 1 gpl
  IO.FS.removeFile (fx.dir / "pins.tsv")
  check fx "S4 refuses a missing pins.tsv" 2 [tool "cannot read pins.tsv"]
  fx.fresh ["cobra"]
  fx.setField "pins.tsv" "cobra" 5 "GPL-3.0"
  fx.edit "pins.tsv" fun t => String.ofList (t.toList.reverse.dropWhile (· == '\n')).reverse
  check fx "S5 checks a last row with no newline" 1 gpl
  fx.fresh ["cobra"]
  fx.setField "pins.tsv" "cobra" 5 "MIT"
  check fx "S7 pin does not match reviewed licence metadata" 1
    ["cobra: pin does not match reviewed licence metadata"]
  fx.fresh ["grpc"]
  IO.FS.writeFile (fx.dir / "pins.tsv") ""
  check fx "S10 pins.tsv has no pins (empty)" 2 [tool "pins.tsv has no pins"]
  IO.FS.writeFile (fx.dir / "pins.tsv") "# header only\n"
  check fx "S11 pins.tsv has no pins (header only)" 2 [tool "pins.tsv has no pins"]
  fx.fresh ["grpc"]
  fx.edit "licences.tsv" fun t => t ++ t
  check fx "S12 duplicate licence row" 2 [tool "licences.tsv:2: case grpc listed twice"]
  IO.FS.writeFile (fx.dir / "licences.tsv") ""
  check fx "S13 no reviewed licence row" 1 ["grpc: no reviewed licence row"]
  fx.fresh ["cobra", "grpc"]
  fx.edit "pins.tsv" fun t => "\n".intercalate ((t.splitOn "\n").filter (!·.startsWith "cobra\t"))
  check fx "S14 reviewed licence row has no pin" 1
    ["cobra: reviewed licence row has no pin", "cobra: the fixture's row has no pin"]

/-- What `check-pins.sh` did that the selftest did not test, and what the Lean command adds. -/
def newCases (fx : Fx) : CheckM Unit := do
  let cobraH1 ← fx.field "pins.tsv" "cobra" 3
  -- N1: the live files, with the fetched fixture
  let (code, lines) ← checkPins fx.src fx.fixture false fx.tools
  let live ← IO.ofExcept (parsePins (← IO.FS.readFile (fx.src / "pins.tsv")))
  expect "N1 the live pins.tsv and licences.tsv pass with the fetched fixture"
    (code == 0 && lines.isEmpty && live.length ≥ 13) s!"exit {code}, lines {repr lines}, {live.length} pins"
  expect "N1: offline, curl is never called" (← fx.curlCalls).isEmpty s!"{← fx.curlCalls}"
  fx.fresh ["cobra"]
  let grpcH1 ← fx.field "pins.tsv" "grpc" 3
  fx.setField "pins.tsv" "cobra" 3 grpcH1
  check fx "N2 another h1: in pins.tsv, and the go.mod hashes to the fetched one" 1
    [s!"cobra: pins.tsv says {grpcH1}, repos/cobra/go.mod hashes to {cobraH1}"]
  for l in allowedLicences do
    fx.fresh ["cobra"]
    fx.setField "pins.tsv" "cobra" 5 l
    fx.setField "licences.tsv" "cobra" 3 l
    check fx s!"N3 the allowed licence {l} passes" 0 []
  for l in ["GPL-3.0", "apache-2.0", "MIT ", "MIT-0", "Apache-2.0 OR MIT", "Apache-2.0\r"] do
    fx.fresh ["cobra"]
    fx.setField "pins.tsv" "cobra" 5 l
    fx.setField "licences.tsv" "cobra" 3 l
    check fx s!"N4 the licence {repr l} is refused" 1 [allowMsg "cobra" l]
  fx.fresh ["cobra"]
  fx.setField "pins.tsv" "cobra" 1 "github.com/spf13/Cobra"
  fx.setField "licences.tsv" "cobra" 1 "github.com/spf13/Cobra"
  check fx "N5 an upper-case module path" 1
    ["cobra: module path has an upper-case letter, which the proxy escapes"]
  fx.fresh ["cobra"]
  fx.setField "licences.tsv" "cobra" 7 "abc"
  check fx "N6 a NOTICE hash without a source URL" 1 ["cobra: NOTICE hash without a source URL"]
  fx.fresh ["cobra"]
  IO.FS.removeFile (fx.modFile "cobra")
  fx.setField "pins.tsv" "cobra" 5 "GPL-3.0"
  check fx "N7 no go.mod, and the pin's later checks are skipped" 1
    ["cobra: pin does not match reviewed licence metadata",
      "cobra: no go.mod at repos/cobra/go.mod in the fixture: run eval/oracle/trace/fetch-pins.sh on it"]
  IO.FS.createDir (fx.modFile "cobra")
  check fx "N8 the go.mod is a directory" 1
    ["cobra: pin does not match reviewed licence metadata",
      "cobra: no go.mod at repos/cobra/go.mod in the fixture: run eval/oracle/trace/fetch-pins.sh on it"]
  fx.fresh ["cobra"]
  IO.FS.writeBinFile (fx.cor / "repos" / "cobra" / "LICENSE") "GNU GENERAL PUBLIC LICENSE\n".toUTF8
  check fx "N9 a licence text in the fixture is not read offline" 0 []
  expect "N9: offline, curl is never called" (← fx.curlCalls).isEmpty s!"{← fx.curlCalls}"
  fx.fresh ["cobra"]
  IO.FS.writeFile (fx.dir / "licences.tsv") ""
  IO.FS.removeFile (fx.modFile "cobra")
  check fx "N11 no reviewed licence row, and the pin's later checks are skipped" 1
    ["cobra: no reviewed licence row"]
  fx.fresh ["cobra"]
  IO.FS.removeFile (fx.dir / "licences.tsv")
  check fx "N12 refuses a missing licences.tsv" 2 [tool "cannot read licences.tsv"]
  let outside (file c : String) := tool s!"{file}:1: case {c} holds a character outside A-Z, a-z, 0-9, _ and -"
  for c in ["../cobra", "co bra", "x/y", ".", "cobra!"] do
    fx.fresh ["cobra"]
    fx.setField "pins.tsv" "cobra" 0 c
    check fx s!"N13 the pin case {repr c} is refused" 2 [outside "pins.tsv" c]
    fx.fresh ["cobra"]
    fx.setField "licences.tsv" "cobra" 0 c
    check fx s!"N13 the licence case {repr c} is refused" 2 [outside "licences.tsv" c]
  fx.fresh ["cobra"]
  let every := "Az09_-"
  fx.setField "pins.tsv" "cobra" 0 every
  fx.setField "licences.tsv" "cobra" 0 every
  fx.setFixture "cobra" 0 every
  IO.FS.rename (fx.cor / "repos" / "cobra") (fx.cor / "repos" / every)
  check fx "N13 a case name of letters, digits, _ and - passes" 0 []
  fx.fresh ["cobra"]
  fx.setField "pins.tsv" "cobra" 4 ""
  check fx "N14 an empty pins.tsv field" 2 [tool "pins.tsv:1: a field is empty"]
  fx.fresh ["cobra"]
  fx.setField "licences.tsv" "cobra" 4 ""
  check fx "N14 an empty licences.tsv field" 2 [tool "licences.tsv:1: a field is empty"]
  let dropLast := fun (l : String) => "\t".intercalate (l.splitOn "\t").dropLast
  let shapes : List (String × String × Nat × (String → String)) :=
    [("pins.tsv", "a field too few", 5, dropLast), ("pins.tsv", "a field too many", 7, (· ++ "\textra")),
      ("pins.tsv", "a leading tab", 7, ("\t" ++ ·)), ("licences.tsv", "a field too few", 7, dropLast),
      ("licences.tsv", "a field too many", 9, (· ++ "\textra"))]
  for (file, what, n, edit) in shapes do
    fx.fresh ["cobra"]
    fx.eachLine file edit
    let want := if file == "pins.tsv" then 6 else 8
    check fx s!"N15 a {file} row with {what}" 2
      [tool s!"{file}:1: expected {want} tab-separated fields, found {n}"]
  fx.fresh ["cobra"]
  fx.edit "pins.tsv" fun t => t ++ t
  check fx "N16 a duplicate pin row" 2 [tool "pins.tsv:2: case cobra listed twice"]
  fx.fresh ["cobra"]
  fx.setField "pins.tsv" "cobra" 2 "v1.10.3"
  check fx "N17 the pin's version differs from its licence row" 1
    ["cobra: pin does not match reviewed licence metadata"]
  fx.fresh ["cobra"]
  fx.setField "pins.tsv" "cobra" 1 "github.com/spf13/cobra2"
  check fx "N17 the pin's module differs from its licence row" 1
    ["cobra: pin does not match reviewed licence metadata"]
  fx.fresh ["cobra"]
  let none' := (fx.tmp / "no-such-tool").toString
  check fx "N18 no sha256sum" 2 [tool s!"needs {none'}"] (tools := some { sha256sum := none' })
  -- A sha256sum that answers --version, then prints a digest and exits 1, or prints no digest.
  for (what, body) in [("exits 1 after a digest", s!"echo '{"".pushn '0' 64}  -'; echo broken >&2; exit 1"),
      ("prints no digest", "echo 'xyz  -'; echo broken >&2")] do
    let fake := fx.tmp / "bin" / "fake-sha256sum"
    IO.FS.writeFile fake s!"#!/usr/bin/env bash\n[ \"$1\" = --version ] && exit 0\ncat > /dev/null\n{body}\n"
    IO.setAccessRights fake { user := { read := true, write := true, execution := true } }
    check fx s!"N18 a sha256sum that {what} stops the check" 2 [tool s!"{fake} failed: broken"]
      (tools := some { sha256sum := fake.toString })
  fx.fresh ["cobra", "grpc"]
  fx.edit "pins.tsv" fun t => t ++ "\n# a comment\n"
  check fx "N19 blank and comment lines are skipped" 0 []

/-- The fixture's rows and files. J1 is the join that `run/`'s suite made when the GoMod corpus held
these files: `scan-report --pinned` reads the fixture, and no lane of `run/` takes `eval/oracle/`. -/
def fixtureCases (fx : Fx) : CheckM Unit := do
  let repos := ((← IO.FS.readFile (fx.src / ".." / ".." / "run" / "repos.tsv")).splitOn "\n").filterMap
    fun l => if l.isEmpty || l.startsWith "#" then none else some (l.splitOn "\t")
  let rows ← IO.ofExcept (parseFetched (← IO.FS.readFile (fx.fixture / "pins.tsv")))
  let joins := fun (f : Fetched) => repos.any fun r => r == [f.case, f.url, f.commit, f.licence]
  expect "J1 every fixture row is a run/repos.tsv row: its case the name, the same URL, commit and licence"
    (!rows.isEmpty && rows.all joins) s!"{(rows.filter (!joins ·)).map (·.case)} do not join"
  let url ← fx.field "pins.tsv" "cobra" 4
  fx.fresh ["cobra", "grpc"]
  IO.FS.writeFile (fx.cor / "pins.tsv") (String.join ((← Fx.rowsIn (fx.fixture / "pins.tsv") ["grpc"]).map (· ++ "\n")))
  check fx "F1 a pin with no fixture row" 1 ["cobra: the fixture's pins.tsv has no row"]
  fx.fresh ["cobra"]
  fx.setFixture "cobra" 1 "https://github.com/spf13/cobra2"
  check fx "F2 a fixture row of another repository" 1
    [s!"cobra: pins.tsv names {url}, the fixture's row https://github.com/spf13/cobra2"]
  for path in ["../go.mod", "/go.mod", "a/../go.mod", "./go.mod"] do
    fx.fresh ["cobra"]
    fx.setFixture "cobra" 3 path
    check fx s!"F3 the fixture path {repr path} is refused" 1
      [s!"cobra: the fixture's path {path} is not a path below the repository"]
  fx.fresh ["cobra"]
  fx.edit "pins.tsv" fun _ => ""
  fx.edit "licences.tsv" fun _ => ""
  IO.FS.writeFile (fx.dir / "pins.tsv") (String.join ((← Fx.rowsIn (fx.src / "pins.tsv") ["grpc"]).map (· ++ "\n")))
  IO.FS.writeFile (fx.dir / "licences.tsv") (String.join ((← Fx.rowsIn (fx.src / "licences.tsv") ["grpc"]).map (· ++ "\n")))
  check fx "F4 a fixture row with no pin" 1
    ["grpc: the fixture's pins.tsv has no row", "cobra: the fixture's row has no pin"]
  fx.fresh ["cobra"]
  IO.FS.removeFile (fx.cor / "pins.tsv")
  check fx "F5 refuses a missing fixture pins.tsv" 2 [tool "cannot read the fixture's pins.tsv"]

/-- `--online`, against the stand-in. -/
def onlineCases (fx : Fx) : CheckM Unit := do
  let cobraH1 ← fx.field "pins.tsv" "cobra" 3
  let cobraLicence ← fx.field "licences.tsv" "cobra" 4
  let grpcNotice ← fx.field "licences.tsv" "grpc" 6
  let m ← fx.field "pins.tsv" "cobra" 1
  let v ← fx.field "pins.tsv" "cobra" 2
  let lookup := lookupUrl m v
  let calls := fun (cs : List String) => cs.map ("-sSf --retry 3 " ++ ·)
  fx.webOk
  fx.fresh ["cobra", "grpc"]
  fx.clearLog
  check fx "O1 --online passes when every source matches" 0 [] true
  let want := calls [lookup, cobraLicence,
    lookupUrl (← fx.field "pins.tsv" "grpc" 1) (← fx.field "pins.tsv" "grpc" 2),
    ← fx.field "licences.tsv" "grpc" 4, grpcNotice]
  expect "O1: curl -sSf --retry 3 fetches each lookup and source once, in order"
    ((← fx.curlCalls) == want) s!"{← fx.curlCalls}, want {want}"
  fx.clearLog
  check fx "O2 without --online, curl is never called" 0 []
  expect "O2: the log is empty" (← fx.curlCalls).isEmpty s!"{← fx.curlCalls}"
  fx.fresh ["cobra"]
  fx.serve lookup (lookupBody m v ["h1:eA=="]).toUTF8
  check fx "O3 sum.golang.org says another go.mod hash" 1
    [s!"cobra: pins.tsv says {cobraH1}, sum.golang.org says h1:eA=="] true
  fx.serve lookup (lookupBody m v [cobraH1, "h1:eA=="]).toUTF8
  check fx "O4 sum.golang.org lists a second go.mod hash" 1
    [s!"cobra: pins.tsv says {cobraH1}, sum.golang.org says {cobraH1}, h1:eA=="] true
  fx.serve lookup (lookupBody m v []).toUTF8
  check fx "O5 sum.golang.org lists no go.mod hash" 1
    [s!"cobra: sum.golang.org lists no {m} {v}/go.mod hash"] true
  fx.serve lookup s!"1234\n{m}2 {v}/go.mod {cobraH1}\n{m} {v}/go.mod.x {cobraH1}\n".toUTF8
  check fx "O5 a go.mod line of another module or version does not count" 1
    [s!"cobra: sum.golang.org lists no {m} {v}/go.mod hash"] true
  IO.FS.removeFile (fx.served lookup)
  check fx "O6 the lookup cannot be fetched" 1
    ["curl: (22) The requested URL returned error: 404", s!"cobra: cannot fetch {lookup}"] true
  fx.webOk
  fx.serve cobraLicence "other\n".toUTF8
  check fx "O7 the LICENSE source differs from the reviewed hash" 1
    [s!"cobra: LICENSE source differs from reviewed hash: {cobraLicence}"] true
  IO.FS.removeFile (fx.served cobraLicence)
  check fx "O8 the LICENSE source cannot be fetched" 1
    ["curl: (22) The requested URL returned error: 404",
      s!"cobra: cannot fetch LICENSE source: {cobraLicence}"] true
  fx.webOk
  fx.fresh ["grpc"]
  fx.serve grpcNotice "other\n".toUTF8
  check fx "O9 the NOTICE source differs from the reviewed hash" 1
    [s!"grpc: NOTICE source differs from reviewed hash: {grpcNotice}"] true
  fx.webOk
  fx.fresh ["cobra"]
  fx.setField "licences.tsv" "cobra" 5 ("".pushn '0' 64)
  check fx "O10 a reviewed hash that the source does not have" 1
    [s!"cobra: LICENSE source differs from reviewed hash: {cobraLicence}"] true
  fx.fresh ["cobra"]
  check fx "O11 --online with no curl" 2 [tool "--online needs curl"] true
    (some { curl := (fx.tmp / "no-such-tool").toString })

/-- `x` with its standard output and its standard error captured, each on its own. -/
def captured {α : Type} (x : IO α) : IO (String × String × α) := do
  let err ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let (out, r) ← IO.FS.withIsolatedStreams (isolateStderr := false)
    (IO.withStderr (IO.FS.Stream.ofBuffer err) x)
  return (out, String.fromUTF8! (← err.get).data, r)

/-- `pinsMain`, the command line of `mitos-diff pins`: what it prints where, and its exit code. -/
def cliCases (fx : Fx) : CheckM Unit := do
  let run (args : List String) : IO (String × String × UInt32) := captured (pinsMain args)
  let seen := fun (o : String × String × UInt32) =>
    s!"exit {o.2.2}, stdout {repr o.1}, stderr {repr o.2.1}"
  fx.fresh ["cobra"]
  let o ← run [fx.dir.toString, fx.cor.toString]
  expect "C1 mitos-diff pins on a clean copy prints nothing and exits 0"
    (o == ("", "", 0)) (seen o)
  fx.setField "pins.tsv" "cobra" 5 "GPL-3.0"
  let o ← run [fx.dir.toString, fx.cor.toString]
  let want := "cobra: pin does not match reviewed licence metadata\n" ++ allowMsg "cobra" "GPL-3.0" ++ "\n"
  expect "C2 mitos-diff pins prints each problem on standard error and exits 1"
    (o == ("", want, 1)) (seen o)
  IO.FS.removeFile (fx.dir / "pins.tsv")
  let o ← run [fx.dir.toString, fx.cor.toString]
  expect "C3 mitos-diff pins prints bad input on standard error and exits 2"
    (o == ("", tool "cannot read pins.tsv" ++ "\n", 2)) (seen o)
  for (what, args) in [("no argument", []), ("--online alone", ["--online"]),
      ("<dir> alone", [fx.dir.toString]), ("<dir> --online", [fx.dir.toString, "--online"]),
      ("<dir> <corpus> --refresh", [fx.dir.toString, fx.cor.toString, "--refresh"])] do
    let o ← run args
    expect s!"C4 mitos-diff pins with {what} prints its usage on standard error and exits 2"
      (o.1 == "" && o.2.1 == pinsUsage ++ "\n" && o.2.2 == 2) (seen o)

/-- A scratch copy of the GoMod corpus at `<tmp>/r/Models/GoMod/Corpus`: its `cases/`, `pins.tsv`
and `expected.tsv`. Its cases are the ones written for it. -/
def Fx.freshCorpus (fx : Fx) : IO FilePath := do
  let root := fx.tmp / "r"
  if ← root.pathExists then IO.FS.removeDirAll root
  let c := root / "Models" / "GoMod" / "Corpus"
  IO.FS.createDirAll (c / "cases")
  for e in ← (fx.corpus / "cases").readDir do
    IO.FS.writeBinFile (c / "cases" / e.fileName) (← IO.FS.readBinFile e.path)
  for f in ["pins.tsv", "expected.tsv"] do
    IO.FS.writeBinFile (c / f) (← IO.FS.readBinFile (fx.corpus / f))
  return c

/-- `mitos-diff --refresh` (`Diff.refresh`) on a scratch copy of the GoMod corpus, with the `go` on
`PATH` and the release of `eval/diff/.go-version`. -/
def refreshCases (fx : Fx) : CheckM Unit := do
  let go := "go" ++ (← IO.FS.readFile (fx.src / ".go-version")).trimAscii.toString
  let golden ← IO.FS.readFile (fx.corpus / "expected.tsv")
  let rows := ((golden.splitOn "\n").filter fun l => !l.isEmpty && !l.startsWith "#").length
  let pinned := ((← IO.FS.readFile (fx.corpus / "pins.tsv")).splitOn "\n").filter
    fun l => !l.isEmpty && !l.startsWith "#"
  let summary := fun (n : Nat) (state : String) =>
    s!"GoMod: {pinned.length} cases, {n} rows, {state} ({go})"
  let run (c : FilePath) (v : String := go) : IO (Except String String) := (refresh c v).run
  let isOk := fun (r : Except String String) (want : String) => match r with
    | .ok l => l == want
    | .error _ => false
  let seen := fun (r : Except String String) => match r with
    | .ok l => s!"ok {repr l}"
    | .error e => s!"error {repr e}"
  -- R1: the committed corpus is what Go prints
  let c ← fx.freshCorpus
  let r ← run c
  let now ← IO.FS.readFile (c / "expected.tsv")
  expect "R1 the committed GoMod expected.tsv is what go mod edit -json prints: unchanged"
    (isOk r (summary rows "unchanged") && now == golden) (seen r)
  -- R2: a row taken out is written back
  let lines := golden.splitOn "\n"
  IO.FS.writeFile (c / "expected.tsv") ("\n".intercalate (lines.eraseIdx 3))
  let r ← run c
  let now ← IO.FS.readFile (c / "expected.tsv")
  expect "R2 a deleted row is written back, byte for byte" (isOk r (summary rows "written") && now == golden)
    (seen r)
  -- R3: a new require in a case changes expected.tsv, which the nightly fails on
  let one := c / "cases" / "hard-single"
  IO.FS.writeFile one ((← IO.FS.readFile one) ++ "\nrequire example.com/new v1.0.0\n")
  let r ← run c
  let now ← IO.FS.readFile (c / "expected.tsv")
  expect "R3 a require added to a case adds its row, so the corpus changes"
    (isOk r (summary (rows + 1) "written") && now != golden &&
      (now.splitOn "\n").contains "hard-single\tgo.requirement\tmodule=example.com/new\tversion=v1.0.0") (seen r)
  -- R4: a case that pins.tsv does not list
  let c ← fx.freshCorpus
  IO.FS.writeFile (c / "cases" / "extra") "module example.com/extra\n"
  IO.FS.writeFile (c / "expected.tsv") "left as it was\n"
  let r ← run c
  let now ← IO.FS.readFile (c / "expected.tsv")
  expect "R4 a case that pins.tsv does not list is refused, and nothing is written"
    (match r with | .error e => e.startsWith "cases/ holds [" | .ok _ => false) (seen r)
  expect "R4: expected.tsv is as it was" (now == "left as it was\n") now
  -- R5: another Go
  let c ← fx.freshCorpus
  IO.FS.writeFile (c / "expected.tsv") "left as it was\n"
  let r ← run c "go1.99.0"
  let now ← IO.FS.readFile (c / "expected.tsv")
  expect "R5 another Go release is refused, and nothing is written"
    ((match r with | .error e => e.startsWith "--refresh needs go1.99.0;" | .ok _ => false) &&
      now == "left as it was\n") (seen r)
  -- R6: a go.mod that Go rejects
  let c ← fx.freshCorpus
  IO.FS.writeFile (c / "cases" / "hard-single") "module (\n"
  IO.FS.writeFile (c / "expected.tsv") "left as it was\n"
  let r ← run c
  let now ← IO.FS.readFile (c / "expected.tsv")
  expect "R6 a case that Go rejects is refused, and nothing is written"
    ((match r with | .error e => e.startsWith s!"GoMod/hard-single: {go} rejects it:" | .ok _ => false) &&
      now == "left as it was\n") (seen r)
  -- R7: expected.tsv is a link
  let c ← fx.freshCorpus
  let target := fx.tmp / "r" / "elsewhere"
  IO.FS.writeFile target "left as it was\n"
  IO.FS.removeFile (c / "expected.tsv")
  let ln ← IO.Process.output { cmd := "ln", args := #["-s", target.toString, (c / "expected.tsv").toString] }
  let r ← run c
  let now ← IO.FS.readFile target
  expect "R7 an expected.tsv that is a link is refused, and nothing is written through it"
    (ln.exitCode == 0 && now == "left as it was\n" &&
      match r with | .error e => e == "GoMod: expected.tsv is not a regular file" | .ok _ => false)
    (seen r)
  -- R8: a corpus that is not GoMod's
  let other := fx.tmp / "r" / "Models" / "GoImport" / "Corpus"
  IO.FS.createDirAll other
  let r ← run other
  expect "R8 a corpus that is not .../Models/GoMod/Corpus is refused"
    (match r with | .error e => e.endsWith "--refresh writes only a .../Models/GoMod/Corpus" | .ok _ => false)
    (seen r)
  -- R9: new replaces in a case, two of which differ only in versions, which a row leaves out
  let c ← fx.freshCorpus
  let one := c / "cases" / "hard-single"
  IO.FS.writeFile one ((← IO.FS.readFile one) ++ "\nreplace (\n\texample.com/old v1.0.0 => example.com/new v1.1.0\n\
    \texample.com/old v1.2.0 => example.com/new v1.3.0\n\texample.com/lib => ../lib\n)\n")
  let r ← run c
  let now ← IO.FS.readFile (c / "expected.tsv")
  let added := (now.splitOn "\n").filter fun l => !lines.contains l
  expect "R9 replaces added to a case add their rows, without versions and each once"
    (isOk r (summary (rows + 2) "written") &&
      added == ["hard-single\tgo.replace\tmodule=example.com/lib\ttarget=../lib",
        "hard-single\tgo.replace\tmodule=example.com/old\ttarget=example.com/new"]) (seen r)

/-- A scratch copy of the fetched fixture at `<tmp>/u/upstream/GoMod`: its `pins.tsv`, `want.tsv`
and fetched files. -/
def Fx.freshFixture (fx : Fx) : IO FilePath := do
  let root := fx.tmp / "u"
  if ← root.pathExists then IO.FS.removeDirAll root
  let u := root / "upstream" / "GoMod"
  IO.FS.createDirAll u
  for f in ["pins.tsv", "want.tsv"] do
    IO.FS.writeBinFile (u / f) (← IO.FS.readBinFile (fx.fixture / f))
  for l in ← Fx.rowsIn (fx.fixture / "pins.tsv") ((← IO.ofExcept (parseFetched
      (← IO.FS.readFile (fx.fixture / "pins.tsv")))).map (·.case)) do
    let fs := l.splitOn "\t"
    let rel := (fs.headD "") ++ "/" ++ fs.getD 3 ""
    let dest := u / "repos" / rel
    if let some d := dest.parent then IO.FS.createDirAll d
    IO.FS.writeBinFile dest (← IO.FS.readBinFile (fx.fixture / "repos" / rel))
  return u

/-- `mitos-diff --refresh-upstream` (`Diff.refreshUpstream`) on a scratch copy of the fetched
fixture, with the `go` on `PATH`. -/
def upstreamCases (fx : Fx) : CheckM Unit := do
  let go := "go" ++ (← IO.FS.readFile (fx.src / ".go-version")).trimAscii.toString
  let golden ← IO.FS.readFile (fx.fixture / "want.tsv")
  let rows := ((golden.splitOn "\n").filter fun l => !l.isEmpty && !l.startsWith "#").length
  let files := (← IO.ofExcept (parseFetched (← IO.FS.readFile (fx.fixture / "pins.tsv")))).length
  let summary := fun (n : Nat) (state : String) =>
    s!"GoMod upstream: {files} files, {n} rows, {state} ({go})"
  let seen := fun (r : Except String String) => match r with
    | .ok l => s!"ok {repr l}"
    | .error e => s!"error {repr e}"
  let isOk := fun (r : Except String String) (want : String) => match r with
    | .ok l => l == want
    | .error _ => false
  let u ← fx.freshFixture
  let r ← (refreshUpstream u go).run
  expect "U1 the committed want.tsv of the fixture is what go mod edit -json prints: unchanged"
    (isOk r (summary rows "unchanged") && (← IO.FS.readFile (u / "want.tsv")) == golden) (seen r)
  IO.FS.writeFile (u / "want.tsv") ("\n".intercalate ((golden.splitOn "\n").eraseIdx 3))
  let r ← (refreshUpstream u go).run
  expect "U2 a deleted row is written back, byte for byte"
    (isOk r (summary rows "written") && (← IO.FS.readFile (u / "want.tsv")) == golden) (seen r)
  let u ← fx.freshFixture
  IO.FS.removeFile (u / "repos" / "cobra" / "go.mod")
  IO.FS.writeFile (u / "want.tsv") "left as it was\n"
  let r ← (refreshUpstream u go).run
  expect "U3 a file that is not fetched is refused, and nothing is written"
    ((match r with | .error e => e.startsWith "GoMod: no repos/cobra/go.mod" | .ok _ => false) &&
      (← IO.FS.readFile (u / "want.tsv")) == "left as it was\n") (seen r)
  let other := fx.tmp / "u" / "elsewhere"
  IO.FS.createDirAll other
  let r ← (refreshUpstream other go).run
  expect "U4 a folder that is not .../upstream/GoMod is refused"
    (match r with | .error e => e.endsWith "--refresh-upstream writes only a .../upstream/GoMod" | .ok _ => false)
    (seen r)

/-- One check's line of the log, on one line whatever its name holds. -/
def logLine (name : String) (ok : Bool) (detail : String) : String :=
  let flat := fun (s : String) => s.map fun c => if c == '\n' || c == '\r' then ' ' else c
  if ok then s!"ok   {flat name}" else s!"FAIL {flat name}: {flat detail}"

/-- Every section, each to its end: a section that throws leaves the checks it made, and one
failed check that names it. -/
def runAll (fx : Fx) : IO (Array (String × Bool × String)) := do
  IO.FS.createDirAll (fx.tmp / "bin")
  IO.FS.writeFile fx.curl fx.stub
  IO.setAccessRights fx.curl { user := { read := true, write := true, execution := true } }
  let results ← IO.mkRef #[]
  let part (name : String) (cases : CheckM Unit) : IO Unit := do
    try cases.run results
    catch e => results.modify (·.push (s!"the {name} cases run to their end", false, toString e))
  part "selftest" (selftestCases fx)
  part "new" (newCases fx)
  part "fixture" (fixtureCases fx)
  part "online" (onlineCases fx)
  part "command line" (cliCases fx)
  part "refresh" (refreshCases fx)
  part "upstream" (upstreamCases fx)
  results.get

end DiffTest

open DiffTest in
public def main (args : List String) : IO UInt32 := do
  unless args.isEmpty do
    IO.eprintln "usage: lake --dir eval/diff test"
    return 2
  -- The binary is eval/diff/.lake/build/bin/mitos-diff-test.
  let bin ← IO.appPath
  let some src := bin.parent >>= (·.parent) >>= (·.parent) >>= (·.parent)
    | IO.eprintln s!"mitos-diff-test: cannot find eval/diff from {bin}"
      return 2
  let corpus := src / ".." / ".." / "examples" / "acme" / "Models" / "GoMod" / "Corpus"
  let fixture := src / ".." / "oracle" / "testdata" / "upstream" / "GoMod"
  let tmp ← IO.FS.createTempDir
  let results ← tryFinally (runAll ({ src, fixture, corpus, tmp } : Fx)) (IO.FS.removeDirAll tmp)
  for (name, ok, detail) in results do IO.println (logLine name ok detail)
  let failed := results.filter (!·.2.1)
  IO.println s!"mitos-diff-test: {results.size} checks, {failed.size} failed"
  return if failed.isEmpty then 0 else 1
