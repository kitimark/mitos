module

public section

namespace Diff

/-!
`pins.tsv` and `licences.tsv`, and `mitos-diff pins`, which checks them against the fetched
upstream files of the GoMod model (`eval/oracle/testdata/upstream/GoMod/`: its `pins.tsv` names each
case's repository, commit, path and blob, and `eval/oracle/trace/fetch-pins.sh` puts the file at
`repos/<case>/<path>`) and, with `--online`, against sum.golang.org and the reviewed licence
sources. No upstream file or licence text is committed. It replaced `check-pins.sh`. `sha256sum` and
`curl` stay external programs.
-/

structure Pin where
  case : String
  module : String
  version : String
  goModHash : String
  repository : String
  licence : String

/-- A row of `licences.tsv`: the reviewed licence of one case, and where its texts come from. -/
structure Licence where
  case : String
  module : String
  version : String
  licence : String
  licenceUrl : String
  licenceHash : String
  noticeUrl : String
  noticeHash : String

/-- A character a case name may hold: `[A-Za-z0-9_-]`. -/
def caseChar (ch : Char) : Bool :=
  ('a' ≤ ch && ch ≤ 'z') || ('A' ≤ ch && ch ≤ 'Z') || ('0' ≤ ch && ch ≤ '9') || ch == '_' ||
    ch == '-'

/-- A case name, which `cases/<case>` and `licences/<case>/` read as one path component. -/
def caseName (c : String) : Bool := !c.toList.isEmpty && c.toList.all caseChar

theorem caseChar_safe {ch : Char} (h : caseChar ch = true) : ch ≠ '/' ∧ ch ≠ '.' := by
  constructor <;> (rintro rfl; revert h; decide)

/-- A case name is one path component below `cases/`: it is not empty and holds no `/` and no
`.`, so it is never `.` or `..` either. -/
theorem caseName_safe {c : String} (h : caseName c = true) :
    c.toList ≠ [] ∧ ∀ ch ∈ c.toList, ch ≠ '/' ∧ ch ≠ '.' := by
  simp only [caseName, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at h
  exact ⟨h.1, fun ch hc => caseChar_safe (h.2 ch hc)⟩

/-- The rows of `file`, a TSV file of `width` columns, in order. A blank line or one that starts
with `#` is skipped. Every other line must have `width` fields, none empty, the first a case name
that no earlier row has. -/
def parseRows (file : String) (width : Nat) (text : String) : Except String (List (List String)) :=
  go 1 (text.splitOn "\n") []
where
  go (n : Nat) : List String → List (List String) → Except String (List (List String))
    | [], acc => .ok acc.reverse
    | line :: rest, acc =>
      if line.isEmpty || line.startsWith "#" then go (n + 1) rest acc
      else
        let fields := line.splitOn "\t"
        let c := fields.headD ""
        if fields.length != width then
          .error s!"{file}:{n}: expected {width} tab-separated fields, found {fields.length}"
        else if fields.any (·.isEmpty) then .error s!"{file}:{n}: a field is empty"
        else if !caseName c then
          .error s!"{file}:{n}: case {c} holds a character outside A-Z, a-z, 0-9, _ and -"
        else if acc.any (·.headD "" == c) then .error s!"{file}:{n}: case {c} listed twice"
        else go (n + 1) rest (fields :: acc)

/-- A row `parseRows` returns: `width` fields, none empty, the first a case name. -/
def RowOk (width : Nat) (r : List String) : Prop :=
  r.length = width ∧ (∀ f ∈ r, f ≠ "") ∧ caseName (r.headD "") = true

private theorem parseRows_go_ok {file : String} {width n : Nat} {lines : List String}
    {acc rows : List (List String)} (hacc : ∀ r ∈ acc, RowOk width r)
    (h : parseRows.go file width n lines acc = .ok rows) : ∀ r ∈ rows, RowOk width r := by
  induction lines generalizing n acc with
  | nil =>
    simp only [parseRows.go, Except.ok.injEq] at h
    subst h
    simpa using hacc
  | cons line rest ih =>
    simp only [parseRows.go] at h
    split at h
    next => exact ih hacc h
    next =>
      split at h
      next => cases h
      next hw =>
        split at h
        next => cases h
        next he =>
          split at h
          next => cases h
          next hc =>
            split at h
            next => cases h
            next =>
              refine ih (fun r hr => ?_) h
              rcases List.mem_cons.mp hr with rfl | hr
              · refine ⟨by simpa using hw, fun f hf => ?_, by simpa using hc⟩
                simp only [Bool.not_eq_true, List.any_eq_false] at he
                simpa using he f hf
              · exact hacc r hr

/-- Every row of a file that parses has `width` fields, none empty, and a case name first, which
`caseName_safe` makes one path component below `cases/` and `licences/`. -/
theorem parseRows_ok {file : String} {width : Nat} {text : String} {rows : List (List String)}
    (h : parseRows file width text = .ok rows) : ∀ r ∈ rows, RowOk width r :=
  parseRows_go_ok (by simp) h

def parsePins (text : String) : Except String (List Pin) := do
  let rows ← parseRows "pins.tsv" 6 text
  return rows.filterMap fun
    | [case, module, version, goModHash, repository, licence] =>
      some { case, module, version, goModHash, repository, licence }
    | _ => none

def parseLicences (text : String) : Except String (List Licence) := do
  let rows ← parseRows "licences.tsv" 8 text
  return rows.filterMap fun
    | [case, module, version, licence, licenceUrl, licenceHash, noticeUrl, noticeHash] =>
      some { case, module, version, licence, licenceUrl, licenceHash, noticeUrl, noticeHash }
    | _ => none

/-- Each pin that `parsePins` returns names its case with a case name. -/
theorem parsePins_case {text : String} {pins : List Pin} (h : parsePins text = .ok pins) :
    ∀ p ∈ pins, caseName p.case = true := by
  cases hr : parseRows "pins.tsv" 6 text with
  | error e => simp [parsePins, hr, bind, Except.bind] at h
  | ok rows =>
    simp only [parsePins, hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro p hp
    obtain ⟨r, hr', hf⟩ := List.mem_filterMap.mp hp
    have hc := (parseRows_ok hr r hr').2.2
    split at hf
    · cases hf
      simpa using hc
    · cases hf

/-- Each licence row that `parseLicences` returns names its case with a case name. -/
theorem parseLicences_case {text : String} {ls : List Licence} (h : parseLicences text = .ok ls) :
    ∀ l ∈ ls, caseName l.case = true := by
  cases hr : parseRows "licences.tsv" 8 text with
  | error e => simp [parseLicences, hr, bind, Except.bind] at h
  | ok rows =>
    simp only [parseLicences, hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro l hl
    obtain ⟨r, hr', hf⟩ := List.mem_filterMap.mp hl
    have hc := (parseRows_ok hr r hr').2.2
    split at hf
    · cases hf
      simpa using hc
    · cases hf

/-- A row of the fixture's `pins.tsv`, the format `eval/oracle/trace/fetch-pins.sh` reads: the
case, which is also the folder under `repos/`, the repository's URL, the commit, the path of the file
there, its Git blob and its licence. -/
structure Fetched where
  case : String
  url : String
  commit : String
  path : String
  blob : String
  licence : String

def parseFetched (text : String) : Except String (List Fetched) := do
  let rows ← parseRows "the fixture's pins.tsv" 6 text
  return rows.filterMap fun
    | [case, url, commit, path, blob, licence] => some { case, url, commit, path, blob, licence }
    | _ => none

/-- A path below a folder: not empty, not absolute, and no part empty, `.` or `..`. -/
def relativePath (p : String) : Bool :=
  !p.isEmpty && !p.startsWith "/" && (p.splitOn "/").all fun s => s != "" && s != "." && s != ".."

theorem relativePath_parts {p : String} (h : relativePath p = true) :
    ∀ s ∈ p.splitOn "/", s ≠ ".." := by
  simp only [relativePath, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, bne_iff_ne,
    ne_eq] at h
  exact fun s hs => (h.2 s hs).2

#guard ["go.mod", "gopls/go.mod"].all relativePath
#guard !(["", "/go.mod", "../go.mod", "a/../go.mod", "a//go.mod", "./go.mod", "a/"].any relativePath)
#guard (parseFetched "# h\ncobra\thttps://x\tc0\tgo.mod\tb0\tMIT\n").toOption.map (·.map (·.path)) ==
  some ["go.mod"]
#guard (parseFetched "cobra\thttps://x\tc0\tgo.mod\tb0\n").toOption.isNone

#guard (parsePins "# header\n\na\tm\tv\th1:x\t-\tMIT").toOption.map (·.map (·.case)) == some ["a"]
#guard (parsePins "a\tm\tv\th1:x\t\tMIT\n").toOption.isNone
#guard (parsePins "../a\tm\tv\th1:x\t-\tMIT\n").toOption.isNone
#guard (parseLicences "a\tm\tv\tMIT\tu\th\t-\t-\na\tm\tv\tMIT\tu\th\t-\t-\n").toOption.isNone

/-- The licences the design allows a pinned case to carry. Another is the owner's call. -/
def allowedLicences : List String := ["Apache-2.0", "BSD-2-Clause", "BSD-3-Clause", "MIT"]

/-! ## The go.mod hash, as go.sum and sum.golang.org print it -/

def base64Chars : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList

/-- Base64 with padding (RFC 4648, section 4). -/
def base64 (bytes : List UInt8) : String :=
  String.ofList (go bytes)
where
  sym (n : Nat) : Char := base64Chars.getD (n % 64) '='
  go : List UInt8 → List Char
    | a :: b :: c :: rest =>
      let n := a.toNat * 65536 + b.toNat * 256 + c.toNat
      [sym (n / 262144), sym (n / 4096), sym (n / 64), sym n] ++ go rest
    | [a, b] =>
      let n := a.toNat * 65536 + b.toNat * 256
      [sym (n / 262144), sym (n / 4096), sym (n / 64), '=']
    | [a] => [sym (a.toNat / 4), sym (a.toNat * 16), '=', '=']
    | [] => []

#guard ["", "f", "fo", "foo", "foob", "fooba", "foobar"].map (base64 ·.toUTF8.toList) ==
  ["", "Zg==", "Zm8=", "Zm9v", "Zm9vYg==", "Zm9vYmE=", "Zm9vYmFy"]
#guard base64 [255, 254, 253, 0] == "//79AA=="

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- The bytes of lower-case hexadecimal, as `sha256sum` prints a digest. -/
def hexBytes : List Char → Option (List UInt8)
  | a :: b :: rest => do
    let hi ← hexDigit a
    let lo ← hexDigit b
    return (hi * 16 + lo).toUInt8 :: (← hexBytes rest)
  | [] => some []
  | [_] => none

#guard hexBytes "00ff1a".toList == some [0, 255, 26]
#guard hexBytes "0F".toList == none
#guard hexBytes "abc".toList == none

/-- The one-line summary that a `go.mod`'s `h1:` hash hashes, as Go's `dirhash.Hash1` writes it:
`<modHex>  go.mod\n`, where `modHex` is the SHA-256 of the `go.mod` in hexadecimal. -/
def goModSummary (modHex : String) : String := s!"{modHex}  go.mod\n"

/-- The `h1:` hash from the summary's SHA-256 in hexadecimal: its bytes in base64. -/
def h1OfSummary (summaryHex : String) : Option String :=
  (hexBytes summaryHex.toList).map ("h1:" ++ base64 ·)

/-- The `go.mod` hashes that a sum.golang.org lookup lists for `module` at `version`: the third
field of each line `<module> <version>/go.mod <hash>`. -/
def goModSums (body module version : String) : List String :=
  (body.splitOn "\n").filterMap fun line =>
    match line.splitOn " " with
    | [m, v, h] => if m == module && v == version ++ "/go.mod" then some h else none
    | _ => none

#guard goModSums "7\nm v1 h1:zip=\nm v1/go.mod h1:mod=\n\ngo.sum database tree\n" "m" "v1" == ["h1:mod="]
#guard goModSums "m v1/go.mod h1:a=\nm/x v1/go.mod h1:b=\n" "m" "v1" == ["h1:a="]

/-! ## Running the check -/

/-- The programs `mitos-diff pins` runs: `sha256sum` always, `curl` with `--online`. The suite puts
stand-ins in their place. -/
structure Tools where
  sha256sum : String := "sha256sum"
  curl : String := "curl"

/-- `cmd args` with `input` on its standard input: the exit code, the standard output as bytes and
the standard error. -/
def runBytes (cmd : String) (args : Array String) (input : ByteArray := .empty) :
    IO (UInt32 × ByteArray × String) := do
  let child ← do
    let (stdin, child) ← (← IO.Process.spawn {
      cmd, args, stdin := .piped, stdout := .piped, stderr := .piped }).takeStdin
    stdin.write input
    stdin.flush
    pure child
  let out ← IO.asTask child.stdout.readBinToEnd .dedicated
  let err ← child.stderr.readToEnd
  let code ← child.wait
  return (code, ← IO.ofExcept out.get, err)

/-- Whether `cmd --version` exits 0. A program that is not there is false: since Lean v4.37 its
spawn throws, where it used to exit 255. -/
def works (cmd : String) : IO Bool := do
  try return (← IO.Process.output { cmd, args := #["--version"] }).exitCode == 0
  catch _ => return false

/-- The SHA-256 of `bytes`, in hexadecimal, from `sha256sum`. -/
def sha256Hex (tools : Tools) (bytes : ByteArray) : IO String := do
  let (code, out, err) ← runBytes tools.sha256sum #["-"] bytes
  let hex := ((String.fromUTF8? out).getD "").splitOn " " |>.headD ""
  unless code == 0 && hex.length == 64 && (hexBytes hex.toList).isSome do
    throw <| IO.userError s!"{tools.sha256sum} failed: {err.trimAscii.toString}"
  return hex

/-- The `h1:` hash of a `go.mod` with these bytes. An unreadable file hashes as `check-pins.sh`
hashed it: the summary of an empty digest. -/
def goModHash (tools : Tools) (bytes : Option ByteArray) : IO String := do
  let modHex ← match bytes with
    | some b => sha256Hex tools b
    | none => pure ""
  let summaryHex ← sha256Hex tools (goModSummary modHex).toUTF8
  match h1OfSummary summaryHex with
  | some h => return h
  | none => throw <| IO.userError s!"{tools.sha256sum} printed {summaryHex}"

/-- `curl -sSf --retry 3 <url>`: the body, or what curl printed on its standard error. -/
def fetch (tools : Tools) (url : String) : IO (Except String ByteArray) := do
  let (code, out, err) ← runBytes tools.curl #["-sSf", "--retry", "3", url]
  return if code == 0 then .ok out else .error err.trimAscii.toString

def isFile (p : System.FilePath) : IO Bool := do
  try return (← p.metadata).type == .file catch _ => return false

/-- The size of `p`, following links, or `none` when it does not exist. -/
def sizeOf (p : System.FilePath) : IO (Option UInt64) := do
  try return some (← p.metadata).byteSize catch _ => return none

/-- `mitos-diff pins` on `dir` and the fetched GoMod fixture `fixture`: the exit code and the lines for
standard error. 0 when every pin matches its fetched bytes, its fixture row and its reviewed licence
row, 1 with a line per problem, 2 on bad input or a missing tool. Offline it reads no licence text,
since none is committed; `--online` checks each reviewed source against its hash. -/
def checkPins (dir fixture : System.FilePath) (online : Bool) (tools : Tools := {}) :
    IO (UInt32 × Array String) := do
  let lines ← IO.mkRef (#[] : Array String)
  let status ← IO.mkRef (0 : UInt32)
  let problem (c msg : String) : IO Unit := do
    lines.modify (·.push s!"{c}: {msg}")
    status.set 1
  let failedFetch (err : String) : IO Unit :=
    unless err.isEmpty do lines.modify (·.push err)
  let checkSource (c name url hash : String) : IO Unit := do
    match ← fetch tools url with
    | .ok body =>
      unless (← sha256Hex tools body) == hash do
        problem c s!"{name} source differs from reviewed hash: {url}"
    | .error err =>
      failedFetch err
      problem c s!"cannot fetch {name} source: {url}"
  try
    unless ← works tools.sha256sum do throw <| IO.userError s!"needs {tools.sha256sum}"
    if online then
      unless ← works tools.curl do throw <| IO.userError "--online needs curl"
    let read (name : String) : IO String := do
      try IO.FS.readFile (dir / name) catch _ => throw <| IO.userError s!"cannot read {name}"
    let pinsText ← read "pins.tsv"
    let licencesText ← read "licences.tsv"
    let fetchedText ← try IO.FS.readFile (fixture / "pins.tsv")
      catch _ => throw <| IO.userError "cannot read the fixture's pins.tsv"
    let licences ← IO.ofExcept (parseLicences licencesText)
    let pins ← IO.ofExcept (parsePins pinsText)
    let fetched ← IO.ofExcept (parseFetched fetchedText)
    if pins.isEmpty then throw <| IO.userError "pins.tsv has no pins"
    for p in pins do
      let some r := licences.find? (·.case == p.case)
        | problem p.case "no reviewed licence row"
          continue
      if p.module != r.module || p.version != r.version || p.licence != r.licence then
        problem p.case "pin does not match reviewed licence metadata"
      let some f := fetched.find? (·.case == p.case)
        | problem p.case "the fixture's pins.tsv has no row"
          continue
      if f.url != p.repository then
        problem p.case s!"pins.tsv names {p.repository}, the fixture's row {f.url}"
      unless relativePath f.path do
        problem p.case s!"the fixture's path {f.path} is not a path below the repository"
        continue
      let rel := s!"repos/{p.case}/{f.path}"
      let modFile := fixture / "repos" / p.case / f.path
      unless ← isFile modFile do
        problem p.case s!"no go.mod at {rel} in the fixture: run eval/oracle/trace/fetch-pins.sh on it"
        continue
      let got ← goModHash tools (← try some <$> IO.FS.readBinFile modFile catch _ => pure none)
      unless got == p.goModHash do
        problem p.case s!"pins.tsv says {p.goModHash}, {rel} hashes to {got}"
      if online then
        let url := s!"https://sum.golang.org/lookup/{p.module}@{p.version}"
        match ← fetch tools url with
        | .ok body =>
          match goModSums ((String.fromUTF8? body).getD "") p.module p.version with
          | [] => problem p.case s!"sum.golang.org lists no {p.module} {p.version}/go.mod hash"
          | sums =>
            unless sums == [p.goModHash] do
              problem p.case s!"pins.tsv says {p.goModHash}, sum.golang.org says {", ".intercalate sums}"
        | .error err =>
          failedFetch err
          problem p.case s!"cannot fetch {url}"
        checkSource p.case "LICENSE" r.licenceUrl r.licenceHash
        if r.noticeUrl != "-" then
          checkSource p.case "NOTICE" r.noticeUrl r.noticeHash
      if r.noticeUrl == "-" && r.noticeHash != "-" then
        problem p.case "NOTICE hash without a source URL"
      unless allowedLicences.contains p.licence do
        problem p.case s!"licence {p.licence} is not one of the four the design allows; the owner decides"
      if p.module.any Char.isUpper then
        problem p.case "module path has an upper-case letter, which the proxy escapes"
    for r in licences do
      unless pins.any (·.case == r.case) do problem r.case "reviewed licence row has no pin"
    for f in fetched do
      unless pins.any (·.case == f.case) do problem f.case "the fixture's row has no pin"
    return (← status.get, ← lines.get)
  catch e =>
    return (2, (← lines.get).push s!"mitos-diff pins: {e}")

def pinsUsage : String := "usage: mitos-diff pins <dir> <fixture> [--online]
  <dir>/pins.tsv                     case, module, version, go.mod hash, repository, licence
  <dir>/licences.tsv                 case, module, version, licence, LICENSE URL and SHA-256,
                                     NOTICE URL and SHA-256 (- if none)
  <fixture>/pins.tsv                 case, repository, commit, path, blob, licence
  <fixture>/repos/<case>/<path>      the fetched go.mod: hashes to the pin's go.mod hash
<fixture> is eval/oracle/testdata/upstream/GoMod, after eval/oracle/trace/fetch-pins.sh.
Each pin must match its licence row and its fixture row, and its licence must be Apache-2.0,
BSD-2-Clause, BSD-3-Clause or MIT. --online also fetches each go.mod hash from sum.golang.org and
each licence source with curl, and checks the source against its reviewed hash. Prints one line per
problem on standard error. Exit 0 when there is none, 1 when there is one, 2 on bad input or a
missing tool."

/-- The directory, the fixture and whether `--online` is set, or `none` for arguments the command
does not take. -/
def parsePinsArgs : List String → Option (String × String × Bool)
  | [dir, corpus] =>
    if dir.startsWith "-" || corpus.startsWith "-" then none else some (dir, corpus, false)
  | [dir, corpus, "--online"] =>
    if dir.startsWith "-" || corpus.startsWith "-" then none else some (dir, corpus, true)
  | _ => none

theorem parsePinsArgs_takes :
    parsePinsArgs ["eval/diff", "c"] = some ("eval/diff", "c", false) ∧
      parsePinsArgs ["eval/diff", "c", "--online"] = some ("eval/diff", "c", true) := by
  simp [parsePinsArgs]

theorem parsePinsArgs_refuses :
    parsePinsArgs [] = none ∧ parsePinsArgs ["--online"] = none ∧ parsePinsArgs ["eval/diff"] = none ∧
      parsePinsArgs ["eval/diff", "--online"] = none ∧
      parsePinsArgs ["--online", "eval/diff", "c"] = none ∧
      parsePinsArgs ["d", "c", "--refresh"] = none ∧ parsePinsArgs ["d", "c", "--online", "x"] = none := by
  simp [parsePinsArgs]

def pinsMain (args : List String) : IO UInt32 := do
  let some (dir, corpus, online) := parsePinsArgs args
    | IO.eprintln pinsUsage
      return 2
  let (code, lines) ← checkPins dir corpus online
  for l in lines do IO.eprintln l
  return code

end Diff
