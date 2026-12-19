module

public import MitosGateTest.Cases
public import MitosGateTest.Suite
meta import MitosGateTest.Suite
public import MitosGateTest.Workspace
public import Lean.Data.Json

@[expose] public section

/-!
`mitos-gate workflow parse`, `leaves` and `placement` on the gate binary: the cases of the retired
`gate/workflow-test.sh`, `workflow-check.py` and `workflow-placement-check.py`.

`parse` and `leaves` read each case of `gate/workflow-fixtures/cases.json` and the generated
structure and line-work cases, and exit 0 with the same leaves or 1 with the same refusal on
standard error, and `parse` prints nothing. Both verbs read every live workflow and the setup
action, exit 2 on an unreadable file or a bad argument list, and print no `PANIC`. An accepted
file's leaves rebuild into one tree: `buildTree` is the rebuild, as `gate/workflow_tree.py`'s
`tree` does it, and a rebuilt tree flattens back to the leaves. `placement` refuses each mutation of
two workflows at the line that holds it and accepts each control. What stays in Python is the test
of `gate/workflow_tree.py` and of the two scripts that read it, `gate/workflow-tree-check.py`.
-/

namespace MitosGateTest.Suite.WorkflowCli

open System (FilePath)
open Lean (Json)

/-- The bound on one `workflow` call, as the scripts gave `subprocess.run`. -/
def childMs : Nat := 20000

/-- `s` written `n` times. -/
def rep (s : String) (n : Nat) : String := String.join (List.replicate n s)

def wf (root : FilePath) (args : Array String) : IO IO.Process.Output :=
  Workspace.runGate root (#["workflow"] ++ args) (some root) (timeoutMs := some childMs)

def noPanic (r : IO.Process.Output) : Bool := !Workspace.has r.stderr "PANIC"

/-- The first 300 characters of `s`, for a failure's detail. -/
def clip (s : String) : String := if s.length > 300 then String.ofList (s.toList.take 300) ++ "..." else s

/-- The lines of `s`, a final newline ending the last line and starting none. -/
def lineList (s : String) : List String :=
  let ls := s.splitOn "\n"
  if ls.getLast? == some "" then ls.dropLast else ls

/-! ## The tree that a file's leaves rebuild into -/

inductive Node where
  | txt (s : String)
  | emptyMap
  | emptySeq
  | map (kvs : Array (String × Node))
  | seq (xs : Array Node)

instance : Inhabited Node := ⟨.emptyMap⟩

inductive Seg where
  | key (k : String)
  | idx (i : Nat)

def Seg.ofJson : Json → Except String Seg
  | .str s => .ok (.key s)
  | j => match j.getNat? with
    | .ok n => .ok (.idx n)
    | .error _ => .error s!"path segment {j.compress} is neither text nor a count"

/-- The collection that a path continues in. -/
def fresh : List Seg → Node
  | .idx _ :: _ => .seq #[]
  | _ => .map #[]

/-- Add the leaf `val` at `path` to `node` as a tree grows from the leaves in order: a key not yet
in a map, the next index of a sequence, or the last child of either, and never a child of a leaf
or of an empty collection. -/
partial def insertAt (node : Node) (path : List Seg) (val : Node) : Except String Node :=
  match path with
  | [] => .error "empty path"
  | seg :: rest =>
    let last := rest.isEmpty
    match node, seg with
    | .map kvs, .key k =>
      match kvs.findIdx? (·.1 == k) with
      | some j =>
        if last then .error s!"duplicate leaf at {k}" else do
          let c ← insertAt kvs[j]!.2 rest val
          pure (.map (kvs.set! j (k, c)))
      | none =>
        if last then pure (.map (kvs.push (k, val))) else do
          let c ← insertAt (fresh rest) rest val
          pure (.map (kvs.push (k, c)))
    | .seq xs, .idx i =>
      if i == xs.size then
        if last then pure (.seq (xs.push val)) else do
          let c ← insertAt (fresh rest) rest val
          pure (.seq (xs.push c))
      else if i + 1 == xs.size && !last then do
        let c ← insertAt xs[i]! rest val
        pure (.seq (xs.set! i c))
      else .error s!"index {i} does not extend a sequence of {xs.size}"
    | _, _ => .error "the path does not extend the tree"

def leafParts (j : Json) : Except String (List Seg × Node) := do
  let segs ← (← (← j.getObjVal? "path").getArr?).toList.mapM Seg.ofJson
  let v ← j.getObjVal? "value"
  let node ← match v with
    | .str s => pure (Node.txt s)
    | _ =>
      if v == Json.mkObj [] then pure Node.emptyMap
      else if v == Json.arr #[] then pure Node.emptySeq
      else throw s!"leaf value {v.compress} is not text or an empty collection"
  pure (segs, node)

/-- The tree of `leaves`, or why they are no tree: a path that does not extend it, a leaf under an
empty collection or a text, a repeated leaf, a root that is not one empty mapping. -/
def buildTree (leaves : Array Json) : Except String Node := do
  let mut root : Node := .map #[]
  for l in leaves do
    let (segs, val) ← leafParts l
    match segs with
    | [] =>
      match root, val with
      | .map kvs, .emptyMap =>
        if kvs.isEmpty then root := .emptyMap else throw "root is not a mapping"
      | _, _ => throw "root is not a mapping"
    | _ => root ← insertAt root segs val
  pure root

def leafJson (path : Array Json) (v : Json) : Json :=
  Json.mkObj [("path", Json.arr path), ("value", v)]

/-- The leaves of a tree, in order. -/
partial def Node.flat (path : Array Json) : Node → Array Json
  | .txt s => #[leafJson path (.str s)]
  | .emptyMap => #[leafJson path (Json.mkObj [])]
  | .emptySeq => #[leafJson path (Json.arr #[])]
  | .map kvs =>
    if kvs.isEmpty then #[leafJson path (Json.mkObj [])]
    else kvs.foldl (fun a (k, c) => a ++ c.flat (path.push (.str k))) #[]
  | .seq xs => Id.run do
    if xs.isEmpty then return #[leafJson path (Json.arr #[])]
    let mut a := #[]
    for i in [0:xs.size] do
      a := a ++ xs[i]!.flat (path.push (Lean.toJson i))
    return a

/-- `none` when `leaves` rebuild into a tree that flattens back to them. -/
def treeFailure (leaves : Array Json) : Option String :=
  match buildTree leaves with
  | .error why => some s!"leaves build no tree: {why}"
  | .ok t => if t.flat #[] == leaves then none else some "the tree flattens to other leaves"

/-- The 17 malformed leaf lists of `gate/workflow-tree-check.py`: none of them is a tree. -/
def malformedLeaves : List String :=
  [ "[{\"path\":[\"a\"],\"value\":\"x\"},{\"path\":[\"a\"],\"value\":\"y\"}]",
    "[{\"path\":[\"a\"],\"value\":\"x\"},{\"path\":[\"a\",\"b\"],\"value\":\"y\"}]",
    "[{\"path\":[\"a\"],\"value\":[]},{\"path\":[\"a\",0],\"value\":\"y\"}]",
    "[{\"path\":[\"a\",1],\"value\":\"x\"}]",
    "[{\"path\":[\"a\",0],\"value\":\"x\"},{\"path\":[\"a\",0],\"value\":\"y\"}]",
    "[{\"path\":[\"a\",0],\"value\":\"x\"},{\"path\":[\"a\",\"k\"],\"value\":\"y\"}]",
    "[{\"path\":[0],\"value\":\"x\"}]",
    "[{\"path\":[],\"value\":\"x\"}]",
    "[{\"path\":[],\"value\":[]}]",
    "[{\"path\":[\"a\"],\"value\":\"x\"},{\"path\":[],\"value\":{}}]",
    "[{\"path\":[],\"value\":{}},{\"path\":[\"a\"],\"value\":\"x\"}]",
    "[{\"path\":[\"a\"],\"value\":1}]",
    "[{\"path\":[\"a\"],\"value\":{\"b\":\"c\"}}]",
    "[{\"path\":[\"a\"],\"value\":{}},{\"path\":[\"a\",\"b\"],\"value\":\"y\"}]",
    "[{\"path\":[],\"value\":{}},{\"path\":[],\"value\":{}}]",
    "[{\"path\":[\"a\"],\"value\":0}]",
    "[{\"path\":[\"a\"],\"value\":null}]" ]

/-- Leaves that `buildTree` accepts and `Node.flat` writes in another order: a key of a mapping
that comes back after a sibling. -/
def interleavedLeaves : String :=
  "[{\"path\":[\"a\",\"b\"],\"value\":\"x\"},{\"path\":[\"c\"],\"value\":\"y\"},{\"path\":[\"a\",\"d\"],\"value\":\"z\"}]"

def parseLeaves (s : String) : Array Json :=
  match Json.parse s with
  | .ok (.arr a) => a
  | _ => #[]

/-! ## A case of `parse` and `leaves` -/

inductive Want where
  | leaves (ls : Array Json)
  | refusal (suffix : String)
  | refusalContains (part : String)

def leavesOf (out : String) : Except String (Array Json) :=
  (lineList out).toArray.mapM Json.parse

/-- Why `parse` and `leaves` on `file` differ from `want`, or the empty string. -/
def judge (root : FilePath) (file : FilePath) (want : Want) : IO String := do
  let f := file.toString
  let p ← wf root #["parse", f]
  let d ← wf root #["leaves", f]
  if !noPanic p || !noPanic d then return s!"PANIC: {clip p.stderr} {clip d.stderr}"
  if !p.stdout.isEmpty then return s!"parse printed: {clip p.stdout}"
  match want with
  | .leaves expected =>
    unless p.exitCode == 0 && d.exitCode == 0 do
      return s!"exit {p.exitCode} and {d.exitCode}, stderr: {clip p.stderr} {clip d.stderr}"
    unless p.stderr.isEmpty && d.stderr.isEmpty do
      return s!"stderr: {clip p.stderr} {clip d.stderr}"
    match leavesOf d.stdout with
    | .error e => return s!"leaves printed no JSON lines: {e}"
    | .ok actual =>
      if actual != expected then
        return s!"leaves: {clip (Json.arr actual).compress}, want {clip (Json.arr expected).compress}"
      return (treeFailure actual).getD ""
  | _ =>
    unless p.exitCode == 1 && d.exitCode == 1 do
      return s!"exit {p.exitCode} and {d.exitCode}, stderr: {clip p.stderr} {clip d.stderr}"
    unless d.stdout.isEmpty do return s!"leaves printed: {clip d.stdout}"
    unless p.stderr == d.stderr do return s!"stderr differs: {clip p.stderr} and {clip d.stderr}"
    match want with
    | .refusal s =>
      if p.stderr == f ++ s ++ "\n" then return ""
      else return s!"stderr: {clip p.stderr}, want {clip (f ++ s)}"
    | .refusalContains s =>
      if Workspace.has p.stderr s then return ""
      else return s!"stderr: {clip p.stderr}, want it to contain {clip s}"
    | _ => return ""

/-- One check of a case: `file` holds `source` (when given), and `parse` and `leaves` give `want`. -/
def caseOn (root : FilePath) (name : String) (file : FilePath) (want : Want) : CheckM Unit := do
  let why ← judge root file want
  expect name why.isEmpty why

def caseOf (root tmp : FilePath) (name source : String) (want : Want) (file := name ++ ".yml") :
    CheckM Unit := do
  IO.FS.writeFile (tmp / file) source
  caseOn root name (tmp / file) want

def leafAt (path : List Json) (v : Json) : Json := leafJson path.toArray v

def jk (s : String) : Json := Json.str s
def jn (n : Nat) : Json := Lean.toJson n

def textLeaf (path : List Json) (s : String) : Want := .leaves #[leafAt path (Json.str s)]

/-- The refusal of a source that does too much work, as `workflow-check.py` computed it. -/
def work (source : String) : Nat := Id.run do
  let mut n := 0
  let mut pos := 0
  for b in source.toUTF8.toList do
    pos := pos + 1
    if b == 10 then n := n + pos
  return n

def workRefusal (source : String) : Want :=
  .refusal s!": refused: cumulative line-prefix bytes {work source} exceeds 16777216"

def budget : Want := .refusal ": refused: 2049 structural characters exceeds 2048"

/-- Every workflow of `.github/workflows/` under `repo`, `.yml` before `.yaml`, each sorted. -/
def workflows (repo : FilePath) : IO (Array FilePath) := do
  let dir := repo / ".github" / "workflows"
  let names := (← dir.readDir).map (·.fileName)
  let by' (ext : String) := (names.filter (·.endsWith ext)).qsort (· < ·)
  return (by' ".yml" ++ by' ".yaml").map fun (n : String) => dir / n

/-- The text before the first `sep` and the text after it, when `sep` occurs. -/
def partition (s sep : String) : String × Option String :=
  match s.splitOn sep with
  | a :: b :: rest => (a, some (sep.intercalate (b :: rest)))
  | _ => (s, none)

def replaceFirst (s pat new : String) : String :=
  match partition s pat with
  | (a, some b) => a ++ new ++ b
  | (a, none) => a

def expectDistinct (group : String) (names : List String) : CheckM Unit :=
  expect s!"{group}: the names of the cases run at once are distinct" (names.eraseDups.length == names.length)
    s!"{names.filter fun n => (names.filter (· == n)).length > 1}"

def run (ctx : Context) : CheckM Unit := do
  let root := ctx.root
  let fixtures := root / "gate" / "workflow-fixtures"
  let cases ← match Json.parse (← IO.FS.readFile (fixtures / "cases.json")) with
    | .ok (.arr a) => pure a
    | _ => throw <| IO.userError "cases.json is not an array"
  let ci ← IO.FS.readFile (root / ".github" / "workflows" / "ci.yml")
  IO.FS.withTempDir fun tmp => do
    -- the tree check refuses what is no tree
    for (s, n) in malformedLeaves.zipIdx do
      expect s!"tree: malformed leaf list {n} is no tree"
        ((parseLeaves s).size > 0 && (treeFailure (parseLeaves s)).isSome) s
    expect "tree: leaves that rebuild into a tree in another order are refused"
      ((buildTree (parseLeaves interleavedLeaves)).toOption.isSome &&
        (treeFailure (parseLeaves interleavedLeaves)) == some "the tree flattens to other leaves")
      interleavedLeaves
    for (s, n) in ["[{\"path\":[\"a\"],\"value\":\"x\"}]", "[{\"path\":[],\"value\":{}}]"].zipIdx do
      expect s!"tree: well-formed leaf list {n} is a tree"
        ((parseLeaves s).size > 0 && (treeFailure (parseLeaves s)).isNone) s

    -- the fixtures
    let fixtureCases ← cases.toList.mapM fun c => do
      let name ← IO.ofExcept (c.getObjValAs? String "name")
      let want : Want ←
        match c.getObjVal? "leaves" with
        | .ok (.arr ls) => pure (.leaves ls)
        | _ => match c.getObjValAs? String "refusal", c.getObjValAs? String "refusal_contains" with
          | .ok s, _ => pure (.refusal s)
          | _, .ok s => pure (.refusalContains s)
          | _, _ => throw <| IO.userError s!"case {name} has no leaves or refusal"
      match c.getObjValAs? String "file", c.getObjValAs? String "source" with
      | .ok file, _ => pure (caseOn root s!"cases.json: {name}" (fixtures / file) want)
      | _, .ok source =>
        pure (caseOf root tmp s!"cases.json: {name}" source want (file := name ++ ".yml"))
      | _, _ => throw <| IO.userError s!"case {name} has no file or source"
    let fixtureNames ← cases.toList.mapM fun c => IO.ofExcept (c.getObjValAs? String "name")
    expectDistinct "cases.json" fixtureNames
    runCases ctx ctx.jobs fixtureCases

    -- a copy of ci.yml with one change
    for (code, char) in [("U+000D", "\r"), ("U+0009", "\t"), ("U+0085", "\x85"),
        ("U+2028", "\u2028"), ("U+2029", "\u2029")] do
      caseOf root tmp s!"copied-control {code}" (ci ++ "\n# control" ++ char ++ "\n")
        (.refusalContains "outside LF and printable ASCII") (file := "control.yml")
    caseOf root tmp "copied-block"
      (ci ++ "\n# x: |\nshapeA: plain\nshapeB:\n  - name: |\n    run: echo ok\n")
      (.refusalContains "empty block scalar")
    let escaped := tmp / "copied-escape.yml"
    IO.FS.writeFile escaped (ci ++ "run: \"echo ${{ \\x6eeeds.decide.outputs.pr }}\"\n")
    let p ← wf root #["parse", escaped.toString]
    let d ← wf root #["leaves", escaped.toString]
    expect "copied-escape: parse accepts it with no output"
      (p.exitCode == 0 && p.stdout.isEmpty && p.stderr.isEmpty && noPanic p) s!"{repr p.exitCode} {clip p.stdout} {clip p.stderr}"
    expect "copied-escape: leaves holds the decoded run leaf"
      (d.exitCode == 0 && d.stderr.isEmpty && noPanic d &&
        (leavesOf d.stdout).toOption.any (·.contains
          (leafAt [jk "run"] (Json.str "echo ${{ needs.decide.outputs.pr }}"))))
      s!"exit {d.exitCode}, stderr {clip d.stderr}"

    -- an unreadable file and a bad argument list
    for verb in ["parse", "leaves"] do
      let missing ← wf root #[verb, (tmp / "missing.yml").toString]
      expect s!"{verb}: a missing file exits 2 with `workflow: cannot read`"
        (missing.exitCode == 2 && missing.stdout.isEmpty && Workspace.has missing.stderr "workflow: cannot read" &&
          noPanic missing)
        s!"exit {missing.exitCode}, stdout {clip missing.stdout}, stderr {clip missing.stderr}"
      let invalid := tmp / "invalid-utf8.yml"
      IO.FS.writeBinFile invalid (ByteArray.mk #[0x61, 0x3a, 0x20, 0xff, 0x0a])
      let out ← wf root #[verb, invalid.toString]
      expect s!"{verb}: a file that is not UTF-8 exits 2 with `workflow: cannot read`"
        (out.exitCode == 2 && out.stdout.isEmpty && Workspace.has out.stderr "workflow: cannot read" &&
          noPanic out)
        s!"exit {out.exitCode}, stdout {clip out.stdout}, stderr {clip out.stderr}"
    for args in [#[], #["parse"], #["leaves"], #["other", "missing"], #["parse", "one", "two"]] do
      let out ← wf root args
      expect s!"usage: workflow {" ".intercalate args.toList} exits 2 with the usage"
        (out.exitCode == 2 && out.stdout.isEmpty && Workspace.has out.stderr "usage:" && noPanic out)
        s!"exit {out.exitCode}, stdout {clip out.stdout}, stderr {clip out.stderr}"

    -- the byte and bracket caps
    let cap := tmp / "cap.yml"
    for (name, text) in [("cap: 65535 bytes", "a: " ++ rep "x" 65533),
        ("cap: 1024 opening brackets in a quoted scalar", "a: \"" ++ rep "[" 1024 ++ "\"\n")] do
      IO.FS.writeFile cap text
      let out ← wf root #["parse", cap.toString]
      expect name (out.exitCode == 0 && out.stdout.isEmpty && out.stderr.isEmpty && noPanic out)
        s!"exit {out.exitCode}, stdout {clip out.stdout}, stderr {clip out.stderr}"

    -- the structure budget
    let zeros (n : Nat) : List Json := List.replicate n (jn 0)
    let compactAt (n : Nat) : Want := .leaves #[leafAt (jk "a" :: zeros n) (Json.str "x")]
    let under := "a:\n" ++ rep "- " 32765 ++ "x\n"
    expect "compact-under-byte-cap: the source is 65535 bytes" (under.utf8ByteSize == 65535)
      s!"{under.utf8ByteSize}"
    let structCases : List (String × String × Want) :=
      [ ("compact-at-budget", "a:\n" ++ rep "- " 2047 ++ "x\n", compactAt 2047),
        ("compact-over-budget", "a:\n" ++ rep "- " 2048 ++ "x\n", budget),
        ("compact-under-byte-cap", under,
          .refusal ": refused: 32766 structural characters exceeds 2048"),
        ("compact-over-byte-cap", "a:\n" ++ rep "- " 32766 ++ "x\n",
          .refusal ": refused: 65537 bytes exceeds 65536"),
        ("flat-flow-at-budget", "a: [" ++ ",".intercalate (List.replicate 2047 "x") ++ "]\n",
          .leaves ((List.range 2047).map fun n => leafAt [jk "a", jn n] (Json.str "x")).toArray),
        ("flat-flow-over-budget", "a: [" ++ ",".intercalate (List.replicate 2048 "x") ++ "]\n", budget),
        ("mixed-structure-over-budget",
          "a:\n" ++ rep "- " 1024 ++ rep "[" 1024 ++ "x" ++ rep "]" 1024, budget),
        ("mixed-structure-at-budget", "a:\n" ++ rep "- " 2046 ++ "[x]\n", compactAt 2047),
        ("multiline-sequence-over-budget", "a:\n" ++ rep "- x\n" 2048, budget),
        ("multiline-mapping-over-budget",
          String.join ((List.range 2049).map fun n => s!"k{n}: x\n"), budget),
        ("multiline-explicit-keys-over-budget", rep "? x\n" 2049, budget),
        ("structure-before-parse", rep "- " 2049 ++ "'", budget),
        ("char-before-structure", "a:\n\t" ++ rep "- " 2049,
          .refusal ":2: refused: character U+0009 outside LF and printable ASCII"),
        ("openers-before-structure", rep "[" 1025 ++ rep "-" 2049,
          .refusal ": refused: 1025 opening brackets exceeds 1024"),
        ("directive-before-structure", "%FOO\na: " ++ rep "-" 2049, .refusal ": refused: directive") ]
      ++ (["-", "?", ":", ","].flatMap fun m =>
        ([("double-quoted", "a: \"", "\"\n"), ("single-quoted", "a: '", "'\n"),
          ("literal-block", "a: |\n  ", "\n"), ("comment", "a: x\n# ", "\n")].map
          fun (label, pre, post) => (s!"raw-punctuation-data {m} in a {label}", pre ++ rep m 2048 ++ post, budget))
        ++ [(s!"quoted-punctuation-at-budget {m}", "a: \"" ++ rep m 2047 ++ "\"\n",
          textLeaf [jk "a"] (rep m 2047))])
    expectDistinct "structure" (structCases.map (·.1))
    runCases ctx ctx.jobs <| structCases.map fun (name, source, want) =>
      caseOf root tmp s!"structure: {name}" source want (file := name ++ ".yml")

    -- the line-prefix work budget
    let bound := 16777216
    let mut workCases : List (String × String × Want) := []
    for delta in [(-1 : Int), 0, 1] do
      let source := "a: x\n" ++ rep "\n" 5786 ++ "#" ++ rep "x" (Int.toNat (697 + delta)) ++ "\n"
      expect s!"work-boundary {delta}: the source does {bound + delta} work"
        (Int.ofNat (work source) == bound + delta) s!"{work source}"
      workCases := workCases ++ [(s!"work-boundary-{delta}", source,
        if delta ≤ 0 then textLeaf [jk "a"] "x" else workRefusal source)]
    let lines400 := rep " x\n" 400
    let overWork : List (String × String) :=
      [ ("blank", "a: x\n" ++ rep "\n" 6000),
        ("comments", rep "# x\n" 3000 ++ "a: x\n"),
        ("plain", "a: " ++ rep "x" 50000 ++ "\n" ++ lines400),
        ("single", "a: '" ++ rep "x" 50000 ++ "\n" ++ lines400 ++ " x'\n"),
        ("double", "a: \"" ++ rep "x" 50000 ++ "\n" ++ lines400 ++ " x\"\n"),
        ("escaped", "a: \"" ++ rep "x" 50000 ++ "\\\n" ++ rep " x\\\n" 400 ++ " x\"\n"),
        ("literal", "a: |\n " ++ rep "x" 50000 ++ "\n" ++ lines400),
        ("folded", "a: >\n " ++ rep "x" 50000 ++ "\n" ++ lines400),
        ("multiple-scalars", "a: " ++ rep "x" 25000 ++ "\n" ++ rep " x\n" 225 ++ "b: " ++ rep "x" 25000
          ++ "\n" ++ rep " x\n" 225),
        ("root", rep "x\n" 4096),
        ("root-single", "'" ++ rep "x\n" 4095 ++ "x'\n"),
        ("root-double", "\"" ++ rep "x\n" 4095 ++ "x\"\n"),
        ("document-ends", rep "...\n" 3000),
        ("compact-and-ends", "a:\n" ++ rep "- " 2047 ++ "x\n" ++ rep "...\n" 2500),
        ("malformed", "a: '" ++ rep "x" 50000 ++ "\n" ++ lines400),
        ("anchor", "a: &x b\n" ++ rep "\n" 6000),
        ("duplicate", "a: x\na: y\n" ++ rep "\n" 6000),
        ("comment-expression", "a: x # ${{ x }}\n" ++ rep "\n" 6000),
        ("created-expression", "a: \"\\x24{{\"\n" ++ rep "\n" 6000) ]
    for (name, source) in overWork do
      expect s!"work-over-{name}: the source is over the work bound and within 65536 bytes"
        (work source > bound && source.utf8ByteSize ≤ 65536) s!"{work source}, {source.utf8ByteSize} bytes"
      workCases := workCases ++ [("work-over-" ++ name, source, workRefusal source)]
    let over := "a: x\n" ++ rep "\n" 5786 ++ "#" ++ rep "x" 698 ++ "\n"
    let many := "a: x\n" ++ rep "\n" 1024
    workCases := workCases ++
      [ ("work-short-many-lines", many, textLeaf [jk "a"] "x"),
        ("work-unterminated-last-line", many ++ "# tail", textLeaf [jk "a"] "x"),
        ("work-root-last", rep "x\n" 4095, .refusal ": refused: root is not a mapping"),
        ("work-blanks-last", rep "\n" 5792, .refusal ": refused: expected one document, found 0"),
        ("work-blanks-first", rep "\n" 5793, workRefusal (rep "\n" 5793)),
        ("bytes-before-work", over ++ rep "x" (65537 - over.utf8ByteSize),
          .refusal ": refused: 65537 bytes exceeds 65536"),
        ("char-before-work", over ++ "\t",
          .refusal ":5789: refused: character U+0009 outside LF and printable ASCII"),
        ("openers-before-work", "a: \"" ++ rep "[" 1025 ++ "\"\n" ++ over,
          .refusal ": refused: 1025 opening brackets exceeds 1024"),
        ("directive-before-work", "%FOO\n" ++ over, .refusal ": refused: directive"),
        ("structure-before-work", "a: " ++ rep "-" 2048 ++ rep "\n" 6000, budget),
        ("work-within-anchor", "a: &x b\n" ++ rep "\n" 1024, .refusal ": refused at a: anchor"),
        ("work-within-duplicate", "a: x\na: y\n" ++ rep "\n" 1024,
          .refusal ": refused at a: duplicate key a (ignoring ASCII case)"),
        ("work-within-comment-expression", "a: x # ${{ x }}\n" ++ rep "\n" 1024,
          .refusal ":1: refused: ${{ in a comment"),
        ("work-within-created-expression", "a: \"\\x24{{\"\n" ++ rep "\n" 1024,
          .refusal ": refused: expression count differs (text 0, leaves 1)"),
        ("work-within-preserved-expression", "a: ${{ x }}\n" ++ rep "\n" 1024,
          textLeaf [jk "a"] "${{ x }}") ]
    expectDistinct "line work" (workCases.map (·.1))
    runCases ctx ctx.jobs <| workCases.map fun (name, source, want) =>
      caseOf root tmp s!"line work: {name}" source want (file := name ++ ".yml")

    -- the live workflows and the setup action
    let live ← workflows root
    let names := live.toList.map (·.fileName.getD "")
    expect "live: ci, nightly, owner-ping and land-command are among the workflows"
      (["ci.yml", "nightly.yml", "owner-ping.yml", "land-command.yml"].all names.contains) s!"{names}"
    for file in live ++ #[root / ".github" / "actions" / "setup" / "action.yml"] do
      let p ← wf root #["parse", file.toString]
      let d ← wf root #["leaves", file.toString]
      let tree := (leavesOf d.stdout).toOption.bind treeFailure
      let tag := (file.parent.bind (·.fileName)).getD "" ++ "/" ++ file.fileName.getD ""
      expect s!"live {tag}: both verbs exit 0 with no output, and the leaves rebuild into a tree"
        (p.exitCode == 0 && d.exitCode == 0 && p.stdout.isEmpty && p.stderr.isEmpty && d.stderr.isEmpty &&
          noPanic p && noPanic d &&
          (leavesOf d.stdout).toOption.isSome && tree.isNone)
        s!"exit {p.exitCode} and {d.exitCode}, stderr {clip p.stderr} {clip d.stderr}, tree {tree}"

    -- the workflow discovery of this suite
    let sandbox := tmp / "discovery"
    IO.FS.createDirAll (sandbox / ".github" / "workflows")
    IO.FS.writeFile (sandbox / ".github" / "workflows" / "two.yaml") "a: x\n"
    expect "discovery: a sandbox whose only workflow is .yaml finds it"
      ((← workflows sandbox).toList.map (·.fileName.getD "") == ["two.yaml"]) ""
    IO.FS.writeFile (sandbox / ".github" / "workflows" / "one.yml") "a: x\n"
    expect "discovery: .yml before .yaml, each sorted"
      ((← workflows sandbox).toList.map (·.fileName.getD "") == ["one.yml", "two.yaml"]) ""

    -- `placement`
    let needs := "${{ needs.d.outputs.p }}"
    let prefix_ := "jobs:\n  a:\n    steps:\n"
    let ghScript := "      - uses: actions/github-script@f28e40c7f34bde8b3046d885e986cb6290c5673b\n        with:\n"
    let placed : List (String × String × String) :=
      [ ("shape-a", prefix_ ++ "      # x: |\n      - run: echo " ++ needs ++ "\n", "rule N"),
        ("shape-b", prefix_ ++ "      - name: |\n          step\n        run: echo " ++ needs ++ "\n", "rule N"),
        ("shape-d", prefix_ ++ "      - run: \"${{ \\x6eeeds.d.outputs.p }}\"\n", "rule N"),
        ("shape-d2", prefix_ ++ "      - run: \"\\x24{{ needs.d.outputs.p }}\"\n", "expression count differs"),
        ("alias", prefix_ ++ "      - run: *answers\n", "alias"),
        ("to-json", prefix_ ++ "      - run: toJSON(needs)\n", "rule N"),
        ("computed", prefix_ ++ "      - run: needs.decide[format('{0}puts','out')]\n", "rule N"),
        ("from-json", prefix_ ++ "      - run: fromJSON(toJSON(needs)).decide.outputs.answers\n", "rule N"),
        ("upper-needs", prefix_ ++ "      - run: NEEDS.x\n", "rule N"),
        ("with-script", prefix_ ++ "      - with:\n          script: " ++ needs ++ "\n", "rule N"),
        ("uppercase-script", prefix_ ++ ghScript ++ "          SCRIPT: ${{ github.event.comment.body }}\n", "rule X"),
        ("mixedcase-script", "env:\n  X: " ++ needs ++ "\n" ++ prefix_ ++ ghScript ++ "          sCrIpT: ${{ env.X }}\n", "rule X"),
        ("hash-content", prefix_ ++ "      - run: echo a#" ++ needs ++ "\n", "rule N"),
        ("shape-e", "env:\n  X: " ++ needs ++ "\n" ++ prefix_ ++ "      - run: echo ${{ env.X }}\n", "rule X"),
        ("script-indirection", "env:\n  X: " ++ needs ++ "\n" ++ prefix_ ++ "      - with:\n          script: ${{ env.X }}\n", "rule X"),
        ("step-output", prefix_ ++ "      - run: echo ${{ steps.a.outputs.x }}\n", "rule X"),
        ("github-env", prefix_ ++ "      - run: echo ${{ env.FROM_GITHUB_ENV }}\n", "rule X"),
        ("literal", prefix_ ++ "      - run: |\n          echo " ++ needs ++ "\n", "rule N"),
        ("folded", prefix_ ++ "      - run: >-\n          echo\n          " ++ needs ++ "\n", "rule N"),
        ("step-if", prefix_ ++ "      - if: " ++ needs ++ "\n", "rule N"),
        ("job-name", "jobs:\n  a:\n    name: " ++ needs ++ "\n", "rule N"),
        ("nested-env", "env:\n  X:\n    Y: " ++ needs ++ "\n", "rule N") ]
      ++ [("\r", "U+000D"), ("\x85", "U+0085"), ("\u2028", "U+2028"), ("\u2029", "U+2029")].map fun (c, code) =>
        (s!"shape-c {code}", prefix_ ++ "      - run: echo ok" ++ c ++ "needs.x\n", "outside LF and printable ASCII")
    let lineOf : List (String × Nat) :=
      [("shape-a", 5), ("shape-b", 6), ("with-script", 5), ("uppercase-script", 6),
       ("mixedcase-script", 8), ("script-indirection", 7), ("shape-e", 6), ("job-name", 3), ("nested-env", 3)]
    let accepted : List String :=
      [ "env:\n  X: " ++ needs ++ "\n",
        "env:\n  X: \"${{ \\x6eeeds.d.outputs.p }}\"\n",
        "jobs:\n  a:\n    env:\n      X: " ++ needs ++ "\n",
        prefix_ ++ "      - env:\n          X: " ++ needs ++ "\n        run: echo $X\n",
        "jobs:\n  a:\n    if: " ++ needs ++ "\n",
        "jobs:\n  a:\n    needs: needs\n",
        "jobs:\n  a:\n    needs: [needs, other]\n",
        prefix_ ++ "      - run: echo unneeds-x needs_x 2needs needs2 _needs\n",
        prefix_ ++ "      - uses: a/b@c\n        with:\n          value: ${{ github.sha }}\n",
        "jobs:\n  a:\n    env: {}\n    steps: []\n" ]
    -- `placement <file>` exits 1 with `reason` in one line at `line`, or 0 with no output.
    let placement (name : String) (file : FilePath) (reason : Option String) (line : Option Nat := none) :
        CheckM Unit := do
      let out ← wf root #["placement", file.toString]
      let why :=
        if !noPanic out || !out.stdout.isEmpty then s!"PANIC or output: {clip out.stderr} {clip out.stdout}"
        else match reason with
          | none => if out.exitCode == 0 && out.stderr.isEmpty then "" else s!"exit {out.exitCode}, stderr {clip out.stderr}"
          | some r =>
            if out.exitCode != 1 then s!"exit {out.exitCode}, stderr {clip out.stderr}"
            else if !Workspace.has out.stderr r then s!"stderr {clip out.stderr}, want {r}"
            else if line.any (fun n => !out.stderr.startsWith s!"{file}:{n}: refused") then
              s!"stderr {clip out.stderr}, want line {line}"
            else if r.startsWith "rule " &&
                !(Workspace.has out.stderr ": refused at " && (lineList out.stderr).length == 1) then
              s!"stderr is not one `refused at` line: {clip out.stderr}"
            else ""
      expect name why.isEmpty why
    let bases := [root / ".github" / "workflows" / "land-command.yml", fixtures / "placement-land-336.yml"]
    for base in bases do
      let stem := (base.fileStem).getD ""
      placement s!"placement {stem}: the unmutated file is accepted" base none
      let original ← IO.FS.readFile base
      let originalLines := (lineList original).length
      for ((name, source, reason), n) in placed.zipIdx do
        let (mutated, offset) :=
          if source.startsWith "env:" then
            let (env, job?) := partition source "jobs:\n  a:\n"
            let existing := Workspace.has original "\nenv:\n"
            let m := if existing then replaceFirst original "\nenv:\n" ("\n" ++ env) else env ++ original
            match job? with
            | some job => (m ++ "\n  placement-fixture:\n" ++ job, originalLines - (if existing then 1 else 0))
            | none => (m, if existing then ((lineList original).findIdx? (· == "env:")).getD 0 else 0)
          else
            (original ++ "\n  placement-fixture:\n" ++ (source.drop "jobs:\n  a:\n".length), originalLines)
        let file := tmp / s!"{stem}-{name}-{n}.yml"
        IO.FS.writeFile file mutated
        placement s!"placement {stem}: {name} is refused at its line" file (some reason)
          (some (offset + ((lineOf.lookup name).getD 4)))
    for (source, n) in accepted.zipIdx do
      let file := tmp / s!"accepted-{n}.yml"
      IO.FS.writeFile file source
      placement s!"placement accepted-{n}" file none
    let escapedFile := tmp / "escaped-with-matching-comment.yml"
    IO.FS.writeFile escapedFile ("jobs:\n  a:\n    steps:\n      - run: \"\\x6eeeds.x\"\n# needs.x\n")
    placement "placement: an escaped needs is refused though a comment spells it" escapedFile (some "rule N") (some 4)
    let out ← wf root #["placement", escapedFile.toString]
    expect "placement: the refusal names jobs.a.steps[0].run"
      (Workspace.has out.stderr ": refused at jobs.a.steps[0].run:" && out.stdout.isEmpty && noPanic out)
      s!"{clip out.stderr}, stdout {clip out.stdout}"
    let missing ← wf root #["placement", (tmp / "missing.yml").toString]
    expect "placement: a missing file exits 2 with `workflow: cannot read`"
      (missing.exitCode == 2 && missing.stdout.isEmpty && Workspace.has missing.stderr "workflow: cannot read" &&
        noPanic missing)
      s!"exit {missing.exitCode}, stdout {clip missing.stdout}, stderr {clip missing.stderr}"
    for args in [#["placement"], #["placement", "one", "two"]] do
      let out ← wf root args
      expect s!"placement: usage: workflow {" ".intercalate args.toList} exits 2 with the usage"
        (out.exitCode == 2 && out.stdout.isEmpty && Workspace.has out.stderr "usage:")
        s!"exit {out.exitCode}, stdout {clip out.stdout}, stderr {clip out.stderr}"

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.WorkflowCli
