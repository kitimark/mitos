module

public import MitosRun
public import Lean.Data.Json

/-!
`mitos-run graph` end to end on fixture git repositories (`RunTest/mkfixtures.sh`): the real
worker pipeline runs in the first run and the plugin-record run, and every other case reads the
first run's outputs or fails before a worker is called. The `tampered-` cases edit a copy of the
first run's graph.json (a wrong commit, a changed key, a displaced byte span, an edge chain that
names no fact) and expect `run/check-evidence.sh` to refuse it; an untampered copy is the control.
The suite needs `bwrap`, unprivileged user namespaces, a non-root user and the built `mitos-gate`,
as the worker does.
-/

public section

namespace RunTest.Suite.Graph

open MitosRun
open Lean (Json)

partial def findRoot (d : System.FilePath) : IO System.FilePath := do
  if ← (d / "run" / "lakefile.toml").pathExists then return d
  match d.parent with
  | some p => findRoot p
  | none => throw (IO.userError "no folder above here holds run/lakefile.toml")

def sh (cmd : String) (args : Array String) : IO (UInt32 × String) := do
  let o ← IO.Process.output { cmd, args }
  return (o.exitCode, o.stdout ++ o.stderr)

def exists' (p : System.FilePath) : IO Bool := p.pathExists

/-- The entries of a worker cache, less any `.new-` directory a store left; 0 when it is missing. -/
def countEntries (d : System.FilePath) : IO Nat := do
  try return ((← d.readDir).filter fun e => !e.fileName.startsWith ".").size catch _ => return 0

/-- When `d` was last changed, as its metadata says, if it exists. -/
def stampOf (d : System.FilePath) : IO (Option IO.FS.SystemTime) := do
  try return some (← d.metadata).modified catch _ => return none

def reposTsv (rows : List (String × String)) : String :=
  "# name\turl\tcommit\tlicence (SPDX)\n" ++
    String.join (rows.map fun (n, c) => s!"{n}\tfile://{c}\tMIT\n")

def checks : IO (List (String × Bool)) := do
  let root ← findRoot (← IO.currentDir)
  let tmp ← IO.FS.createTempDir
  let (code, listing) ← sh (root / "run" / "RunTest" / "mkfixtures.sh").toString #[tmp.toString]
  if code != 0 then throw (IO.userError s!"mkfixtures.sh: {listing}")
  let commits := listing.splitOn "\n" |>.filterMap fun l =>
    match l.splitOn " " with
    | [n, c] => some (n, c)
    | _ => none
  let commit (n : String) : String := (commits.lookup n).getD ""
  let repoLine (n : String) : String := s!"{n}\tfile://{tmp}/{n}\t{commit n}\tMIT\n"
  let head := "# name\turl\tcommit\tlicence (SPDX)\n"
  let reposFile := tmp / "repos.tsv"
  IO.FS.writeFile reposFile (head ++ repoLine "web" ++ repoLine "sdk")
  let ws := (root / "examples" / "acme").toString
  -- one plugin, and one cached worker, for each accepted record: a pilot that adds a record
  -- moves the count, not the test
  let records := ((← (root / "examples" / "acme" / "accepted").readDir).filter
    fun e => e.fileName.endsWith ".json").size
  let gate := (root / ".lake" / "build" / "bin" / "mitos-gate").toString
  let clones := tmp / "clones"
  let baseWith (w g : String) (repos out : System.FilePath) : List String :=
    ["graph", "--repos", repos.toString, "--out", out.toString, "--workspace", w,
     "--mitos-root", root.toString, "--gate", g, "--clones", clones.toString]
  let base := baseWith ws gate
  let out1 := tmp / "out1"
  let c1 ← graphMain (base reposFile out1)
  let json1 ← try IO.FS.readFile (out1 / "graph.json") catch _ => pure ""
  let md1 ← try IO.FS.readFile (out1 / "graph.md") catch _ => pure ""
  let parsed := Json.parse json1
  let arr (k : String) : Nat :=
    match parsed with
    | .ok j => match j.getObjVal? k with
      | .ok (.arr a) => a.size
      | _ => 0
    | .error _ => 0
  let (ec, evid) ← sh (root / "run" / "check-evidence.sh").toString
    #[reposFile.toString, clones.toString, (out1 / "graph.json").toString]
  -- Tampered copies of the first run's graph.json, read back by check-evidence.sh. They reuse
  -- that run's worker output, so no case builds a worker. Each copy changes one thing, and a
  -- change to a fact is made in `facts` and in every edge chain that carries the fact, so only
  -- the check under test can catch it.
  let tampered (name prog : String) (args : Array String) : IO (UInt32 × String) := do
    let dir := tmp / s!"tampered-{name}"
    IO.FS.createDirAll dir
    let o ← IO.Process.output
      { cmd := "jq", args := args ++ #[prog, (out1 / "graph.json").toString] }
    if o.exitCode != 0 then return (255, s!"jq: {o.stderr}")
    IO.FS.writeFile (dir / "graph.json") o.stdout
    sh (root / "run" / "check-evidence.sh").toString
      #[reposFile.toString, clones.toString, (dir / "graph.json").toString]
  let onReqFact (f : String) : String :=
    "def onFact($id; f): def fix: if type == \"object\" and .id == $id then f else . end; " ++
    ".facts |= map(fix) | .edges |= map(.chain.requirement |= fix | .chain.provision |= fix | " ++
    ".chain.via |= (if type == \"array\" then map(fix) else . end)); " ++
    ".edges[0].chain.requirement.id as $id | onFact($id; " ++ f ++ ")"
  let has (out s : String) : Bool := (out.splitOn s).length ≥ 2
  let spanMsg := "the key is not the bytes of its span"
  let chainMsg := "an edge's chain names a fact that the file does not hold"
  let (tCopy, oCopy) ← tampered "copy" "." #[]
  let (tRev, oRev) ← tampered "wrong-commit" (onReqFact ".rev = $rev")
    #["--arg", "rev", commit "sdk"]
  let (tKey, oKey) ← tampered "changed-key"
    (onReqFact ".fact.ident.key |= .[0:-1] + (if .[-1:] == \"x\" then \"y\" else \"x\" end)") #[]
  let (tSpan, oSpan) ← tampered "displaced-span" (onReqFact ".fact.span.start += 1") #[]
  let (tChain, oChain) ← tampered "bad-chain"
    ".edges[0].chain.provision.id = ([.facts[].id] | max + 1)" #[]
  -- the same run again into a new folder, keeping the workers in a cache that outlives it: the
  -- same bytes; then once more with that cache full, which builds no worker: the same bytes
  let out2 := tmp / "out2"
  let wc := tmp / "worker-cache"
  let c2 ← graphMain (base reposFile out2 ++ ["--worker-cache", wc.toString])
  let json2 ← try IO.FS.readFile (out2 / "graph.json") catch _ => pure ""
  let entries ← countEntries wc
  let stamp ← stampOf wc
  let out3 := tmp / "out3"
  let c3 ← graphMain (base reposFile out3 ++ ["--worker-cache", wc.toString])
  let json3 ← try IO.FS.readFile (out3 / "graph.json") catch _ => pure ""
  let stamp3 ← stampOf wc
  let entries3 ← countEntries wc
  -- --out exists
  let cExists ← graphMain (base reposFile out1)
  -- a bad repos row
  let badRepos := tmp / "bad.tsv"
  IO.FS.writeFile badRepos (head ++ "web\tnot a url\t" ++ commit "web" ++ "\tMIT\n")
  let outBad := tmp / "outBad"
  let cBad ← graphMain (base badRepos outBad)
  -- a path listed twice in a tree
  let dupRepos := tmp / "dup.tsv"
  IO.FS.writeFile dupRepos (head ++ repoLine "dup")
  let outDup := tmp / "outDup"
  let cDup ← graphMain (base dupRepos outDup)
  -- the worker is killed
  let killer := tmp / "killer.sh"
  IO.FS.writeFile killer "#!/bin/sh\nkill -9 $$\n"
  discard <| sh "chmod" #["+x", killer.toString]
  let outKill := tmp / "outKill"
  let cKill ← graphMain (baseWith ws killer.toString reposFile outKill)
  -- --expect differs from the pinned pairs, and a pin differs from its case
  let corpus := tmp / "corpus"
  IO.FS.createDirAll (corpus / "cases")
  IO.FS.writeFile (corpus / "pins.tsv")
    ("# case\tpath\trepository\trevision\tlicence (SPDX)\n" ++
      s!"web\tgo.mod\tfile://{tmp}/web\t{commit "web"}\tMIT\n" ++
      s!"sdk\tgo.mod\tfile://{tmp}/sdk\t{commit "sdk"}\tMIT\n")
  let (_, webMod) ← sh "git" #["-C", (tmp / "web").toString, "show", s!"{commit "web"}:go.mod"]
  IO.FS.writeFile (corpus / "cases" / "web") webMod
  let (_, sdkMod) ← sh "git" #["-C", (tmp / "sdk").toString, "show", s!"{commit "sdk"}:go.mod"]
  IO.FS.writeFile (corpus / "cases" / "sdk") sdkMod
  let expectBad := tmp / "expect.tsv"
  IO.FS.writeFile expectBad "# requiring\tproviding\nsdk\tweb\n"
  let expectOk := tmp / "expectOk.tsv"
  IO.FS.writeFile expectOk "# requiring\tproviding\nweb\tsdk\n"
  let outPin := tmp / "outPin"
  let cPin ← graphMain (base reposFile outPin ++ ["--pinned", corpus.toString, "--expect", expectOk.toString])
  let outExp := tmp / "outExp"
  let cExp ← graphMain (base reposFile outExp ++ ["--pinned", corpus.toString, "--expect", expectBad.toString])
  IO.FS.writeFile (corpus / "cases" / "web") (webMod ++ "x")
  let outDiff := tmp / "outDiff"
  let cDiff ← graphMain (base reposFile outDiff ++ ["--pinned", corpus.toString])
  -- a plugin's record changed by a byte
  let ws2 := tmp / "ws2"
  discard <| sh "cp" #["-r", ws, ws2.toString]
  let rec1 := ws2 / "accepted" / "GoMod.json"
  IO.FS.writeFile rec1 ((← IO.FS.readFile rec1) ++ " ")
  let outRec := tmp / "outRec"
  let cRec ← graphMain (baseWith ws2.toString gate reposFile outRec)
  -- Check discovery itself before a worker is called. Use real filenames and a private workspace.
  let names := tmp / "plugin-names"
  let dir := names / "accepted"
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "a9_B.json") "{}"
  IO.FS.writeFile (dir / "Z.json") "{}"
  let valid ← acceptedPlugins names
  let mut refused := true
  for stem in ["_A", "9b", "a\nb", "é", "xβ"] do
    let file := dir / (stem ++ ".json")
    IO.FS.writeFile file "{}"
    let result ← acceptedPlugins names
    match result with
    | .error msg => unless has msg "not a plain identifier" do refused := false
    | .ok _ => refused := false
    IO.FS.removeFile file
  let tests : List (String × Bool) :=
    [ ("plugin identifiers reject an empty name or NUL", !validIdent "" && !validIdent "a\x00b"),
      ("plugin discovery accepts inner digits and underscores", valid.toOption == some ["Z", "a9_B"]),
      ("plugin discovery refuses a bad first character, control or Unicode", refused),
      ("fixture-graph: the run is clean, exit 0", c1 == 0),
      ("fixture-graph: graph.json is JSON with an edge web to sdk", arr "edges" == 1),
      ("fixture-graph: graph.json holds facts", arr "facts" ≥ 2),
      ("fixture-graph: graph.md names the counts", 2 ≤ records && md1.startsWith s!"# mitos-run graph\n\nrepositories: 2\nplugins: {records}\n"),
      ("fixture-evidence: check-evidence.sh finds no mismatch", ec == 0 && (evid.splitOn " 0 mismatches").length == 2),
      ("tampered-copy: an untampered copy of graph.json passes check-evidence.sh",
        tCopy == 0 && has oCopy " 0 mismatches"),
      ("tampered-commit: a fact with another repository's commit gives exit 1",
        tRev == 1 && has oRev "carries another commit" && !has oRev chainMsg),
      ("tampered-key: a key changed by a byte gives exit 1",
        tKey == 1 && has oKey spanMsg && has oKey " 1 mismatches" && !has oKey chainMsg),
      ("tampered-span: a span moved by a byte gives exit 1",
        tSpan == 1 && has oSpan spanMsg && has oSpan " 1 mismatches" && !has oSpan chainMsg),
      ("tampered-chain: an edge's chain naming no fact of the file gives exit 1",
        tChain == 1 && has oChain chainMsg && has oChain " 1 mismatches"),
      ("rerun-same-bytes: a second run writes the same graph.json", c2 == 0 && json1 != "" && json1 == json2),
      ("worker-cache: --worker-cache keeps one worker per plugin, and the default cache goes with work/",
        2 ≤ records && entries == records && !(← exists' (out1 / "work"))),
      ("worker-cache-warm: a run with the cache full writes the same graph.json and adds no entry",
        c3 == 0 && json3 == json1 && entries3 == records && stamp.isSome && stamp3 == stamp),
      ("out-exists: an existing --out aborts, exit 2", cExists == 2),
      ("bad-repos-row: a row with no URL aborts with no graph", cBad == 2 && !(← exists' (outBad / "graph.json"))),
      ("dup-path-tree: a tree with a path twice aborts with no graph", cDup == 2 && !(← exists' (outDup / "graph.json"))),
      ("worker-killed: a worker that dies aborts with no graph", cKill == 2 && !(← exists' (outKill / "graph.json"))),
      ("plugin-byte-changed: a record changed by a byte aborts with no graph",
        cRec == 2 && !(← exists' (outRec / "graph.json"))),
      ("pin-matches: --pinned and --expect that hold give exit 0", cPin == 0),
      ("expect-differs: pairs unlike --expect give exit 1, graph written",
        cExp == 1 && (← exists' (outExp / "graph.json"))),
      ("pin-differs: a pinned file unlike its case gives exit 1, graph written",
        cDiff == 1 && (← exists' (outDiff / "graph.json"))) ]
  try IO.FS.removeDirAll tmp catch _ => pure ()
  return tests

end RunTest.Suite.Graph
