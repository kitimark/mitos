module

public import MitosRun

/-!
How the runner reads blobs (#1161): `parseBatch` on what git's batch reader prints, and its
refusals; `readBlobs` against `readAt`, one git call for each blob, on a fixture repository; and `gatherAll`, which
reads each tree's blobs once, by one call of its reader, however many plugins select them.
`parseBatch_renderBatch` proves the round trip; the checks here are what a theorem cannot state.
-/

public section

namespace RunTest.Suite.Blobs

open MitosRun

def errHas {α : Type} : Except String α → String → Bool
  | .error e, m => (e.splitOn m).length ≥ 2
  | .ok _, _ => false

def okEq {α : Type} [BEq α] : Except String α → α → Bool
  | .ok x, a => x == a
  | .error _, _ => false

def bytes (s : String) : ByteArray := s.toUTF8

def oidA : String := "1111111111111111111111111111111111111111"
def oidB : String := "2222222222222222222222222222222222222222"

/-- Byte-for-byte comparison of two lists of byte arrays. -/
def sameBytes (xs ys : List ByteArray) : Bool :=
  xs.length == ys.length && (xs.zip ys).all fun (x, y) => x.data == y.data

def parses : List (String × Bool) :=
  let two := renderBatch [(oidA, bytes "one\n"), (oidB, bytes "")]
  let ok (b : Except String (List ByteArray)) (want : List String) : Bool :=
    match b with
    | .ok bs => sameBytes bs (want.map bytes)
    | .error _ => false
  [("parseBatch: two records, the second empty",
      ok (parseBatch [oidA, oidB] two) ["one\n", ""]),
   ("parseBatch: no object IDs, no output", ok (parseBatch [] .empty) []),
   ("parseBatch: the header as git prints it",
      ok (parseBatch [oidA] (bytes s!"{oidA} blob 3\nabc\n")) ["abc"]),
   ("parseBatch: bytes that hold line feeds and a header's text",
      let body := s!"\n{oidB} blob 3\n"
      ok (parseBatch [oidA] (bytes s!"{oidA} blob {body.utf8ByteSize}\n{body}\n")) [body]),
   ("parseBatch refuses a missing object and prints git's line",
      errHas (parseBatch [oidA] (bytes s!"{oidA} missing\n")) s!"git printed: {oidA} missing"),
   ("parseBatch refuses an object that is not a blob",
      errHas (parseBatch [oidA] (bytes s!"{oidA} tree 0\n\n")) s!"asked for {oidA}"),
   ("parseBatch refuses records out of order",
      errHas (parseBatch [oidB, oidA] two) s!"asked for {oidB}"),
   ("parseBatch refuses a size that is not decimal",
      errHas (parseBatch [oidA] (bytes s!"{oidA} blob 3x\nabc\n")) s!"asked for {oidA}"),
   ("parseBatch refuses an empty size",
      errHas (parseBatch [oidA] (bytes s!"{oidA} blob \n\n")) s!"asked for {oidA}"),
   ("parseBatch refuses bytes cut short",
      errHas (parseBatch [oidA] (bytes s!"{oidA} blob 9\nabc\n")) "is cut short"),
   ("parseBatch refuses bytes with no line feed after them",
      errHas (parseBatch [oidA] (bytes s!"{oidA} blob 3\nabcd")) "does not end with a line feed"),
   ("parseBatch refuses a record it did not ask for",
      errHas (parseBatch [oidA] two) "more records than asked for"),
   ("parseBatch refuses a header with no line feed",
      errHas (parseBatch [oidA] (bytes s!"{oidA} blob 3")) s!"asked for {oidA}")]

def sh (cwd : System.FilePath) (cmd : String) (args : Array String) : IO String := do
  let o ← IO.Process.output { cmd, args, cwd }
  if o.exitCode != 0 then throw (IO.userError s!"{cmd} {args}: {o.stderr}")
  return o.stdout

/-- The bytes at `<commit>:<path>`, by one git call; `none` when the path is not there. -/
def readAt (dir : System.FilePath) (commit path : String) : IO (Option ByteArray) := do
  return (← gitBytes dir #["cat-file", "blob", commit ++ ":" ++ path]).toOption

/-- A repository of one commit: two files with the same bytes, an empty file, bytes that are not
UTF-8 and hold line feeds and NULs, an executable and a symbolic link. -/
def fixture (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  discard <| sh dir "git" #["init", "--quiet"]
  IO.FS.writeFile (dir / "go.mod") "module x\n"
  IO.FS.writeFile (dir / "a.go") "package a\n"
  IO.FS.writeFile (dir / "b.go") "package a\n"
  IO.FS.writeFile (dir / "empty") ""
  IO.FS.writeBinFile (dir / "bin") (ByteArray.mk ((List.range 256).map (·.toUInt8)).toArray)
  IO.FS.writeFile (dir / "run.sh") "#!/bin/sh\n"
  discard <| sh dir "chmod" #["+x", "run.sh"]
  discard <| sh dir "ln" #["-s", "go.mod", "link"]
  discard <| sh dir "git" #["add", "."]
  discard <| sh dir "git" #["-c", "user.name=t", "-c", "user.email=t@t",
    "-c", "maintenance.auto=false", "-c", "gc.auto=0", "commit", "--quiet", "-m", "fixture"]

def ioChecks : IO (List (String × Bool)) := do
  let tmp ← IO.FS.createTempDir
  let dir := tmp / "repo"
  fixture dir
  let commit := (← sh dir "git" #["rev-parse", "HEAD"]).trimAscii.toString
  let repo : Repo := { name := "fixture", url := s!"file://{dir}", commit, licence := "MIT" }
  let listing ← match ← listTree dir repo with
    | .ok l => pure l
    | .error e => throw (IO.userError e)
  let regular := listing.entries.filter isRegular
  let oids := regular.map (·.oid)
  let batch ← readBlobs dir oids
  let mut one : List ByteArray := []
  for e in regular do
    match ← readAt dir commit e.path with
    | some b => one := one ++ [b]
    | none => throw (IO.userError s!"readAt {e.path}")
  let missing := "0123456789012345678901234567890123456789"
  let treeOid := (← sh dir "git" #["rev-parse", "HEAD^{tree}"]).trimAscii.toString
  let rMissing ← readBlobs dir [oids.head!, missing]
  let rTree ← readBlobs dir [treeOid]
  let none' ← readBlobs dir []
  let named ← (step repo.name (readBlobs dir [missing])).run
  -- two plugins whose selections overlap, over two trees of the fixture; the reader counts its
  -- calls and the object IDs it is asked for
  let calls ← IO.mkRef ([] : List (List String))
  let counting (d : System.FilePath) (os : List String) : IO (Except String (List ByteArray)) := do
    calls.modify (· ++ [os])
    readBlobs d os
  let t1 : Tree := { repo, dir, listing }
  let t2 : Tree := { repo := { repo with name := "again" }, dir, listing }
  -- "q" reads a.go as a test, and its policy leaves out run.sh, which is never read
  let typed (name : String) : Plugin := ⟨name, "", [⟨name, .runtime, "f", [⟨["f"], none⟩], false⟩]⟩
  let sels : List (Plugin × Selection) :=
    [(typed "p", .ofList [("go.mod", .source), ("a.go", .source), ("link", .source)]),
     (typed "q", .ofList [("a.go", .test), ("b.go", .example), ("empty", .source), ("bin", .source),
       ("run.sh", .vendored)])]
  let s : Setting := { gate := "", ws := tmp, root := tmp, work := tmp / "work", cache := tmp }
  let got ← (gatherAll s [] sels [t1, t2] counting).run
  let calledFor ← calls.get
  let oidOf (p : String) : String := ((listing.entries.find? (·.path == p)).map (·.oid)).getD ""
  let src (x : Source) := (x.repo.name, x.path, x.text, x.role)
  let others (xs : List Selected) := xs.filterMap fun
    | .left ⟨x, repo, path, o⟩ => some (x, repo, path, o)
    | .ask _ => none
  let gathered := match got with
    | .ok [p, q] => some ((asked p).map src, others p, (asked q).map src, others q)
    | _ => none
  -- The place of each path among those of its plugin and tree, and the blob of each source.
  let ordered := match got with
    | .ok [_, q] => (q.map fun
        | .ask x => (x.repo.name, x.path, x.blob == oidOf x.path)
        | .left f => (f.repo, f.path, true)) == ["fixture", "again"].flatMap fun repo =>
          ["a.go", "b.go", "bin", "empty", "run.sh"].map (repo, ·, true)
    | _ => false
  let types := match got with
    | .ok [p, q] =>
      -- A row of each plugin over one tree, and a row that names no called plugin.
      let row (plugin : String) (src : Source) : Item := .ran ⟨plugin, src, .read [⟨plugin, [("f", ⟨0, 1⟩)]⟩]⟩
      let items := ((asked p).take 1).map (row "p") ++ ((asked q).take 1).map (row "q") ++
        ((asked p).take 1).map (row "none")
      let data : Gathered :=
        { repos := [⟨repo.name, repo.url, repo.commit, repo.licence, 0, [], []⟩], plugins := [typed "q", typed "p"], items }
      (readingsAll data).map (fun r => (r.origin, r.types)) ==
        [(.extractor "p", (typed "p").types), (.extractor "q", (typed "q").types), (.extractor "none", [])]
    | _ => false
  let written ← match got with
    | .ok [p, _] => do
      stageOnce (← IO.mkRef {}) (asked p)
      (asked p).mapM fun x => do return (← IO.FS.readFile x.work) == x.text
    | _ => pure [false]
  let delayed := { s with work := tmp / "delayed" }
  let lazyFiles ← (gatherAll delayed [] sels [t1]).run
  let (shared, unstaged, onDemand, fallback) ← match lazyFiles with
    | .ok [fp, fq] => do
      let p :: _ := asked fp | pure (false, false, false, false)
      let q :: b :: _ := asked fq | pure (false, false, false, false)
      let staged ← IO.mkRef ({} : Std.HashSet String)
      let keys ← contentKeys staged [p,q,b]
      let untouched := (← staged.get).isEmpty && !(← System.FilePath.pathExists p.work)
      stageOnce staged [q]
      stageOnce staged [p]
      let once := (← staged.get).size == 1 && (← IO.FS.readFile p.work) == p.text &&
        !(← System.FilePath.pathExists b.work)
      let fallbackKeys ← contentKeys staged [p,q,b] fun _ => throw (IO.userError "no adapter")
      pure (p.work == q.work && keys.size == 2 && keys[p.work]? == keys[b.work]?, untouched, once,
        (← staged.get).size == 2 && fallbackKeys[p.work]? == keys[p.work]? &&
        fallbackKeys[b.work]? == keys[b.work]?)
    | _ => pure (false, false, false, false)
  let incomplete ← (gatherAll delayed [] sels [t1] (fun _ _ => pure (.ok []))).run
  -- The reviewed list of test files: one row for each file, at another commit but for `b.go`.
  let row (url path : String) (blob := oidOf path) (at' := missing) : TestFile := ⟨url, at', path, blob, "a stub"⟩
  let others (xs : List Selected) : List Mitos.Snapshot.File := xs.filterMap fun
    | .left f => some f
    | .ask _ => none
  let rolesWith (rows : List TestFile) :
      IO (Option (List (List (String × Mitos.Role) × List Mitos.Snapshot.File))) := do
    return match ← (gatherAll { s with work := tmp / "listed" } rows sels [t1]).run with
      | .ok xs => some (xs.map fun x => ((asked x).map fun f => (f.path, f.role), others x))
      | .error _ => none
  let unlisted ← rolesWith []
  let some [(ps, pLeft), (qs, qLeft)] := unlisted | throw (IO.userError "gatherAll gave no two plugins")
  let onlyTest (paths : List String) (xs : List (String × Mitos.Role)) :=
    xs.map fun (p, r) => (p, if paths.contains p then .test else r)
  let binTest (f : Mitos.Snapshot.File) : Mitos.Snapshot.File :=
    if f.path == "bin" then { f with outcome := .skipped .notUtf8 (some .test) } else f
  let listed ← rolesWith (["a.go", "b.go", "bin", "run.sh", "run"].map (row repo.url ·))
  let foreign ← rolesWith [row "file:///other" "a.go", row repo.url "a.go" (blob := missing),
    row repo.url "go.sum" (blob := oidOf "go.mod")]
  let tried (rows : List TestFile) := (checkTests rows t1).run
  let fits ← tried [row repo.url "b.go" (at' := commit), row repo.url "a.go" (blob := missing)]
  let unfit ← tried [row repo.url "b.go" (blob := missing) (at' := commit)]
  let release (path : String) (at' := commit) : ModRow := ⟨repo.url, at', path, .release "v1.2.0", "the tag"⟩
  let released ← (checkReleases [release "go.mod", release "gone/go.mod" missing] t1).run
  let unreleased ← (checkReleases [release "gone/go.mod"] t1).run
  let changed := (TestFile.stale [row repo.url "a.go" (blob := missing), row repo.url "b.go",
    row "file:///other" "go.mod" (blob := missing)] repo.url listing.entries).map (·.path)
  IO.FS.removeDirAll tmp
  return [
    ("a listed file is read as a test by every plugin that reads it, and has that role when it cannot be read",
      ps.contains ("a.go", .source) && qs.contains ("b.go", .example) &&
        listed == some [(onlyTest ["a.go"] ps, pLeft), (onlyTest ["a.go", "b.go"] qs, qLeft.map binTest)]),
    ("a row for another repository, other bytes or another path changes no role", foreign == unlisted),
    ("a row that is right about its commit passes, and so does one for another commit", fits.isOk),
    ("a row whose blob is not in the tree of its own commit stops the scan",
      errHas unfit "run/test-files-reviewed.tsv: b.go is not the blob"),
    ("a release of a go.mod in the tree of its commit passes, and one of another commit is not asked about",
      released.isOk),
    ("a release of a go.mod that is not in the tree of its commit stops the scan",
      errHas unreleased s!"run/releases-reviewed.tsv: {repo.url} has no gone/go.mod at the commit {commit}"),
    ("a listed file that has changed is named, and one that has not is not", changed == ["a.go"]),
    ("firstBy: keep the first occurrence in order, including a repeated empty string",
      firstBy id ["b","a","b","","a","c",""] == ["b","a","","c"] &&
      (firstBy id oids).length == 5),
    ("gatherAll: overlapping plugins share a work file and digest", shared),
    ("gatherAll: computing keys leaves the staging directory empty", unstaged),
    ("stageOnce: only inputs requested by workers are materialized", onDemand),
    ("without streaming, sha256sum gives the same keys and stages each source once", fallback),
    ("gatherAll refuses a truncated response before staging", errHas incomplete "wrong number"),

    ("readBlobs: the fixture lists six regular files", regular.length == 6),
    ("readBlobs: each blob byte for byte what readAt gives, one git call each",
      match batch with
      | .ok bs => sameBytes bs one
      | .error _ => false),
    ("readBlobs: no object IDs, nothing read", okEq ((·.length) <$> none') 0),
    ("readBlobs refuses a missing object", errHas rMissing s!"git printed: {missing} missing"),
    ("readBlobs refuses an object that is not a blob", errHas rTree s!"git printed: {treeOid} tree"),
    ("readBlobs: through step, the refusal names the repository",
      errHas named "fixture: asked for"),
    ("gatherAll: one read for each tree, whatever the plugins select", calledFor.length == 2),
    ("gatherAll: each read asks for the selected regular blobs once, in the tree's order",
      calledFor == [[oidOf "a.go", oidOf "b.go", oidOf "bin", oidOf "empty", oidOf "go.mod"],
                [oidOf "a.go", oidOf "b.go", oidOf "bin", oidOf "empty", oidOf "go.mod"]]),
    ("gatherAll: each plugin's files, skips and order as one read per plugin gave them",
      gathered == some (
        [("fixture", "a.go", "package a\n", .source), ("fixture", "go.mod", "module x\n", .source),
         ("again", "a.go", "package a\n", .source), ("again", "go.mod", "module x\n", .source)],
        ["fixture", "again"].map fun repo => (some "p", repo, "link", .skipped .link (some .source)),
        [("fixture", "a.go", "package a\n", .test), ("fixture", "b.go", "package a\n", .example),
         ("fixture", "empty", "", .source), ("again", "a.go", "package a\n", .test),
         ("again", "b.go", "package a\n", .example), ("again", "empty", "", .source)],
        ["fixture", "again"].flatMap fun repo =>
          [(some "q", repo, "bin", .skipped .notUtf8 (some .source)), (some "q", repo, "run.sh", .excluded .vendored)])),
    ("gatherAll: a path that is not read keeps its place, and a source has its blob", ordered),
    ("readingsAll: each reading carries the types of its own plugin, and none for an unknown one", types),
    ("stageOnce: each source's file holds its text", written.all id && !written.isEmpty)]

def checks : IO (List (String × Bool)) := do
  return parses ++ (← ioChecks)

end RunTest.Suite.Blobs
