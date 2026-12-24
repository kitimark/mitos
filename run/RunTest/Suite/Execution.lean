module

import MitosRun.Cli

/-!
Scheduling across gate calls. The pure bounds and flattening theorems live in Execution.
These checks exercise command-line limits and actual task overlap, order and failure cleanup.
The result-cache tests use real files with a counting worker to distinguish hits from fresh calls.
-/

namespace RunTest.Suite.Execution

open MitosRun

private def jobsFor (extra : List String) : Option Nat :=
  (MitosRun.parseArgs (["graph", "--repos", "r", "--out", "o"] ++ extra)).toOption.map (·.jobs)

/-- Require the second group to run while the first is waiting. Bound the wait so an
accidentally sequential implementation fails the test instead of hanging the suite. -/
private def overlap : IO Bool := do
  let started ← IO.Promise.new (α := Unit)
  let got ← runGroups ["first", "second"] fun i label => do
    if i == 0 then
      for _ in [0:500] do
        if ← started.isResolved then break
        IO.sleep 10
      unless ← started.isResolved do return "no overlap"
    else
      started.resolve ()
    return s!"{i}:{label}"
  return got == ["0:first", "1:second"]

private def drained : IO Bool := do
  let done ← IO.Promise.new (α := Unit)
  try
    let _ ← runGroups [0, 1] fun i _ => do
      if i == 0 then throw (IO.userError "first failed")
      IO.sleep 50
      done.resolve ()
    return false
  catch e =>
    return (← done.isResolved) && e.toString == "first failed"

/-- A worker stand-in records exactly which inputs reached it. Change only the middle
blob, then move and repeat a successful blob. Each hit must use its current source. -/
private def cached (dir : System.FilePath) : IO (List (String × Bool)) := do
  let mark : Mitos.Run.Mark := ⟨"go.env-read", [("key", ⟨0, 1⟩)]⟩
  let types : List Mitos.ObsType := [⟨"go.env-read", .runtime, "key", [⟨["key"], none⟩], false⟩]
  let fileAs := fun (role : Mitos.Role) (path text : String) => do
    let work := dir / path
    IO.FS.writeFile work text
    return ({ repo := ⟨"r", "url", "revision", "MIT"⟩, path, text, work := work.toString, role, blob := "" } : Source)
  let file := fileAs .source
  let a ← file "a.go" "abc"
  let b ← file "b.go" "xyz"
  let c ← fileAs .test "renamed.go" "abc"
  let seen ← IO.mkRef ([] : List String)
  let test : Plugin := ⟨"Test", "rec", types⟩
  let worker := fun (srcs : List Source) => do
    seen.set (srcs.map (·.path))
    return srcs.map fun src =>
      judgeOne test src <| match src.text with
        | "fail" => ⟨src.work, "timeout", []⟩
        | "bad" => ⟨src.work, "ok", [mark, mark]⟩
        | "short" => ⟨src.work, "ok", [{ mark with fields := [("key", ⟨0, 99⟩)] }]⟩
        | "" => ⟨src.work, "ok", []⟩
        | _ => ⟨src.work, "ok", [mark]⟩
  let scan := fun (srcs : List Source) (inputs gate : String) => do
    let result ← (ResultCache.run dir dir { test with digest := inputs } gate srcs worker).run
    let .ok rows := result | throw (IO.userError "test scan failed")
    return (← seen.get, rows)
  let moved := { c with repo := { c.repo with name := "other", commit := "next" } }
  let distinct ← (runDistinct test [a,b,moved] worker).run
  let runs ← seen.get
  let marksOf (row : Row) := match row.ends with | .read ms => some ms | _ => none
  let freshSources := (distinct.toOption.getD []).filterMap fun row => (marksOf row).map fun ms =>
    (row.src.repo.name, row.src.repo.commit, row.src.path, row.src.role, ms)
  let framed ← file "binary.go" "λ\n\x00🦊"
  let blank ← file "zero.go" ""
  let batch := [a, framed, blank, b, framed]
  let streamed ← ResultCache.streamHashes batch
  let fromDisk ← ResultCache.hashes (batch.map (·.work))
  let (cold, _) ← scan [a,b] "rec" "gate"
  let key ← ResultCache.digest a.work
  let ctx := ResultCache.header "Test" "rec" "gate"
  let emptyIndex := (ResultCache.decode test.types ctx ctx).toOption
  let roundTrip := [[], [mark], [mark, { mark with fields := [("key", ⟨1, 2⟩)] }]].all fun ms =>
    let row := judgeOne test a ⟨a.work,"ok",ms⟩
    let payload := ResultCache.encode test.types ctx [key] [row]
    match ResultCache.decode test.types ctx payload with
    | .ok index => index[key]? == some ms &&
        (ResultCache.decode test.types (ResultCache.header "Other" "rec" "gate") payload).toOption.isNone
    | .error _ => false
  let changed ← file "b.go" "ABC"
  let (mixed, rows) ← scan [c,changed,a] "rec" "gate"
  let (warm, _) ← scan [a,c,changed] "rec" "gate"
  let (inputsMiss, _) ← scan [a] "new" "gate"
  let (gateMiss, _) ← scan [a] "new" "gate2"
  IO.FS.writeFile (dir / "Test.marks") (ResultCache.header "Test" "new" "gate2" ++ "\n" ++
    (← ResultCache.digest a.work) ++ "[]")
  let (damaged, restored) ← scan [a] "new" "gate2"
  IO.FS.removeFile (dir / "Test.sha256")
  let (partialHit, _) ← scan [a] "new" "gate2"
  let bad ← file "bad.go" "bad"
  let fail ← file "fail.go" "fail"
  let short ← file "short.go" "short"
  let empty ← file "empty.go" ""
  let later := fun (x : Source) => { x with path := x.path ++ ".copy", work := x.work ++ ".copy" }
  let first := [bad,fail,short,empty]
  let copies := first.map later
  let retried ← (runDistinct test (first ++ copies) worker).run
  let reruns ← seen.get
  let results := (retried.toOption.getD []).map (·.ends)
  let inputs := [bad,fail,short,empty]
  let _ ← scan inputs "rec" "gate"
  let (retry, attempts) ← scan inputs "rec" "gate"
  let aborted ← (ResultCache.run dir dir test "gate" [a,empty]
    (fun _ => throw "extract failed")).run
  let gone ← file "gone.go" "abc"
  IO.FS.removeFile gone.work
  let missing ← try
    let _ ← scan [gone] "rec" "gate"
    pure false
  catch _ => pure true
  return [
    ("one fresh call per distinct text, with the second repository, revision and role restored",
      runs == ["a.go","b.go"] && freshSources ==
        [("r","revision","a.go",.source,[mark]), ("r","revision","b.go",.source,[mark]),
         ("other","next","renamed.go",.test,[mark])]),
    ("retry every failed duplicate independently, sharing only the empty success",
      reruns == ["bad.go.copy","fail.go.copy","short.go.copy"] && results.length == 8 &&
      results.take 4 == results.drop 4 && results[0]? == some (.refused .repeated) &&
      results[1]? == some (.failed "timeout") && results[2]? == some (.refused (.unread 0))),
    ("streaming digests match sha256sum for UTF-8, newlines, NUL, empty and duplicate bytes",
      streamed == fromDisk && streamed.length == 5),
    ("digest response rejects missing, short, extra and unterminated hashes",
      (ResultCache.readDigests 1 "").isNone && (ResultCache.readDigests 1 "abc\n").isNone &&
      (ResultCache.readDigests 1 (key ++ "\n" ++ key ++ "\n")).isNone &&
      (ResultCache.readDigests 1 key).isNone),
    ("successful entries round-trip and never cross plugins", roundTrip && emptyIndex.isSome),
    ("an entry never supplies a mark the model does not declare",
      let payload := ResultCache.encode test.types ctx [key] [judgeOne test a ⟨a.work,"ok",[mark]⟩]
      -- The same type, whose shape has another field.
      let others : List Mitos.ObsType := [⟨"go.env-read", .runtime, "name", [⟨["name"], none⟩], false⟩]
      (ResultCache.decode test.types ctx payload).toOption.isSome &&
        (ResultCache.decode others ctx payload).toOption.isNone &&
        ResultCache.reusable test.types a [mark] && !ResultCache.reusable others a [mark] &&
        (duplicateSlot test moved a (judgeOne test a ⟨a.work,"ok",[mark]⟩)).isSome &&
        (duplicateSlot { test with types := others } moved a (judgeOne test a ⟨a.work,"ok",[mark]⟩)).isNone),
    ("an entry of the old format misses", (ResultCache.header "Test" "rec" "gate").startsWith "mitos-results-v2 " &&
      (ResultCache.decode test.types ctx ("mitos-results-v1 Test rec gate\n" ++ key ++ "[]")).toOption.isNone),
    ("malformed payloads miss even with the expected header",
      ["", "bad[]", key ++ "{}", key ++ "[{}]", key ++ "["].all fun line =>
        (ResultCache.decode test.types ctx (ctx ++ "\n" ++ line)).toOption.isNone),
    ("digest parser checks the whole hash and original file name",
      ResultCache.digestOf "abc" (key ++ "  abc") == some key &&
      (ResultCache.digestOf "abc" (key ++ "  xyz")).isNone &&
      (ResultCache.digestOf "abc" ("z" ++ (key.drop 1).toString ++ "  abc")).isNone),
    ("cache cold scan sends all inputs", cold == ["a.go","b.go"]),
    ("only a changed file runs, even between two hits", mixed == ["b.go"] && warm.isEmpty),
    ("reused marks have current paths, roles, text, order and multiplicity",
      rows.map (·.src.path) == ["renamed.go","b.go","a.go"] &&
      rows.filterMap (fun row => (marksOf row).map fun ms =>
        (row.src.path,row.src.role,row.src.text,ms)) ==
        [("renamed.go",.test,"abc",[mark]), ("b.go",.source,"ABC",[mark]),
         ("a.go",.source,"abc",[mark])]),
    ("different input digests or binaries miss", inputsMiss == ["a.go"] && gateMiss == ["a.go"]),
    ("a modified payload or missing checksum cannot suppress results",
      damaged == ["a.go"] && partialHit == ["a.go"] && restored.map (·.ends) == [.read [mark]]),
    ("retry failures and invalid spans, keep empty successes",
      retry == ["bad.go","fail.go","short.go"] &&
      (attempts.map (·.ends)).drop 1 == [.failed "timeout", .refused (.unread 0), .read []]),
    ("a failed extraction next to a hit still aborts", aborted.toOption.isNone),
    ("a missing work file cannot hit", missing)]

private def cacheChecks : IO (List (String × Bool)) := do
  let dir ← IO.FS.createTempDir
  try cached dir finally IO.FS.removeDirAll dir

public def checks : IO (List (String × Bool)) := do
  let sizes := fun jobs n => (jobGroups jobs (List.range n)).map List.length
  let caching := fun (args : List String) =>
    (MitosRun.parseArgs (["graph", "--repos", "r", "--out", "o"] ++ args)).toOption.map (·.resultCache)
  return (← cacheChecks) ++ [
    ("result reuse requires a directory and the standard gate",
      caching [] == some none && caching ["--result-cache", "local"] == some (some (System.FilePath.mk "local")) &&
      (caching ["--result-cache"]).isNone && (caching ["--result-cache", "d", "--gate", "g"]).isNone &&
      (caching ["--result-cache", "d", "--result-cache", "e"]).isNone),
    ("cache rejects short and surplus replies",
      (ResultCache.fill [none, some 3] []).isNone && (ResultCache.fill [some 3] [1]).isNone),
    ("graph defaults to four jobs", jobsFor [] == some 4),
    ("graph accepts each supported job count",
      [1, 2, 3, 4].all fun n => jobsFor ["--jobs", toString n] == some n),
    ("graph rejects malformed, out-of-range and duplicate job counts",
      ["0", "5", "-1", "2.5", "", "two"].all (fun v => (jobsFor ["--jobs", v]).isNone) &&
      (jobsFor ["--jobs", "2", "--jobs", "1"]).isNone),
    ("small and empty inputs avoid extra calls",
      sizes 4 0 == [] && sizes 4 1 == [1] && sizes 4 95 == [95] && sizes 4 96 == [48,48]),
    ("balanced groups respect the job limit and preserve the tail",
      sizes 4 193 == [49,48,48,48] && sizes 2 193 == [97,96] && sizes 1 193 == [193]),
    ("groups overlap and return in input order", ← overlap),
    ("a failed gate waits for its sibling before returning", ← drained)]

end RunTest.Suite.Execution
