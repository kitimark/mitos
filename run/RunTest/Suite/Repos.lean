module

public import MitosRun.TestFiles

/-!
Three tables that ship with `run/`, read by the shipped readers: `repos.tsv`, `pinned-pairs.tsv` and
`test-files-reviewed.tsv`. The files are found from the repository root, the folder above the one that
holds `run/lakefile.toml`, and the suite reads nothing under `eval/`. That the fetched GoMod
fixture's rows join `repos.tsv` is checked by `eval/diff`'s lake test (J1), since this lane does not
take `eval/oracle/`.
-/

public section

namespace RunTest.Suite.Repos

open MitosRun

/-- The pairs of exit criterion 3 of the task, written here a second time on purpose. -/
def expectedPairs : List (String × String) :=
  [("argo-cd", "cobra"), ("argo-cd", "go-redis"), ("argo-cd", "grpc"), ("argo-cd", "kubernetes"),
   ("etcd", "cobra"), ("etcd", "grpc"), ("etcd", "zap"), ("gh-cli", "cobra"), ("gh-cli", "grpc"),
   ("kubernetes", "cobra"), ("kubernetes", "grpc"), ("kubernetes", "zap"), ("prometheus", "grpc"),
   ("prometheus", "zap"), ("tailscale", "cobra"), ("tailscale", "prometheus"), ("tailscale", "zap"),
   ("traefik", "go-redis"), ("traefik", "grpc"), ("traefik", "zap")]

partial def findRoot (d : System.FilePath) : IO System.FilePath := do
  if ← (d / "run" / "lakefile.toml").pathExists then return d
  match d.parent with
  | some p => findRoot p
  | none => throw (IO.userError "no folder above here holds run/lakefile.toml")

/-- The files that the reviewed list holds for the pins, by repository name. A pin that moves
needs a row at its new commit, so somebody has to read the file again. -/
def reviewed (repos : List Repo) (rows : List TestFile) : List (String × String) :=
  repos.flatMap fun r => (rows.filter fun t => t.url == r.url && t.commit == r.commit).map (r.name, ·.path)

/-- The four files of #1364's design, which hold 7 registrations of test doubles. -/
def expectedTests : List (String × String) :=
  [("etcd", "pkg/grpctesting/stub_server.go"), ("grpc", "internal/stubserver/stubserver.go"),
   ("kubernetes", "pkg/kubelet/cm/devicemanager/plugin/v1beta1/stub.go"),
   ("kubernetes", "pkg/kubelet/pluginmanager/pluginwatcher/example_plugin.go")]

/-- A good row, and rows that differ from it in one cell. -/
def testTables : List (String × List (List String) × Bool) :=
  let oid := "0a173d0410a96d01091b484daae81365bbcde57e"
  let url := "https://example.com/r"
  let good := [url, oid, "a b.go", oid, "a stub"]
  [("reads one row", [good], true),
   ("reads one path with two blobs", [good, [url, oid, "a b.go", oid.replace "0a" "0b", "a stub"]], true),
   ("refuses a file twice, for another commit and reason too",
      [good, [url, oid.replace "0a" "0b", "a b.go", oid, "a fake"]], false),
   ("refuses a repository that is no URL", [["r", oid, "a.go", oid, "a stub"]], false),
   ("refuses a branch as the commit", [[url, "main", "a.go", oid, "a stub"]], false),
   ("refuses a short blob", [[url, oid, "a.go", "0a173d0", "a stub"]], false),
   ("refuses an empty path", [[url, oid, "", oid, "a stub"]], false),
   ("refuses an empty reason", [[url, oid, "a.go", oid, ""]], false),
   ("refuses a row without a reason", [[url, oid, "a.go", oid]], false)]

def checks : IO (List (String × Bool)) := do
  let root ← findRoot (← IO.currentDir)
  let reposText ← IO.FS.readFile (root / "run" / "repos.tsv")
  let pairsText ← IO.FS.readFile (root / "run" / "pinned-pairs.tsv")
  let testsText ← IO.FS.readFile (root / TestFile.file)
  let repos := readRepos reposText
  let pairs := readPairs pairsText
  let names := (repos.toOption.getD []).map (·.name)
  return [ ("repos.tsv passes readRepos with 13 rows", (repos.toOption.map (·.length)) == some 13),
      ("pinned-pairs.tsv passes readPairs", pairs.toOption.isSome),
      ("pinned-pairs.tsv holds the 20 pairs of exit criterion 3, in order", pairs.toOption == some expectedPairs),
      ("every name of a pinned pair is a repos.tsv name",
        expectedPairs.all fun (a, b) => names.contains a && names.contains b),
      ("test-files-reviewed.tsv holds the four files of the design at the pins of repos.tsv, and no other",
        (TestFile.read testsText).toOption.map (reviewed (repos.toOption.getD [])) == some expectedTests) ] ++
    testTables.map fun (name, rows, reads) =>
      (s!"a list of test files {name}",
        (TestFile.read (MitosTable.render TestFile.header rows)).toBool == reads)

end RunTest.Suite.Repos
