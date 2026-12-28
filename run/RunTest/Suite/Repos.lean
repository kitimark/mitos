module

public import MitosRun.TestFiles
public import MitosRun.Releases

/-!
Four tables that ship with `run/`, read by the shipped readers: `repos.tsv`, `pinned-pairs.tsv`,
`test-files-reviewed.tsv` and `releases-reviewed.tsv`. The files are found from the repository root, the
folder above the one that holds `run/lakefile.toml`, and the suite reads nothing under `eval/`. That the
fetched GoMod fixture's rows join `repos.tsv` is checked by `eval/diff`'s lake test (J1), since this lane
does not take `eval/oracle/`.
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

/-- The releases that the list gives the pins, by repository name. -/
def releasesOf (repos : List Repo) (rows : List ModRow) : List (String × Mitos.Snapshot.Release) :=
  repos.flatMap fun r => (ModRow.releases rows r).map (r.name, ·)

/-- A good row of each kind, and rows that differ from one of them in one cell. -/
def modTables : List (String × List (List String) × Bool) :=
  let oid := "0a173d0410a96d01091b484daae81365bbcde57e"
  let url := "https://example.com/r"
  let tag := ["release", url, oid, "go.mod", "v1.2.0", "-", "-", "the tag v1.2.0"]
  let beside := ["folder", url, oid, "go.mod", "../api", "https://example.com/api", "go.mod", "the workspace"]
  [("reads a release and a folder of one go.mod", [tag, beside], true),
   ("reads one go.mod at two commits", [tag, tag.set 2 (oid.replace "0a" "0b")], true),
   ("reads two folders of one go.mod", [beside, beside.set 4 "/src/api"], true),
   ("refuses a second release of a go.mod", [tag, tag.set 4 "v1.3.0"], false),
   ("refuses a second meaning of a folder", [beside, beside.set 6 "v2/go.mod"], false),
   ("refuses another kind of row", [tag.set 0 "tag"], false),
   ("refuses a repository that is no URL", [tag.set 1 "r"], false),
   ("refuses a tag as the commit", [tag.set 2 "v1.2.0"], false),
   ("refuses a release without a go.mod", [tag.set 3 ""], false),
   ("refuses a version without its v", [tag.set 4 "1.2.0"], false),
   ("refuses a release with another repository", [tag.set 5 url], false),
   ("refuses a module path as a folder", [beside.set 4 "example.com/api"], false),
   ("refuses a folder in no repository", [beside.set 5 "-"], false),
   ("refuses a folder without a go.mod", [beside.set 6 ""], false),
   ("refuses a row without a reason", [tag.set 7 ""], false),
   ("refuses a row with a cell too few", [tag.dropLast], false)]

/-- What the rows of a table say of `web`, which has one pin beside `api` and two of `twin`. -/
def modChecks : List (String × Bool) :=
  let oid (c : Char) := String.ofList (List.replicate 40 c)
  let repo (name url : String) (c : Char) : Repo := ⟨name, url, oid c, "MIT"⟩
  let web := repo "web" "https://example.com/web" '1'
  let api := repo "api" "https://example.com/api" '2'
  let repos := [web, api, repo "twin" "https://example.com/twin" '3', repo "twin-old" "https://example.com/twin" '4']
  let row (commit : Char) (path : String) (fact : ModFact) : ModRow := ⟨web.url, oid commit, path, fact, "read"⟩
  let rows := [row '1' "go.mod" (.release "v1.2.0"), row '9' "v2/go.mod" (.release "v2.0.0"),
    row '1' "go.mod" (.folder "../api" api.url "go.mod"),
    row '1' "go.mod" (.folder "../twin" "https://example.com/twin" "go.mod"),
    row '1' "go.mod" (.folder "../gone" "https://example.com/gone" "go.mod")]
  [("a release counts at the commit of its row alone",
      ModRow.releases rows web == [⟨"go.mod", "v1.2.0"⟩] && (ModRow.releases rows api).isEmpty),
   ("a folder leads to the one pin of its repository, and nowhere when the scan has none or two",
      ModRow.outside rows repos web == [⟨"go.mod", "../api", "api", "go.mod"⟩]),
   ("a pin that moved away from its rows is named, and one with a row or in no row is not",
      ModRow.moved rows { web with commit := oid '5' } && !ModRow.moved rows web && !ModRow.moved rows api)]

def checks : IO (List (String × Bool)) := do
  let root ← findRoot (← IO.currentDir)
  let reposText ← IO.FS.readFile (root / "run" / "repos.tsv")
  let pairsText ← IO.FS.readFile (root / "run" / "pinned-pairs.tsv")
  let testsText ← IO.FS.readFile (root / TestFile.file)
  let modsText ← IO.FS.readFile (root / ModRow.file)
  let repos := readRepos reposText
  let pairs := readPairs pairsText
  let names := (repos.toOption.getD []).map (·.name)
  return [ ("repos.tsv passes readRepos with 13 rows", (repos.toOption.map (·.length)) == some 13),
      ("pinned-pairs.tsv passes readPairs", pairs.toOption.isSome),
      ("pinned-pairs.tsv holds the 20 pairs of exit criterion 3, in order", pairs.toOption == some expectedPairs),
      ("every name of a pinned pair is a repos.tsv name",
        expectedPairs.all fun (a, b) => names.contains a && names.contains b),
      ("test-files-reviewed.tsv holds the four files of the design at the pins of repos.tsv, and no other",
        (TestFile.read testsText).toOption.map (reviewed (repos.toOption.getD [])) == some expectedTests),
      ("releases-reviewed.tsv gives grpc-go its release at the pin of repos.tsv, and no other pin one",
        (ModRow.read modsText).toOption.map (releasesOf (repos.toOption.getD [])) ==
          some [("grpc", ⟨"go.mod", "v1.85.0"⟩)]) ] ++ modChecks ++
    modTables.map (fun (name, rows, reads) =>
      (s!"a list of releases {name}",
        (ModRow.read (MitosTable.render ModRow.header rows)).toBool == reads)) ++
    testTables.map fun (name, rows, reads) =>
      (s!"a list of test files {name}",
        (TestFile.read (MitosTable.render TestFile.header rows)).toBool == reads)

end RunTest.Suite.Repos
