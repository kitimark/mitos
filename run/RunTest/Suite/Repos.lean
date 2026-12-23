module

public import MitosRun.Tables

/-!
The two tables that ship with `run/`, read by the shipped readers: `repos.tsv` and
`pinned-pairs.tsv`. The files are found from the repository root, the folder above the one that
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

def checks : IO (List (String × Bool)) := do
  let root ← findRoot (← IO.currentDir)
  let reposText ← IO.FS.readFile (root / "run" / "repos.tsv")
  let pairsText ← IO.FS.readFile (root / "run" / "pinned-pairs.tsv")
  let repos := readRepos reposText
  let pairs := readPairs pairsText
  let names := (repos.toOption.getD []).map (·.name)
  return [ ("repos.tsv passes readRepos with 13 rows", (repos.toOption.map (·.length)) == some 13),
      ("pinned-pairs.tsv passes readPairs", pairs.toOption.isSome),
      ("pinned-pairs.tsv holds the 20 pairs of exit criterion 3, in order", pairs.toOption == some expectedPairs),
      ("every name of a pinned pair is a repos.tsv name",
        expectedPairs.all fun (a, b) => names.contains a && names.contains b) ]

end RunTest.Suite.Repos
