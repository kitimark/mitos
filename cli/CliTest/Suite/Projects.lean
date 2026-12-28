module

public import CliTest.Kit
public import Cli.Config
public import Cli.Lake

public section

/-!
# Questions about other projects, in `cli/projects/<name>/`

`questions.toml` has the repository, the commit and the questions, and `mitos.toml` the configuration that answers
them. Their form is checked without network. The questions are asked only with both `MITOS_PROJECT`, the folder of a
checkout that has the commit, and `MITOS_PROJECT_NAME`. The checkout is not changed: a clone of it is asked.

    MITOS_PROJECT=~/etcd MITOS_PROJECT_NAME=etcd lake --dir cli test -- Projects
-/

namespace CliTest
open Lean (Json)
open Cli

structure Asked where
  ask : String
  complete : Bool
  has : List String
  lacks : List String

structure Questions where
  commit : String
  asked : List Asked

private def Questions.load (file : System.FilePath) : IO Questions := do
  let t ← match ← parseToml file.toString (← IO.FS.readFile file) with
    | .ok t => pure t
    | .error e => throw (.userError e)
  let only (ks : List Lean.Name) (t : Lake.Toml.Table) : IO Unit :=
    for k in t.keys do unless ks.contains k do throw (.userError s!"unknown key {k}")
  let need (t : Lake.Toml.Table) (k : Lean.Name) : IO String :=
    match str? t k with
    | some "" | none => throw (.userError s!"no `{k}`")
    | some s => pure s
  only [`repo, `commit, `question] t
  unless (← need t `repo).startsWith "https://" do throw (.userError "`repo` is not an https address")
  let commit ← need t `commit
  unless commit.length == 40 && commit.all (·.isHexDigit) do throw (.userError "`commit` is not a full commit")
  let asked ← (tables t `question).mapM fun q => do
    only [`ask, `why, `status, `has, `lacks] q
    let ask ← need q `ask
    discard <| need q `why
    let status ← need q `status
    unless status == "COMPLETE" || status == "OPEN" do throw (.userError s!"{ask}: `status` is {status}")
    let has := (strs? q `has).getD []
    let lacks := (strs? q `lacks).getD []
    if has.isEmpty then throw (.userError s!"{ask}: nothing in `has`")
    if has.any lacks.contains then throw (.userError s!"{ask}: a name is in `has` and in `lacks`")
    pure ({ ask, complete := status == "COMPLETE", has, lacks } : Asked)
  if asked.isEmpty then throw (.userError "no [[question]]")
  return { commit, asked }

private def Context.ask (c : Context) (name : String) (checkout : System.FilePath) (config : String) (q : Questions) : CheckM Unit := do
  let p : Project := ⟨c.tmp / name, c.cli / ".lake" / "build" / "bin" / "mitos"⟩
  discard <| must c.tmp "git" #["clone", "-q", "--shared", "--no-checkout", (← IO.FS.realPath checkout).toString, p.dir.toString]
  discard <| p.git #["checkout", "-q", q.commit]
  p.write "mitos.toml" config
  for a in q.asked do
    group a.ask do
      let j ← p.answer (if a.complete then 0 else 3) ("ask" :: (a.ask.splitOn " ").filter (· != ""))
      let reached ← (← items j "reached").mapM (text · "name")
      for n in a.has do expect s!"reaches {n}" (reached.contains n)
      for n in a.lacks do expect s!"does not reach {n}" (!reached.contains n)

namespace Suite

def projects : Suite where
  name := "Projects"
  run c := do
    let names := ((← (c.cli / "projects").readDir).toList.map (·.fileName)).mergeSort
    let checkout ← IO.getEnv "MITOS_PROJECT"
    let wanted ← IO.getEnv "MITOS_PROJECT_NAME"
    expect "MITOS_PROJECT and MITOS_PROJECT_NAME come together" (checkout.isSome == wanted.isSome)
    if let some w := wanted then expect s!"there is a project {w}" (names.contains w) s!"{names}"
    for name in names do
      group name do
        let dir := c.cli / "projects" / name
        let q ← Questions.load (dir / "questions.toml")
        let config ← IO.FS.readFile (dir / "mitos.toml")
        discard <| Config.load "mitos.toml" config
        expect "its files can be read" true
        if let some checkout := checkout then
          if wanted == some name then c.ask name checkout config q

end Suite
end CliTest
