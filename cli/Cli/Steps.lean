module

public import Cli.Yaml
meta import Cli.Yaml
meta import Cli.Word
meta import Cli.Repo

public section

/-!
# The steps of a workflow
-/

namespace Cli

/-- What a step runs. -/
structure Step where
  line : Nat
  /-- The folder that it runs in. -/
  dir : String
  run : String
  /-- What reads `run`, if the step says it. -/
  shell : Option String := none
  deriving BEq, Repr, Inhabited

/-- Whether this is the key of a step. `run` is also the name of an output of a job. -/
def Entry.ofStep (e : Entry) (key : String) : Option (List String) := match e.path with
  | k :: item :: "steps" :: job => if k == key && item.startsWith "-" then some (item :: "steps" :: job) else none
  | _ => none

def valueAt (es : List Entry) (path : List String) : Option String := (es.find? (·.path == path)).map (·.value)

/-- The scripts in the `run:` keys of a workflow or an action. -/
def runsOf (es : List Entry) : List Step := es.filterMap fun e => do
  let step ← e.ofStep "run"
  let own (key : String) := (valueAt es (key :: step)).or ((valueAt es ([key, "run", "defaults"] ++ step.drop 2)).or (valueAt es [key, "run", "defaults"]))
  return { line := e.line, dir := folder "" ((own "working-directory").getD ""), run := e.value, shell := own "shell" }

/-- The language of a step, if it is another one than that of a shell such as `bash`. -/
def Step.language (s : Step) : Option String := s.shell.bind fun sh =>
  let name := (((sh.splitOn " ").headD "").splitOn "/").getLast!
  if ["bash", "sh", "zsh", "dash", "ksh"].contains name then none else some name

#guard runsOf (yaml "steps:\n- run: x") == [⟨2, "", "x", none⟩]
#guard runsOf (yaml "o:\n  run: w\nsteps:\n  - run: x\n  - name: y\n    run: |\n      p\n\n      q\n  - z: 1") == [⟨4, "", "x", none⟩, ⟨7, "", "      p\n\n      q", none⟩]
#guard runsOf (yaml "defaults:\n  run:\n    working-directory: a\njobs:\n  j:\n    steps:\n    - run: x\n    - run: >\n        y\n        z\n      working-directory: ./b/") ==
  [⟨7, "a", "x", none⟩, ⟨9, "b", "y z", none⟩]

#guard (runsOf (yaml "steps:\n- run: x\n  shell: python {0}\n- run: y\n  shell: bash -e {0}")).map (·.language) == [some "python", none]

/-- A list or a map in brackets that can have a step in it. `yaml` does not look inside, so nobody knows what it runs. -/
def Entry.closed (e : Entry) : Bool :=
  (e.value.startsWith "{" || e.value.startsWith "[") && ["run:", "run\":", "run':"].any fun k => (e.value.splitOn k).length > 1

#guard (yaml "steps:\n- { run: x }\n- \"run\" : y").map (fun e => (e.path.headD "", e.closed)) == [("-2", true), ("run", false)]
#guard ((yaml "a: ${{ x }}\nb: [run, y]").any (·.closed)) == false

/-- The files that say what a step with `uses: ./folder` runs. The folder can be anywhere. -/
def actionFiles (e : Entry) : List String := match (e.path.headD "" == "uses", e.value.dropPrefix? "./") with
  | (true, some d) => ["action.yml", "action.yaml"].map (join d.copy)
  | _ => []

#guard ((yaml "steps:\n- uses: ./ci/act\n- uses: a/b@v1").flatMap actionFiles) == ["ci/act/action.yml", "ci/act/action.yaml"]

/-- The files of other systems that run checks. Nobody reads them here. -/
def otherCi (f : String) : Bool :=
  [".gitlab-ci.yml", ".circleci/config.yml", ".travis.yml", ".cirrus.yml", ".drone.yml", ".woodpecker.yml", "azure-pipelines.yml", "bitbucket-pipelines.yml", "appveyor.yml", ".appveyor.yml",
    "Jenkinsfile"].contains f || [".buildkite/", ".woodpecker/", ".gitea/workflows/", ".forgejo/workflows/", ".gitlab/ci/"].any (f.startsWith ·) && (f.endsWith ".yml" || f.endsWith ".yaml")

def ofCi (f : String) : Bool := f.startsWith ".github/" && (f.endsWith ".yml" || f.endsWith ".yaml")

end Cli
