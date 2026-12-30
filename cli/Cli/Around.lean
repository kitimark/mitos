module

public import Cli.Repo

public section

/-!
# The variables of the environment that a check can depend on

A check that passed with `FOO=1` says nothing of one without it. But if each variable mattering, a new terminal would make every pass old. So a variable counts in three
cases, whatever language reads it:

- its name is a word in a command that was asked for
- its name is a word in a file of the repository, also in one that Git does not know yet
- a tool under the checks reads it, such as `LEAN_PATH`, `GOFLAGS`, `NODE_OPTIONS` or `PATH` (`ofTools`)

What is not seen: a name that a program puts together, one that only a package outside of the repository or a submodule reads, and a tool that is not listed here.
-/

namespace Cli

/-- What the shell sets by itself for each process. -/
def ofShell : List String := ["_", "PWD", "OLDPWD", "SHLVL"]

/-- Whether Lake, Lean, Go, Node, a C compiler or the shell reads this variable. -/
def ofTools (name : String) : Bool :=
  ["PATH", "HOME", "CI", "TZ", "LANG", "LANGUAGE", "CC", "CXX", "AR", "LD", "CFLAGS", "CXXFLAGS", "CPPFLAGS", "LDFLAGS", "BASH_ENV", "BASHOPTS", "SHELLOPTS", "ENV", "XDG_CACHE_HOME",
    "GIT_DIR", "GIT_WORK_TREE"].contains name ||
  ["LEAN", "LAKE", "ELAN_", "MATHLIB_", "GO", "CGO_", "NODE_", "NPM_", "npm_config_", "TS_", "LC_", "LD_", "DYLD_", "CARGO_", "RUST", "PYTHON", "GIT_CONFIG"].any (name.startsWith ·)

private def isPart (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The words of a text that can be a name. -/
def nameWords (text : String) : List String := (text.split (!isPart ·)).toList.map (·.copy) |>.filter (· != "")

/-- The variables that count. `named` are the words of the commands and of the files. -/
def mattering (named : List String) (all : List (String × String)) : List (String × String) :=
  all.filter fun (n, _) => !ofShell.contains n && (ofTools n || named.contains n)

/-- **A variable that a command names counts**, with its value, unless the shell sets it itself. -/
theorem mattering_named {named : List String} {all : List (String × String)} {n v : String} (h : (n, v) ∈ all) (hn : n ∈ named) (hs : n ∉ ofShell) :
    (n, v) ∈ mattering named all := by
  simp only [mattering, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem]
  exact ⟨h, by simpa using hs, .inr hn⟩

#guard nameWords "test \"$FOO\" = 1 && ${BAR:-x}" == ["test", "FOO", "1", "BAR", "x"]
#guard mattering ["FOO", "PWD"] [("FOO", "1"), ("BAR", "2"), ("PWD", "/a"), ("PATH", "p"), ("GOFLAGS", "")] == [("FOO", "1"), ("PATH", "p"), ("GOFLAGS", "")]

/-- The variables of this process. The names come from `bash`, since a value can have any sign in it. -/
private def all : IO (List (String × String)) := do
  let names := lines (← sh "bash" #["--norc", "-c", "compgen -e"])
  (names.mergeSort).filterMapM fun n => return (← IO.getEnv n).map (n, ·)

/-- A name for the variables that can matter to these commands, with their values. A value can be a secret, so only its hash is written. -/
def envName (root : String) (commands : List String) : IO String := do
  let vars ← all
  let ask := (vars.map (·.1)).filter fun n => n.all isPart && !ofShell.contains n && !ofTools n
  let found ← if ask.isEmpty then pure "" else do
    let r ← IO.Process.output { cmd := "git", args := #["grep", "-hoIwF", "--untracked", "--no-color"] ++ (ask.flatMap (["-e", ·])).toArray, cwd := some root }
    -- 1 says that there is none.
    if r.exitCode > 1 then throw (.userError s!"git grep did not look for the variables: {r.stderr}")
    pure r.stdout
  let words := (Std.HashSet.ofList (lines found)).toList ++ commands.flatMap nameWords
  let text := "\x00".intercalate ((mattering words vars).map fun (n, v) => s!"{n}={v}")
  return (← sh "git" #["hash-object", "--stdin"] root (input := some text)).trimAscii.copy

end Cli
