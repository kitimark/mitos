module

public import Cli.Ci
public import Cli.Tracked
meta import Cli.Ci
meta import Cli.Shell
meta import Cli.Named
meta import Cli.Tracked
meta import Cli.Repo

public section

/-!
# What each command of CI is

`kindOf` gives each command of a text one kind, and `sortOut` makes two lists of them: what `mitos checks` follows or knows to check nothing,
and what it does not understand. `sortOut_all` says that each command is in one of the two. An answer names what is in the second.

What a person vouches for is the list `idle`. A command that is missing there costs a line of an answer. One that is there
and can fail because of the code would be a check that nobody hears of.
-/

namespace Cli

inductive Kind where
  /-- It runs nothing, as `A=1` or `command -v x`. -/
  | nothing
  /-- A command of Lake or a program that Lake built, which the list of calls has too. -/
  | lake
  /-- It starts these files, and they are read too. -/
  | script (fs : List String)
  /-- A function of the same text. What it runs is read where it is defined. -/
  | function
  /-- It checks nothing of the code. -/
  | idle
  /-- What it runs is in a variable, or Lake has no such command. -/
  | unread (text : String)
  /-- A program that nobody here knows. -/
  | other
  deriving BEq, Repr

def Kind.known : Kind → Bool
  | .unread _ | .other => false
  | _ => true

/-- Programs and words of the shell that check nothing of the code. `grep` and others are apart, in `looksAt`. -/
def idle : List String := [
  -- The shell.
  ":", "[", "[[", "((", "test", "true", "false", "echo", "printf", "cd", "pushd", "popd", "set", "shopt", "unset", "export", "local", "declare", "readonly", "read", "mapfile", "shift",
  "return", "exit", "trap", "wait", "let", "for", "case", "select", "break", "continue", "type", "hash", "ulimit", "umask",
  -- Files and texts.
  "cat", "ls", "cp", "mv", "rm", "mkdir", "rmdir", "touch", "chmod", "chown", "ln", "head", "tail", "sort", "uniq", "wc", "cut", "tr", "tee", "sed", "awk", "jq", "yq", "xargs", "find", "paste",
  "basename", "dirname", "realpath", "readlink", "pwd", "stat", "mktemp", "sha256sum", "shasum", "md5sum", "base64", "tar", "gzip", "gunzip", "zip", "unzip", "zstd", "xz", "rsync", "install", "seq",
  -- The machine.
  "date", "sleep", "uname", "whoami", "id", "which", "df", "du", "free", "ps", "kill", "pkill", "nproc", "env", "printenv", "sysctl",
  -- What fetches something.
  "curl", "wget", "gh", "apt", "apt-get", "brew", "elan", "rustup", "pip", "pip3", "sudo", "systemctl"]

/-- Whether a command looks for something in the files of the repository, as `! grep -r sorry src` does. `there` knows its files and
folders. A text from another command, or from a file that CI has made, is none of the code. -/
def looksAt (there : String → Bool) (words : List String) : Bool :=
  let args (ws : List String) := ws.filter (!·.startsWith "-")
  let some_ (as : List String) := as.any fun a => there a || a.contains '$' && !a.startsWith "$RUNNER_TEMP" && !a.startsWith "$TMP" || a.contains '*' || a == "."
  match words with
  | "git" :: ws => match ws.dropWhile (·.startsWith "-") with
    | "grep" :: _ => true
    | "diff" :: ws => ws.any ["--exit-code", "--quiet", "--check"].contains
    | "status" :: _ => ws.contains "--porcelain"
    | v :: _ => ["diff-index", "diff-files", "diff-tree"].contains v
    | [] => false
  | w :: ws =>
    -- The first word is what it looks for, if no option says that.
    let files := if ws.any fun a => a.startsWith "-e" || a.startsWith "-f" then args (noValues ws) else (args ws).drop 1
    if ["grep", "egrep", "fgrep", "rg"].contains w then some_ files || files.isEmpty && ws.any fun a => a.startsWith "-" && !a.startsWith "--" && a.toLower.contains 'r'
    else ["diff", "cmp"].contains w && some_ (args ws)
  | [] => false
where
  noValues : List String → List String
    | a :: b :: ws => if a == "-e" || a == "-f" then noValues ws else a :: noValues (b :: ws)
    | ws => ws

#guard ["! grep -rn sorry src", "grep -rn sorry", "grep -L x *.lean", "git diff --exit-code", "diff a.txt $x", "grep -e a -e b src"].all fun t => (shell t).any (looksAt (["src", "a.txt"].contains ·) ·.words)
#guard ["x | grep -q sorry", "grep -qxF \"$id\"", "grep -q x made.md", "git diff -- src", "cmp -s x y", "grep src", "grep -v -e \"^$x\""].all fun t => (shell t).all (!looksAt (["src"].contains ·) ·.words)

/-- Tools that build or test code of any language. One that is not here comes later in the line of an answer. -/
def tools : List String := ["go", "cargo", "npm", "npx", "pnpm", "yarn", "bun", "deno", "node", "make", "just", "cmake", "ctest", "ninja", "bazel", "bazelisk", "pytest",
  "tox", "nox", "uv", "mypy", "ruff", "mvn", "gradle", "./mvnw", "./gradlew", "dotnet", "swift", "bundle", "rake", "buf", "golangci-lint", "shellcheck", "actionlint"]

/-- What such a tool is asked for when it only prepares something. -/
private def prepares : List String := ["install", "ci", "i", "add", "get", "mod", "download", "fetch", "env", "version", "cache", "clean", "login", "publish"]

/-- Whether the words of a command are on the lists of those that check nothing. -/
def isIdle : List String → Bool
  | [] => true
  | w :: ws =>
    let first := ws.find? (!·.startsWith "-")
    idle.contains w && !(w == "find" && ws.any (·.startsWith "-exec")) || ["git", "grep", "egrep", "fgrep", "rg", "diff", "cmp"].contains w || ws.any ["-V", "--version"].contains ||
      tools.contains w && first.elim (ws.contains "-v") prepares.contains

#guard [["go", "mod", "download"], ["npm", "ci"], ["node", "--version"], ["echo", "go", "test"], ["git", "fetch"], ["grep", "x"], ["go", "version"]].all isIdle
#guard [["go", "test", "./..."], ["make"], ["shellcheck", "a.sh"], ["find", ".", "-exec", "x"], ["source", "gone.sh"], ["./made/here"], ["docker", "run"]].all (!isIdle ·)

/-- The words after `lake`, without its options in front. -/
private def lakeVerb : List String → List String
  | [] => []
  | w :: ws => if !w.startsWith "-" then w :: ws else if w == "--dir" || w == "-d" || valued.contains w then (match ws with | _ :: ws => lakeVerb ws | [] => []) else lakeVerb ws

private def Command.like (a b : Command) : Bool := a.verb == b.verb && a.args == b.args

/-- What the reader of a text knows about it. -/
structure Known where
  /-- What Lake runs, as another reader found it. -/
  calls : List Command
  /-- Variables that hold a program of Lake. -/
  vars : List String := []
  functions : List String := []
  starts : List String → List String
  /-- Whether the repository has a file or a folder with this path. -/
  there : String → Bool := fun _ => false
  /-- What a command is called, if a part of that is in a variable. -/
  hidden : List String → Option String := fun _ => none

/-- The kind of a command, from its words. `n` is the number of `lake env` that can be before it. -/
def kindOf (k : Known) (n : Nat) (words : List String) : Kind :=
  match k.hidden words with
  | some t => .unread t
  | none => match started words with
    | [] => .nothing
    | w :: ws =>
      let text := " ".intercalate (w :: ws)
      let called (_ : Unit) := (commandsOf text).head?.any fun c => k.calls.any c.like
      if k.vars.contains w then .lake
      else if (w.splitOn ".lake/build/bin/").length > 1 then if called () then .lake else .unread text
      else if (w.splitOn "/").getLast! == "lake" then match lakeVerb ws, n with
        | [], _ => .idle
        | v :: vs, n =>
          -- Its targets come from somewhere else.
          if words.head? == some "xargs" then .unread (" ".intercalate words)
          else if idleVerbs.contains v || v == "script" && vs.head? != some "run" then .idle
          else if called () then .lake
          else match n with
            | n + 1 => if v == "env" then kindOf k n vs else .unread text
            | 0 => .unread text
      else match k.starts (w :: ws) with
        | fs@(_ :: _) => .script fs
        | [] => if k.functions.contains w then .function
          -- A shell with a text of its own: that one is read too.
          else if ((ShellCommand.mk 0 words).text?).isSome then .nothing
          else if looksAt k.there (w :: ws) || words.head? == some "xargs" && ["grep", "rg"].contains w then .other
          else if isIdle (w :: ws) then .idle else .other

/-- Actions of others that prepare something or keep files. -/
def idleAction (uses : String) : Bool :=
  match ((uses.splitOn "@").headD "").splitOn "/" with
  | owner :: name :: _ => owner == "actions" || (name.splitOn "setup").length > 1 || (name.splitOn "cache").length > 1 || (name.splitOn "install").length > 1 ||
      ["checkout", "create-pull-request", "action-gh-release", "actions-gh-pages", "free-disk-space", "paths-filter", "ssh-agent"].contains name
  | _ => false

#guard idleAction "actions/checkout@v4" && idleAction "dorny/paths-filter@v3" && idleAction "docker/setup-buildx-action@v3" && !idleAction "a/docs-action@v1" && !idleAction "docker://x"

/-- What says yes or no to a text. -/
private def judges : List String := ["test", "[", "[[", "grep", "egrep", "fgrep", "rg"]

/-- Whether a command judges what a program of the project printed, as in `test "$(lake exe m)" = 1`. That the program ends with 0 is
less than that. `busy` are the lines that run such a program. -/
def judged (busy : List Nat) (c : ShellCommand) (a : Kind) : Kind :=
  if a == .idle && busy.contains c.line && (started c.words).head?.any judges.contains then .other else a

/-- The commands with their kinds: those that are understood, and those that are not. -/
def sortOut (k : Known) (cs : List ShellCommand) : List (ShellCommand × Kind) × List (ShellCommand × Kind) :=
  let kinds := cs.map fun c => (c, kindOf k 3 c.words)
  let busy := kinds.filterMap fun (c, a) => match a with | .lake | .script _ => some c.line | _ => none
  (kinds.map fun (c, a) => (c, judged busy c a)).partition (·.2.known)

/-- **No command is dropped.** Each one is understood, or it is in the list of those that are not. -/
theorem sortOut_all (k : Known) {cs : List ShellCommand} {c : ShellCommand} (h : c ∈ cs) :
    (∃ a, (c, a) ∈ (sortOut k cs).1) ∨ ∃ a, (c, a) ∈ (sortOut k cs).2 := by
  simp only [sortOut, List.partition_eq_filter_filter]
  generalize ((cs.map fun c => (c, kindOf k 3 c.words)).filterMap _) = busy
  have hm : (c, judged busy c (kindOf k 3 c.words)) ∈ (cs.map fun c => (c, kindOf k 3 c.words)).map fun (c, a) => (c, judged busy c a) :=
    List.mem_map.2 ⟨_, List.mem_map.2 ⟨c, h, rfl⟩, rfl⟩
  cases hk : (judged busy c (kindOf k 3 c.words)).known with
  | true => exact .inl ⟨_, List.mem_filter.2 ⟨hm, hk⟩⟩
  | false => exact .inr ⟨_, List.mem_filter.2 ⟨hm, by simp [hk]⟩⟩

/-- What is not understood is unread or unknown, and nothing else. -/
theorem sortOut_named (k : Known) {cs : List ShellCommand} {c : ShellCommand} {a : Kind} (h : (c, a) ∈ (sortOut k cs).2) :
    a = .other ∨ ∃ t, a = .unread t := by
  simp only [sortOut, List.partition_eq_filter_filter] at h
  have := (List.mem_filter.1 h).2
  cases a <;> simp_all [Kind.known]

private def k : Known := { calls := [⟨"", "build", []⟩, ⟨"", "env", ["lean", "A.lean"]⟩], functions := ["f"], starts := fun ws => if ws.head? == some "./a" then ["a"] else [] }
#guard ["lake build", "lake env lean A.lean", "lake env ./a", "lake env printenv", "lake --dir x update", "lake", "f x", "A=1", "bash -c 'x'"].map (fun t => (shell t).map (kindOf k 3 ·.words)) ==
  [[.lake], [.lake], [.script ["a"]], [.idle], [.idle], [.idle], [.function], [], [.nothing]]
#guard (sortOut k (shell "test \"$(lake build)\" = 1; [ a ]\ntest a")).2.map (·.1.words.headD "") == ["test", "["]
#guard ["echo m | xargs lake build"].map (fun t => (shell t).map (kindOf k 3 ·.words)) == [[.idle, .unread "xargs lake build"]]
#guard ["lake test", "lake samply m", "lake env x", "/opt/lake lint"].map (fun t => (shell t).map (kindOf k 3 ·.words)) ==
  [[.unread "lake test"], [.unread "lake samply m"], [.other], [.unread "/opt/lake lint"]]

end Cli
