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

Any command that is not known to be idle is named. It is idle if three things hold, and a person vouches for the lists behind them:

- Its program is in `idle`: whether it ends with 0 says nothing of a text that it reads. One that is missing there costs a line of an answer.
- It has no option or program text that makes it say yes or no, as in `sort -c` and `awk '/x/ { exit 1 }'` (`judgesItself`).
- If it judges a text, as `test` and `grep` do, then this text does not come from the files of the repository or from a program of the project, by a
  `|`, a `$( )` or a variable (`heard`).

What is not seen: a command that fails because a file is gone, as in `cp a b`, and one that installs what a manifest asks for, as `npm ci` does.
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

/-- Programs and words of the shell that end with 0 whatever a text says. `grep` and others are apart, in `looksAt`. -/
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

/-- The words after `git`, from the command on: `git -C a diff` is a `diff`. -/
def gitVerb : List String → List String
  | [] => []
  | [w] => if w.startsWith "-" then [] else [w]
  | w :: v :: ws => if ["-C", "-c", "--git-dir", "--work-tree", "--namespace"].contains w then gitVerb ws else if w.startsWith "-" then gitVerb (v :: ws) else w :: v :: ws

private def args (ws : List String) : List String := ws.filter (!·.startsWith "-")

/-- Whether a word can be a file of the repository. -/
private def ofRepository (there : String → Bool) (a : String) : Bool :=
  there a || a.contains '$' && !a.startsWith "$(" && !a.startsWith "$RUNNER_TEMP" && !a.startsWith "$TMP" || a.contains '*' || a == "."

/-- Whether a command looks for something in the files of the repository, as `! grep -r sorry src` does. `there` knows its files and
folders. A text from another command, or from a file that CI has made, is none of the code. -/
def looksAt (there : String → Bool) (words : List String) : Bool :=
  match words with
  | "git" :: ws => match gitVerb ws with
    | "grep" :: _ => true
    | "diff" :: ws => ws.any ["--exit-code", "--quiet", "--check"].contains
    | "status" :: _ => ws.contains "--porcelain"
    | v :: _ => ["diff-index", "diff-files", "diff-tree"].contains v
    | [] => false
  | w :: ws =>
    -- The first word is what it looks for, if no option says that.
    let files := if ws.any fun a => a.startsWith "-e" || a.startsWith "-f" then args (noValues ws) else (args ws).drop 1
    if ["grep", "egrep", "fgrep", "rg"].contains w then files.any (ofRepository there) || files.isEmpty && ws.any fun a => a.startsWith "-" && !a.startsWith "--" && a.toLower.contains 'r'
    else ["diff", "cmp"].contains w && (args ws).any (ofRepository there)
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

/-- What such a tool is asked for when it only prepares something. For `make` and `just` each of these words is a rule of the project. -/
private def prepares (tool verb : String) : Bool :=
  if ["npm", "pnpm", "yarn", "bun"].contains tool then ["install", "ci", "i", "add", "cache", "version", "login", "publish"].contains verb
  else if tool == "go" then ["get", "mod", "env", "version", "clean"].contains verb
  else if tool == "cargo" then ["install", "add", "fetch", "clean", "login", "version"].contains verb
  else ["uv", "bundle", "dotnet", "bazel", "bazelisk", "deno"].contains tool && ["install", "add", "fetch", "cache", "clean", "version"].contains verb

/-- The commands of Git that say nothing of what is in the files. `git apply --check` is none of them. -/
private def idleGit : List String := ["add", "am", "archive", "blame", "branch", "bundle", "cat-file", "checkout", "cherry-pick", "clean", "clone", "commit", "config", "describe", "diff",
  "fetch", "for-each-ref", "gc", "help", "init", "lfs", "log", "ls-files", "ls-remote", "ls-tree", "merge", "merge-base", "mv", "name-rev", "notes", "pull", "push", "rebase",
  "reflog", "remote", "repack", "reset", "restore", "rev-list", "rev-parse", "rm", "shortlog", "show", "sparse-checkout", "stash", "status", "submodule", "switch",
  "symbolic-ref", "tag", "update-index", "update-ref", "version", "worktree", "write-tree"]

/-- Whether an option of one letter is there, also in `-re`. -/
private def short (ws : List String) (c : Char) : Bool := ws.any fun a => a.startsWith "-" && !a.startsWith "--" && a.contains c

/-- Whether an option, or the text of a program in the command, makes a program of the lists say yes or no to what it reads, or run something else. -/
def judgesItself : List String → Bool
  | [] => false
  | w :: ws =>
    if w == "find" then ws.any fun a => a.startsWith "-exec" || a.startsWith "-ok"
    else if (w.splitOn "sum").length > 1 then short ws 'c' || ws.contains "--check"
    else if w == "sort" then short ws 'c' || short ws 'C' || ws.any (·.startsWith "--check")
    -- It ends with what its text says, or its text is in a file.
    else if w == "awk" then short ws 'f' || ws.any fun a => (a.splitOn "exit").length > 1
    else if w == "sed" then short ws 'f' || ws.any fun a => a.startsWith "--file" || ["q", "Q"].any fun q => ((a.splitOn q).drop 1).any fun b => (b.toList.dropWhile (· == ' ')).head?.any Char.isDigit
    else if w == "jq" || w == "yq" then short ws 'e' || ws.contains "--exit-status"
    -- These build the project itself.
    else if w == "pip" || w == "pip3" then ws.contains "install" && ws.any fun a => a.startsWith "." || a.startsWith "/"
    else if w == "cargo" || w == "go" then ws.any fun a => a.startsWith "--path" || a == "verify" || a == "-diff"
    else if w == "git" then match gitVerb ws with
      | v :: vs => !idleGit.contains v || vs.contains "--error-unmatch" || v == "submodule" && vs.contains "foreach"
      | [] => false
    else false

/-- Whether the words of a command are on the lists of those that check nothing. -/
def isIdle : List String → Bool
  | [] => true
  | w :: ws => !judgesItself (w :: ws) &&
    (idle.contains w || ["git", "grep", "egrep", "fgrep", "rg", "diff", "cmp"].contains w || ws == ["-V"] || ws == ["--version"] ||
      tools.contains w && (ws.find? (!·.startsWith "-")).elim (ws == ["-v"]) (prepares w))

/-- What says yes or no to a text is not idle. -/
theorem isIdle_quiet {ws : List String} (h : isIdle ws = true) : judgesItself ws = false := by
  cases ws with
  | nil => rfl
  | cons w ws => simp only [isIdle, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1

#guard [["go", "mod", "download"], ["npm", "ci"], ["node", "--version"], ["echo", "go", "test"], ["git", "fetch"], ["grep", "x"], ["go", "version"]].all isIdle
#guard [["go", "test", "./..."], ["make"], ["shellcheck", "a.sh"], ["find", ".", "-exec", "x"], ["source", "gone.sh"], ["./made/here"], ["docker", "run"], ["make", "ci"], ["just", "install"],
  ["./a", "x", "--version"], ["pip", "install", "-e", "."], ["go", "mod", "verify"], ["git", "apply", "--check", "a"], ["git", "-C", "a", "fsck"]].all (!isIdle ·)
#guard ["sha256sum -c sums", "sha256sum --check", "sort -uc a", "sort -C a", "awk '/sorry/{exit 1}' a", "awk -f a.awk b", "sed -n '/sorry/q1' a", "sed '/x/{Q 3}' a", "jq -re .a b", "yq --exit-status .a b"].all
  fun t => (shell t).any (judgesItself ·.words)
#guard ["sha256sum a", "sort -u a", "awk '{ print $1 }' a", "sed -i 's/a/b/' c", "sed '1q' a", "jq -r .a b", "git -C a fetch", "git -c x=y log -1"].all fun t => (shell t).all (isIdle ·.words)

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
  /-- The variables that each line sets to what a command prints. -/
  sets : List (Nat × String) := []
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

/-- What says yes or no to a text. After a `case` only the text of the script says what happens. -/
def judges : List String := ["test", "[", "[[", "case", "grep", "egrep", "fgrep", "rg", "diff", "cmp"]

/-- Programs that pass on what is in a file, or say something of it. -/
private def readers : List String := ["cat", "tac", "nl", "head", "tail", "sort", "uniq", "wc", "cut", "tr", "sed", "awk", "jq", "yq", "paste", "base64", "sha256sum", "shasum", "md5sum", "stat",
  "grep", "egrep", "fgrep", "rg", "diff", "cmp"]

/-- Whether a command prints something of the files of the repository, so that who judges it judges them. -/
def tells (there : String → Bool) (words : List String) : Bool :=
  match started words with
  | "git" :: ws => (gitVerb ws).head?.any ["diff", "status", "ls-files", "ls-tree", "show", "cat-file", "blame", "grep", "diff-index", "diff-files", "diff-tree"].contains
  | "gh" :: "pr" :: v :: _ => v == "diff"
  | w :: ws =>
    if w == "ls" || w == "find" then (args ws).isEmpty || (args ws).head?.any (ofRepository there)
    else readers.contains w && (args ws).any fun a => there a || a.contains '*'
  | [] => false

#guard ["cat T.lean", "wc -l < T.lean", "git -C a diff --name-only", "ls", "find . -name x", "sort *.txt"].all fun t => (shell t).any (tells (["T.lean", "."].contains ·) ·.words)
#guard ["cat made.txt", "echo T.lean", "git rev-parse HEAD", "git log -1", "ls /tmp", "head -1"].all fun t => (shell t).all (!tells (["T.lean", "."].contains ·) ·.words)

/-- Whether a word reads one of these variables: `$a`, `${a}`, `${#a[@]}`. -/
def readsOf (vars : List String) (w : String) : Bool :=
  ((w.splitOn "$").drop 1).any fun p => vars.contains ((p.dropWhile fun (c : Char) => c == '{' || c == '#' || c == '!').takeWhile fun (c : Char) => c.isAlphanum || c == '_').copy

#guard readsOf ["ab"] "x${#ab[@]}" && readsOf ["ab"] "$ab" && !readsOf ["ab"] "$abc" && !readsOf ["ab"] "ab"

/-- The lines on which a text comes from the repository, or from a program of the project, and the variables that hold one. `sets` are the variables that each
line sets. `echo "$a" | wc -l` passes on what `a` holds, so this is done again until nothing new comes. -/
def heard (sets : List (Nat × String)) (cs : List ShellCommand) (from_ : List Nat) : List Nat × List String :=
  go sets.length (from_, [])
where
  go : Nat → List Nat × List String → List Nat × List String
    | 0, s => s
    | n + 1, (lines, vars) =>
      let new := (sets.filter fun (l, v) => lines.contains l && !vars.contains v).map (·.2)
      let vars := vars ++ new.eraseDups
      let more := (cs.filter fun c => !lines.contains c.line && !(started c.words).head?.any judges.contains && c.words.any (readsOf vars)).map (·.line)
      if new.isEmpty then (lines, vars) else go n (lines ++ more.eraseDups, vars)

/-- The variables that a script sets to what a command prints, with their lines: `a=$(b)` and `read a < <(b)`. -/
def setsOf (text : String) (cs : List ShellCommand) : List (Nat × String) :=
  ((text.splitOn "\n").zipIdx 1).flatMap (fun (l, n) => (l.splitOn " ").filterMap fun w => match w.trimAscii.copy.splitOn "=" with
    | v :: r :: _ => if ["$(", "\"$(", "`", "\"`", "($("].any (r.startsWith ·) && v != "" && v.all fun (c : Char) => c.isAlphanum || c == '_' || c == '+' then some (n, (v.takeWhile (· != '+')).copy) else none
    | _ => none) ++
  cs.flatMap fun c => match c.words with
    | w :: ws => if ["read", "mapfile", "readarray"].contains w then (args ws).map (c.line, ·) else []
    | [] => []

/-- Whether a command judges what a program of the project printed, or what is in the files, as in `test "$(lake exe m)" = 1` and
`cat A.lean | grep sorry`. That the program ends with 0 is less than that. `from_` is what `heard` found. -/
def judged (from_ : List Nat × List String) (c : ShellCommand) (a : Kind) : Kind :=
  if (started c.words).head?.any judges.contains && (from_.1.contains c.line || c.words.any (readsOf from_.2)) then (match a with | .idle => .other | a => a) else a

/-- The commands with their kinds: those that are understood, and those that are not. -/
def sortOut (k : Known) (cs : List ShellCommand) : List (ShellCommand × Kind) × List (ShellCommand × Kind) :=
  let kinds := cs.map fun c => (c, kindOf k 3 c.words)
  let from_ := heard k.sets cs (kinds.filterMap fun (c, a) => match a with
    | .lake | .script _ => some c.line
    | _ => if tells k.there c.words then some c.line else none)
  (kinds.map fun (c, a) => (c, judged from_ c a)).partition (·.2.known)

/-- **No command is dropped.** Each one is understood, or it is in the list of those that are not. -/
theorem sortOut_all (k : Known) {cs : List ShellCommand} {c : ShellCommand} (h : c ∈ cs) :
    (∃ a, (c, a) ∈ (sortOut k cs).1) ∨ ∃ a, (c, a) ∈ (sortOut k cs).2 := by
  simp only [sortOut, List.partition_eq_filter_filter]
  generalize heard k.sets cs _ = from_
  have hm : (c, judged from_ c (kindOf k 3 c.words)) ∈ (cs.map fun c => (c, kindOf k 3 c.words)).map fun (c, a) => (c, judged from_ c a) :=
    List.mem_map.2 ⟨_, List.mem_map.2 ⟨c, h, rfl⟩, rfl⟩
  cases hk : (judged from_ c (kindOf k 3 c.words)).known with
  | true => exact .inl ⟨_, List.mem_filter.2 ⟨hm, hk⟩⟩
  | false => exact .inr ⟨_, List.mem_filter.2 ⟨hm, by simp [hk]⟩⟩

/-- **A judge that hears from the repository is never idle.** -/
theorem judged_heard {from_ : List Nat × List String} {c : ShellCommand} {a : Kind} (hj : (started c.words).head?.any judges.contains = true)
    (hh : c.line ∈ from_.1 ∨ ∃ w ∈ c.words, readsOf from_.2 w = true) : judged from_ c a ≠ .idle := by
  have hf : (from_.1.contains c.line || c.words.any (readsOf from_.2)) = true := by
    rcases hh with h | ⟨w, hw, hr⟩
    · simp [h]
    · simp only [Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨w, hw, hr⟩
  unfold judged
  rw [hj, hf]
  cases a <;> simp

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
private def named (t : String) : List String :=
  let cs := withTexts 3 (shell t)
  (sortOut { k with there := ["T.lean", "a.txt", "."].contains, sets := setsOf t cs } cs).2.map (·.1.words.headD "")
#guard ["elan run v4.1.0 lean T.lean", "trap 'lean T.lean' EXIT", "sha256sum -c a.txt", "awk '/sorry/{exit 1}' T.lean", "cat T.lean | grep sorry", "test -z \"$(git diff --name-only)\"",
  "n=$(git diff --name-only)\n[ -z \"$n\" ]", "a=$(cat T.lean)\nb=$(echo \"$a\" | wc -l)\n[[ $b == 1 ]]", "out=$(lake build)\ntest \"$out\"", "read a < <(ls)\ntest $a", "grep x < T.lean",
  "[ $(wc -l < a.txt) = 1 ]"].map named == [["elan"], ["lean"], ["sha256sum"], ["awk"], ["grep"], ["test"], ["["], ["[["], ["test"], ["test"], ["grep"], ["["]]
#guard ["test \"$CI\" = 1", "cat made.txt | grep x", "n=$(git rev-parse HEAD)\n[ \"$n\" = 1 ]", "trap - EXIT", "cat T.lean > b", "a=$(cat T.lean)\necho $a", "elan show"].all (named · == [])
#guard ["echo m | xargs lake build"].map (fun t => (shell t).map (kindOf k 3 ·.words)) == [[.idle, .unread "xargs lake build"]]
#guard ["lake test", "lake samply m", "lake env x", "/opt/lake lint"].map (fun t => (shell t).map (kindOf k 3 ·.words)) ==
  [[.unread "lake test"], [.unread "lake samply m"], [.other], [.unread "/opt/lake lint"]]

end Cli
