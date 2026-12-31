module

public import Cli.Shell
meta import Cli.Shell

public section

/-!
# How strict a command builds

A build is left out only next to one that is as strict. A script says nothing about that, so it counts as a plain build.
-/

namespace Cli

/-- `lake build` and nothing else. Such a check finds nothing that another one does not find, if that one builds the same as strictly. -/
def onlyBuilds (run : String) : Bool :=
  -- The words as they are written, too: the shell reads past `!`, `time` or a variable in front.
  run.startsWith "lake " && !run.contains '`' && match shellAll run with
    | ([c], []) => match c.words with
      | "lake" :: "build" :: _ | "lake" :: "--dir" :: _ :: "build" :: _ => true
      | _ => false
    | _ => false

#guard onlyBuilds "lake --dir core build --wfail"
#guard !onlyBuilds "lake build && lake test"
#guard !onlyBuilds "lake build A; ./t.sh" && !onlyBuilds "lake build A\n./t.sh" && !onlyBuilds "lake build A&&./t.sh" && !onlyBuilds "lake build $(./t.sh)"

/-- Whether a command that ends with 0 shows that each part of it did. That holds for `a && b`. After `;`, `|`, `||`, `&` or in
`$( )` a part can fail and nobody sees it. A sign in quotes counts too: then a check runs that could have been left out. -/
def allPass (run : String) : Bool :=
  let rest := run.replace "&&" " "
  !rest.toList.any (";|&\n`".toList.contains ·) && (rest.splitOn "$(").length == 1 && !(rest.splitOn " ").contains "!"

#guard allPass "cd a && lake build --wfail" && allPass "./build.sh -x"
#guard !allPass "lake build || true" && !allPass "lake build | cat" && !allPass "lake build; true" && !allPass "lake build\ntrue" && !allPass "! lake build"

/-- How strict a check builds, as far as its command says it. A script says nothing, so it counts as a plain build. -/
structure Strict where
  /-- What fails it: 0 is an error, 1 also a warning, 2 also an info, 3 also a trace. -/
  fails : Nat := 0
  /-- `-K` and `-R`, which change what is built. -/
  config : List String := []
  /-- Whether all of its options are known here, and its pass shows that the build passed. A facet, as in `Lib:docs`, is another
  build of the same files. -/
  known : Bool := true
  deriving BEq, Repr

private def levels : List (String × Nat) := [("error", 0), ("warning", 1), ("warn", 1), ("info", 2), ("information", 2), ("trace", 3)]

/-- From the words of one `lake` command. Of two levels Lake takes the last. -/
private def Strict.ofWords (s : Strict) : List String → Strict
  | [] | "--" :: _ => s
  -- Nothing after the name of a program is for Lake.
  | "exe" :: w :: _ | "exec" :: w :: _ => if w.startsWith "-" then { s with known := false } else s
  | "--fail-level" :: l :: ws => level l ws
  | "--log-level" :: _ :: ws | "--dir" :: _ :: ws | "-d" :: _ :: ws => s.ofWords ws
  | "-K" :: o :: ws => { s with config := s.config ++ ["-K" ++ o] }.ofWords ws
  | w :: ws =>
    -- These build nothing, or other modules than the targets of the package.
    if ["lint", "check-lint", "check-test", "check-build", "comparator", "query", "shake", "lean", "env", "run", "script"].contains w then { s with known := false }
    else if w == "--wfail" then level "warning" ws else if w == "--iofail" then level "info" ws
    else if w.startsWith "--fail-level=" then level (w.drop 13).copy ws
    else if ["-q", "--quiet", "-v", "--verbose", "--ansi", "--no-ansi"].contains w || w.startsWith "--log-level=" || w.startsWith "--dir=" then s.ofWords ws
    else if w == "-R" || w == "--reconfigure" then { s with config := s.config ++ ["-R"] }.ofWords ws
    else if w.startsWith "-K" && w != "-K" then { s with config := s.config ++ [w] }.ofWords ws
    else if w.startsWith "-" || w.contains ':' || w.contains '$' then { s with known := false }
    else s.ofWords ws
where
  level (l : String) (ws : List String) : Strict := match levels.lookup l with
    | some n => { s with fails := n }.ofWords ws
    | none => { s with known := false }

/-- Of several `lake` commands the weakest counts, since any of them can be the one that builds. -/
def strictOf (run : String) : Strict :=
  if !allPass run then { known := false } else
  match (shell run).filterMap fun c => match c.words.dropWhile (· != "lake") with
    | _ :: ws => some (({} : Strict).ofWords ws)
    | [] => none
  with
  | [] => {}
  | s :: ss => ss.foldl (init := s) fun a b => ⟨min a.fails b.fails, a.config, a.known && b.known && a.config == b.config⟩

/-- Whether a pass of `a` says all that a pass of `b` says, if it builds the same. -/
def Strict.covers (a b : Strict) : Bool := a.known && b.known && b.fails ≤ a.fails && a.config == b.config

#guard (strictOf "lake build --wfail").covers (strictOf "lake build -q --log-level=info A")
#guard !(strictOf "lake build A B").covers (strictOf "lake build --wfail")
#guard !(strictOf "lake build --wfail").covers (strictOf "lake build --iofail")
#guard (strictOf "lake build --iofail").covers (strictOf "lake --dir a build --fail-level warning")
#guard !(strictOf "lake build --wfail --fail-level=error").covers (strictOf "lake build --wfail")
#guard !(strictOf "lake -Kenv=dev build").covers (strictOf "lake build") && !(strictOf "lake build").covers (strictOf "lake -K env=dev build")
#guard (strictOf "lake build -R -K env=dev --wfail").covers (strictOf "lake build -R -Kenv=dev")
#guard !(strictOf "lake build --new").covers (strictOf "lake build") && !(strictOf "lake build").covers (strictOf "lake build --new")
#guard !(strictOf "lake build").covers (strictOf "lake build A:docs") && !(strictOf "lake build A:deps").covers (strictOf "lake build A")
#guard !(strictOf "lake build --wfail && lake test").covers (strictOf "lake build --wfail")
#guard !(strictOf "timeout 9 lake -Kenv=dev build").covers (strictOf "lake build")
#guard !(strictOf "lake lint").covers (strictOf "lake build") && !(strictOf "lake --dir a check-test").covers (strictOf "lake --dir a build t")
#guard !(strictOf "lake build --wfail || true").covers (strictOf "lake build") && !(strictOf "./build.sh | cat").covers (strictOf "lake build")
#guard ["lake query A", "lake lean A.lean", "lake env lean A.lean", "lake shake", "lake run t"].all fun r => !(strictOf r).covers (strictOf "lake build")
#guard strictOf "lake exec a --wfail" == {} && strictOf "lake exe a --wfail" == {} && strictOf "lake test -- --wfail" == {} && strictOf "./build.sh --wfail" == {}

end Cli
