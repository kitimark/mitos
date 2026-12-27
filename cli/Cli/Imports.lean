module

public import Lean.Data.Json
public import Cli.Lake

public section

/-!
# Which file imports which

Lean reads each header (`lean --deps-json`), so no pattern has to guess what an import looks like. It needs
no build.
-/

set_option autoImplicit false

namespace Cli

structure Header where
  file : String
  imports : List String := []
  bad : Option String := none
  deriving Inhabited

def ofReply (file : String) (j : Lean.Json) : Header :=
  let errors := ((j.getObjValAs? (Array String) "errors").toOption.getD #[]).toList
  match errors with
  | e :: _ => { file, bad := some ((e.splitOn "\n").headD "") }
  | [] =>
    let xs := (do (← j.getObjVal? "result").getObjValAs? (Array Lean.Json) "imports" : Except String _)
    match xs with
    | .error e => { file, bad := some e }
    | .ok xs => { file, imports := xs.toList.filterMap fun x => (x.getObjValAs? String "module").toOption.map plain }

def readHeaders (root : String) (files : List String) : IO (List Header) := do
  let rec go : Nat → List String → IO (List Header)
    | 0, _ | _, [] => return []
    | n + 1, fs => do
      let now := fs.take 2000
      let out ← sh "lean" (#["--deps-json"] ++ now.toArray) root
      let rs ← IO.ofExcept (do (← Lean.Json.parse out).getObjValAs? (Array Lean.Json) "imports")
      if rs.size != now.length then throw (.userError "lean --deps-json did not answer for every file")
      return now.zipWith ofReply rs.toList ++ (← go n (fs.drop 2000))
  go files.length files

/-- The package whose folder holds a file. -/
def owner? (ps : List Package) (file : String) : Option Package :=
  (ps.filter fun p => below p.dir file).foldl (init := none) fun best p =>
    match best with
    | some b => if b.dir.length < p.dir.length then some p else best
    | none => some p

def sources (ps : List Package) : List String := (ps.flatMap fun p => p.targets.map (·.src)).eraseDups

/-- The files of this repository that an import can mean. The packages that the file's own package can see
come first. A file that is compiled in a place of its own, such as a test case, can name any other one. If
several files fit, all are kept. None means that the module comes from outside. -/
def resolver (ps : List Package) (has : FileSet) : String → String → List String :=
  let near := ps.map fun p => (p.dir, sources (closure ps p.dir))
  let all := sources ps
  fun file mod =>
    let look (srcs : List String) := (srcs.map (moduleFile · mod)).eraseDups.filter has.contains
    match look ((near.lookup ((owner? ps file).map (·.dir) |>.getD "")).getD []) with
    | [] => look all
    | fs => fs

end Cli
