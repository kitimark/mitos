module

public import Coverage.Project

public section

/-!
# The compiler as judge of our list of forms

A form that nobody thought of has no case, and then nothing says so. So a small program for each language, in `eval/coverage/forms/`, asks the compiler which
forms it knows. `eval/coverage/forms/<language>.tsv` has a row for each: the case that has it, or why no code follows from it, or `-` for "no case yet". A
form without a row is an error, so a new version of a compiler shows what is new in it.
-/

namespace Coverage

/-- What we know of a form. -/
inductive Stand where
  | case (name : String)
  /-- No code follows from it, and why. -/
  | nothing (why : String)
  | open_
  deriving DecidableEq, Repr

/-- What the compiler knows: a form, and the cases that have it, if a program can look for it. -/
structure Known where
  form : String
  within : Option (List String)
  deriving DecidableEq, Repr

private def linesOf {α : Type} (text : String) (read : List String → Option (String × α)) : Except String (List (String × α)) :=
  ((text.splitOn "\n").zipIdx 1).foldlM (init := []) fun rows (line, n) => do
    if line == "" || line.startsWith "#" then return rows
    let some row := read (line.splitOn "\t") | throw s!"line {n} cannot be read: {line}"
    if rows.any (·.1 == row.1) then throw s!"line {n}: {row.1} is there twice"
    return rows ++ [row]

/-- `forms/<language>.tsv`. -/
def standsOf (text : String) : Except String (List (String × Stand)) := linesOf text fun
  | [form, "-"] => some (form, .open_)
  | [form, what] => match what.dropPrefix? "none: " with
    | some why => if why.isEmpty then none else some (form, .nothing why.copy)
    | none => if what.contains '/' && !what.contains ' ' then some (form, .case what) else none
  | _ => none

/-- What `list.go`, `list.mjs` and `List.lean` print. -/
def knownOf (text : String) : Except String (List Known) := do
  let rows ← linesOf text fun
    | [form, "yes", cases] => some (form, some ((cases.splitOn " ").filter (· != "")))
    | [form, "no", ""] => some (form, none)
    | _ => none
  if rows.isEmpty then throw "it knows no form"
  return rows.map fun (form, within) => ⟨form, within⟩

/-- A form that the compiler knows and that has no row. -/
def unlisted (known : List Known) (rows : List (String × Stand)) : List String :=
  (known.map (·.form)).filter fun f => !(rows.map (·.1)).contains f

/-- A row that names a case that is not there, or one that does not have the form. -/
def wrongCases (known : List Known) (rows : List (String × Stand)) (cases : List String) : List (String × String) :=
  rows.filterMap fun (form, s) => match s with
    | .case c => if cases.contains c && known.all fun k => k.form != form || (k.within.all (·.contains c)) then none else some (form, c)
    | _ => none

/-- **If nothing is unlisted, each form of the compiler has a row.** It does not say that the reason in the row is true. -/
theorem unlisted_nil {known : List Known} {rows : List (String × Stand)} (h : unlisted known rows = []) {k : Known} (hk : k ∈ known) :
    ∃ s, (k.form, s) ∈ rows := by
  have := List.filter_eq_nil_iff.1 h k.form (List.mem_map.2 ⟨k, hk, rfl⟩)
  simpa using this

/-- **If no case is wrong, each case that a row names is there, and has the form wherever a program could look for it.** -/
theorem wrongCases_nil {known : List Known} {rows : List (String × Stand)} {cases : List String} (h : wrongCases known rows cases = [])
    {form c : String} (hr : (form, Stand.case c) ∈ rows) :
    c ∈ cases ∧ ∀ k ∈ known, k.form = form → ∀ has, k.within = some has → c ∈ has := by
  have := List.filterMap_eq_nil_iff.1 h _ hr
  simp only [ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, List.contains_iff_mem] at this
  refine ⟨this.1, fun k hk he has hw => ?_⟩
  have := (this.2 k hk).resolve_left (· he)
  simpa [hw] using this

#guard (standsOf "# x\na b\t-\nc\tnone: d e\nf\tgo/g\n").toOption == some [("a b", .open_), ("c", .nothing "d e"), ("f", .case "go/g")]
#guard ["a", "a\tb", "a\tnone: ", "a\tgo/b c", "a\t-\na\t-"].all fun t => (standsOf t).toOption.isNone
#guard (knownOf "a\tyes\tgo/b go/c\nd\tno\t\n").toOption == some [⟨"a", some ["go/b", "go/c"]⟩, ⟨"d", none⟩]
#guard ["", "a\tyes", "a\tno\tgo/b"].all fun t => (knownOf t).toOption.isNone

/-! ### Files and programs -/

/-- Who knows the forms of a language: the program, and how to run it with the folders of the cases. -/
structure Lister where
  language : String
  program : String
  run : (program : String) → (folders : List String) → String × Array String

def listers : List Lister := [
  ⟨"go", "list.go", fun p fs => ("go", #["run", p] ++ fs.toArray)⟩,
  ⟨"ts", "list.mjs", fun p fs => ("npm", #["exec", "--yes", "--package=typescript@6.0.3", "--", "node", p] ++ fs.toArray)⟩,
  ⟨"lean", "List.lean", fun p _ => ("lean", #[p])⟩]

def Folder.stands (f : Folder) (language : String) : IO (List (String × Stand)) := do
  let file := f.path / "forms" / s!"{language}.tsv"
  if !(← file.pathExists) then return []
  match standsOf (← IO.FS.readFile file) with
  | .ok rows => return rows
  | .error e => throw (.userError s!"{file}: {e}")

/-- What the compiler of this machine knows. -/
def Folder.known (f : Folder) (l : Lister) : IO (List Known) := IO.FS.withTempDir fun tmp => do
  let root ← IO.FS.realPath f.path
  let folders := (← (root / "cases").readDir).toList.filter fun d => baseOf d.fileName == l.language
  IO.FS.writeFile (tmp / "lean-toolchain") (Lean.toolchain ++ "\n")
  let (cmd, args) := l.run (root / "forms" / l.program).toString ((folders.map (·.path.toString)).mergeSort)
  let ran ← callIn 300 tmp tmp cmd args
  if ran.code != some 0 then throw (.userError s!"{l.program}: {ran.why}")
  match knownOf ran.out with
  | .ok ks => return ks
  | .error e => throw (.userError s!"{l.program}: {e}")

/-- How the forms of each compiler stand by the files alone, as a table, and the names of those that have no case yet. -/
def Folder.formsText (f : Folder) : IO String := do
  let stored ← f.today.load
  let mut lines := [cells ["Compiler", "forms", "right", "a gap", "no code follows", "no case yet"], cells ("---" :: List.replicate 5 "---:")]
  let mut names := []
  for l in listers do
    let rows ← f.stands l.language
    if rows.isEmpty then continue
    let right (s : Stand) : Bool := match s with | .case c => (stored.rows.lookup c).any (·.worst.right) | _ => false
    let isCase (s : Stand) : Bool := match s with | .case _ => true | _ => false
    let isNothing (s : Stand) : Bool := match s with | .nothing _ => true | _ => false
    let n (p : Stand → Bool) := let k := rows.countP (p ·.2); s!"{k} ({percent k rows.length})"
    lines := lines ++ [cells [l.language, toString rows.length, n right, n fun s => isCase s && !right s, n isNothing, n (· == .open_)]]
    let left := (rows.filter (·.2 == .open_)).map (·.1)
    unless left.isEmpty do names := names ++ [s!"- {l.language}: {", ".intercalate left}"]
  if lines.length == 2 then return ""
  return "\n## Forms that the compiler knows\n\n" ++ "\n".intercalate lines ++ "\n\nNo case yet:\n\n" ++ "\n".intercalate names ++ "\n"

/-- Ask the compilers of this machine, and compare. There is a text for each thing that is wrong. -/
def Folder.checkForms (f : Folder) (languages : List String) : IO (List String) := do
  let cases ← f.names []
  let mut wrong := []
  for l in listers do
    unless languages.isEmpty || languages.contains l.language do continue
    let known ← f.known l
    let rows ← f.stands l.language
    wrong := wrong ++ (unlisted known rows).map (fun form => s!"{l.language}: the compiler knows `{form}`, and forms/{l.language}.tsv has no row for it") ++
      (wrongCases known rows cases).map fun (form, c) => s!"{l.language}: `{form}` names the case {c}, and {if cases.contains c then "that does not have it" else "there is none"}"
  return wrong

end Coverage
