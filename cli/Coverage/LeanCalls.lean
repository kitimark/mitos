module

public import Coverage.Run

public section

/-!
# What the compiler of Lean says about who runs whom

The compiled code of a project has each call as the machine runs it. So each call from one declaration to another has to be in an answer of `mitos`. The program
below reads the files of the compiler and shares no code with the reader of `mitos`. It is built with the Lean of the project, since another Lean cannot read them.
-/

namespace Coverage
open Lean (Json)
open System (FilePath)

/-- It prints `<caller>` tab `<callee>` for each call between two declarations that a source writes.

What Lean makes for itself has to be read with care. `f._closed_1`, `f._lam_0` and specialised code such as `List.map._at_.f.spec_0` are no declarations, and
`f.match_1` is one that others share. So a call of one of these is followed to what is in it, and is no call of `f`. -/
def leanCallsText : String := "import Lean
open Lean IR

unsafe def entriesU {α β σ : Type} (ext : PersistentEnvExtension α β σ) (m : ModuleData) : Array α :=
  match m.entries.find? (·.1 == ext.name) with | some (_, xs) => unsafeCast xs | none => #[]
@[implemented_by entriesU] opaque entriesOf {α β σ : Type} (ext : PersistentEnvExtension α β σ) (m : ModuleData) : Array α

partial def calls (b : FnBody) (s : Array Name) : Array Name :=
  match b with
  | .vdecl _ _ (.fap c ..) b | .vdecl _ _ (.pap c ..) b => calls b (s.push c)
  | .jdecl _ _ v b => calls b (calls v s)
  | .case _ _ _ alts => alts.foldl (fun s a => calls a.body s) s
  | .vdecl _ _ _ b | .set _ _ _ b | .setTag _ _ b | .uset _ _ _ b | .sset _ _ _ _ _ b | .inc _ _ _ _ b | .dec _ _ _ _ b | .del _ b => calls b s
  | .ret _ | .jmp .. | .unreachable => s

def plain (n : Name) : Name := (privateToUserName? n).getD n
def isShared : Name → Bool
  | .str p s => s.startsWith \"match_\" || s.startsWith \"_\" || isShared p
  | .num p _ => isShared p
  | .anonymous => false

def main (bases : List String) : IO Unit := do
  let read (fs : List String) : IO (Option ModuleData) := do
    let fs ← (fs.map System.FilePath.mk).filterM (·.pathExists)
    if fs.isEmpty then return none
    return (← readModuleDataParts fs.toArray).back?.map (·.1)
  let mut places : Std.HashMap Name DeclarationRange := {}
  let mut code : Std.HashMap Name (Array Name) := {}
  let mut externs : List (Name × String) := []
  let mut exports : Std.HashMap String Name := {}
  let mut names : NameSet := {}
  let mut twice : NameSet := {}
  for b in bases do
    let some o ← read [b ++ \".olean\", b ++ \".olean.server\", b ++ \".olean.private\"] | throw (.userError s!\"{b} is not built\")
    let declRanges : MapDeclarationExtension DeclarationRanges := declRangeExt
    for (n, r) in entriesOf (α := Name × DeclarationRanges) declRanges.toPersistentEnvExtension o do
      -- A private name can look like another one, and then nobody can ask about one of them.
      if names.contains (plain n) then twice := twice.insert (plain n)
      names := names.insert (plain n)
      places := places.insert n r.range
    -- Code of a file with `module` is in files of its own.
    for d in entriesOf declMapExt ((← read [b ++ \".ir.sig\", b ++ \".ir\"]).getD o) do match d with
      | .fdecl f _ _ x _ => code := code.insert f (calls x #[])
      | .extern f _ _ e => if let some (.standard _ c) := getExternEntryFor e `c then externs := (f, c) :: externs
    for (f, c) in entriesOf exportAttr.ext o do exports := exports.insert (toString c) f
  -- Here two functions meet by a name in C.
  for (f, c) in externs do if let some g := exports[c]? then code := code.insert f #[g]
  -- What Lean makes for a type has the place of the type.
  let made (n : Name) : Bool := match places[n]?, places[n.getPrefix]? with | some a, some b => a.pos == b.pos && a.endPos == b.endPos | _, _ => false
  let rec owner (n : Name) : Option Name := if places.contains n && !made n then some n else match n with | .str p _ | .num p _ => owner p | .anonymous => none
  for (f, cs) in code.toList do
    let some from_ := owner f | continue
    if isShared f && f != from_ && !(f.getPrefix == from_ && f.getString! == \"_unsafe_rec\") || twice.contains (plain from_) then continue
    let mut seen : NameSet := {}
    let mut out : NameSet := {}
    let mut todo := cs.toList
    while !todo.isEmpty do
      let c :: rest := todo | break
      todo := rest
      if seen.contains c then continue
      seen := seen.insert c
      match isShared c, code[c]? with
      | true, some more => todo := more.toList ++ todo
      | _, _ => if let some t := owner c then unless t == from_ || twice.contains (plain t) do out := out.insert t
    for t in out do IO.println s!\"{plain from_}\\t{plain t}\"
"

/-- What came of one call. `asked` is none if `mitos` gave no answer about the caller, such as for a name that two things have. -/
structure Compared where
  calls : Nat
  reached : Nat
  open_ : Nat
  lost : List (String × String)
  noAnswer : List String

/-- The calls of one caller, against the names that `mitos` lists for it. A name can have its file in front. -/
def compareCalls (caller : String) (callees : List String) (answer : Option (List String × Bool)) : Compared := match answer with
  | none => ⟨0, 0, 0, [], [caller]⟩
  | some (listed, complete) =>
    let (there, rest) := callees.partition fun c => listed.any fun l => l == c || l.endsWith s!"/{c}"
    ⟨callees.length, there.length, if complete then 0 else rest.length, if complete then rest.map (caller, ·) else [], []⟩

def Compared.add (a b : Compared) : Compared := ⟨a.calls + b.calls, a.reached + b.reached, a.open_ + b.open_, a.lost ++ b.lost, a.noAnswer ++ b.noAnswer⟩

/-- **No call goes away in silence**: each one is reached, open or lost. -/
theorem compareCalls_all (caller : String) (callees : List String) (listed : List String) (complete : Bool) :
    let c := compareCalls caller callees (some (listed, complete)); c.calls = callees.length ∧ c.reached + c.open_ + c.lost.length = c.calls := by
  have (p : String → Bool) : (callees.filter p).length + (callees.filter (not ∘ p)).length = callees.length := by
    induction callees with
    | nil => rfl
    | cons x xs ih => cases h : p x <;> simp [h] <;> omega
  simp only [compareCalls, List.partition_eq_filter_filter, true_and]
  have := this fun c => listed.any fun l => l == c || l.endsWith s!"/{c}"
  cases complete <;> simpa using this

/-- `n` of these, taken evenly. -/
def evenly {α : Type} (n : Nat) (xs : Array α) : List α := if xs.size ≤ n then xs.toList else (List.range n).filterMap fun i => xs[i * xs.size / n]?

/-- Ask `mitos` about `count` callers of the project in `dir`, taken evenly. -/
def leanCalls (mitos : String) (dir : FilePath) (count : Nat) : IO Compared := IO.FS.withTempDir fun tmp => do
  let must (seconds : Nat) (at_ : FilePath) (cmd : String) (args : Array String) : IO String := do
    let r ← callIn seconds tmp at_ cmd args
    if r.code != some 0 then throw (.userError s!"{" ".intercalate (cmd :: (args.toList.take 4))}: {r.why}")
    return r.out
  -- Old compiled files say something about another text.
  discard <| must 300 dir "lake" #["build", "--no-build"]
  let lib := dir / ".lake" / "build" / "lib" / "lean"
  let bases := (Cli.lines (← must 60 dir "find" #[(← IO.FS.realPath lib).toString, "-name", "*.olean"])).map fun f => (f.dropEnd 6).copy
  IO.FS.writeFile (tmp / "Calls.lean") leanCallsText
  -- The Lean of the project is the one that its folder asks for.
  discard <| must 300 dir "lean" #[s!"--root={tmp}", "-c", (tmp / "Calls.c").toString, (tmp / "Calls.lean").toString]
  discard <| must 300 dir "leanc" #["-O1", "-o", (tmp / "calls").toString, (tmp / "Calls.c").toString]
  let pairs := (Cli.lines (← must 600 dir (tmp / "calls").toString bases.toArray)).filterMap fun l => match l.splitOn "\t" with | [a, b] => some (a, b) | _ => none
  if pairs.isEmpty then throw (.userError "the compiled code has no call between two declarations, so there is nothing to compare")
  let byCaller := pairs.foldl (init := (∅ : Std.HashMap String (List String))) fun m (a, b) => m.insert a (b :: m.getD a [])
  let callers := evenly count (byCaller.toArray.qsort (·.1 < ·.1))
  let one (caller : String) (callees : List String) : IO Compared := IO.FS.withTempDir fun own => do
    let r ← callIn 600 own dir mitos #["ask", caller, "--use", "lean", "--json"]
    let answer : Except String (List String × Bool) := do
      unless r.code == some 0 || r.code == some 3 do throw ""
      let j ← Json.parse r.out
      return ((← (← j.getObjValAs? (Array Json) "reached").mapM (·.getObjValAs? String "name")).toList, ← j.getObjValAs? Bool "complete")
    return compareCalls caller callees.eraseDups answer.toOption
  -- The first question reads the project, and the others take what it kept.
  let act := fun (x : String × List String) => one x.1 x.2
  let all := ((← (callers.take 1).mapM act) ++ (← pool 4 (callers.drop 1) act)).foldl .add ⟨0, 0, 0, [], []⟩
  if all.calls == 0 then throw (.userError s!"mitos gave no answer about any of {Cli.many callers.length "caller"}")
  return all

end Coverage
