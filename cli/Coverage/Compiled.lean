module

public import Cli.Reader
public import Cli.Tree
public import Coverage.CompiledLean
public import Mitos.Answer
public import Cli.Registered.DeriveProofs

public section

/-!
# The direct calls of the compiled code, against the links of a reader

A compiler writes down each direct call, and nobody at Mitos wrote the compiler. A call that a reader has no way for is a link that it lacks. It says nothing
about links that a reader has too many: a branch that a constant closes has to be edited too, and no compiled file has it.
-/

namespace Coverage.Compiled
open Mitos

/-- A caller and what it calls, in names of the reader. -/
abbrev Call := String × String

/-! ### What counts as a way -/

/-- A way of at most `n` steps. -/
inductive Way (next : String → List String) : Nat → String → String → Prop
  | here {n a} : Way next n a a
  | step {n a b c} : b ∈ next a → Way next n b c → Way next (n + 1) a c

/-- All that is at most `n` steps away. -/
def near (next : String → List String) : Nat → String → List String
  | 0, a => [a]
  | n + 1, a => a :: (next a).flatMap (near next n)

theorem mem_near {next : String → List String} {n : Nat} {a c : String} : c ∈ near next n a ↔ Way next n a c := by
  induction n generalizing a with
  | zero => simp only [near, List.mem_singleton]; exact ⟨fun h => h ▸ .here, fun h => by cases h; rfl⟩
  | succ n ih =>
    simp only [near, List.mem_cons, List.mem_flatMap, ih]
    constructor
    · rintro (rfl | ⟨b, hb, w⟩)
      · exact .here
      · exact .step hb w
    · intro h
      cases h with
      | here => exact .inl rfl
      | step hb w => exact .inr ⟨_, hb, w⟩

/-- How the caller comes to what it calls: it uses it, or it uses something that can be it, as the method of an interface that the compiler saw through. A
name of a generic interface has one step more. -/
def leads (uses canBe : String → List String) (c : Call) : Bool := (uses c.1).any fun z => (near canBe 3 z).contains c.2

/-- The calls that the reader has no way for. -/
def lacking (uses canBe : String → List String) (cs : List Call) : List Call := cs.filter (!leads uses canBe ·)

/-- **A call is listed exactly if the compiler has it, and nothing that the caller uses can be what it calls.** -/
theorem mem_lacking {uses canBe : String → List String} {cs : List Call} {c : Call} :
    c ∈ lacking uses canBe cs ↔ c ∈ cs ∧ ∀ z ∈ uses c.1, ¬ Way canBe 3 z c.2 := by
  simp [lacking, leads, ← mem_near]

/-- All that a way of any length leads to. `fuel` is at least the number of names. -/
def reached (next : String → List String) (fuel : Nat) (a : String) : Std.HashSet String := Registered.derive (fun x => (next x).map (·, [])) fuel [a]

/-- The calls to which no way of any length leads. A compiler that copies small functions into others writes `a` calls `c` where the source has `b` between them. -/
def beyond (next : String → List String) (fuel : Nat) (cs : List Call) : List Call :=
  let from_ := (Std.HashSet.ofList (cs.map (·.1))).toList
  let table := Mitos.Answer.memo (reached next fuel) from_
  cs.filter fun c => !(Mitos.Answer.fromTable (reached next fuel) table c.1).contains c.2

/-- **A call is listed exactly if the compiler has it and no way of links leads there.** -/
theorem mem_beyond {next : String → List String} {fuel : Nat} {cs : List Call} {names : List String}
    (hf : names.length ≤ fuel) (hs : ∀ c ∈ cs, c.1 ∈ names) (hn : ∀ a, ∀ b ∈ next a, b ∈ names) {c : Call} :
    c ∈ beyond next fuel cs ↔ c ∈ cs ∧ ¬ ∃ n, Way next n c.1 c.2 := by
  have append {n a b c} (w : Way next n a b) (h : c ∈ next b) : ∃ n, Way next n a c := by
    induction w with
    | here => exact ⟨1, .step h .here⟩
    | step hb _ ih => obtain ⟨n, w⟩ := ih h; exact ⟨n + 1, .step hb w⟩
  have way {a b : String} : Registered.Derives (fun x => (next x).map (·, [])) [a] b ↔ ∃ n, Way next n a b := by
    constructor
    · intro h
      induction h with
      | start h => cases List.mem_singleton.1 h; exact ⟨0, .here⟩
      | rule _ hr _ ih _ =>
        obtain ⟨z, hz, he⟩ := List.mem_map.1 hr
        cases he
        obtain ⟨_, w⟩ := ih
        exact append w hz
    · rintro ⟨n, w⟩
      suffices ∀ s, Registered.Derives (fun x => (next x).map (·, [])) [s] a → Registered.Derives (fun x => (next x).map (·, [])) [s] b from this a (.start (by simp))
      intro s hs
      induction w with
      | here => exact hs
      | step hb _ ih => exact ih (.rule hs (List.mem_map.2 ⟨_, hb, rfl⟩) (by simp))
  have all (hc : c ∈ cs) : ∀ x, Registered.Derives (fun x => (next x).map (·, [])) [c.1] x → x ∈ names := fun x h => by
    cases h with
    | start h => cases List.mem_singleton.1 h; exact hs c hc
    | rule _ hr _ => obtain ⟨z, hz, he⟩ := List.mem_map.1 hr; cases he; exact hn _ _ hz
  simp only [beyond, List.mem_filter, Mitos.Answer.fromTable_memo, Bool.not_eq_true', ← way]
  refine and_congr_right fun hc => ?_
  rw [← Registered.mem_derive (all hc) hf c.2, ← Std.HashSet.contains_iff_mem]
  simp [reached]

/-! ### Names -/

/-- A function without a name counts as the one around it. The compiler counts them in its own way. -/
def outer (n : String) : String :=
  let own (p : String) := p.startsWith "func" && (p.drop 4).all Char.isDigit && p.length > 4
  ".".intercalate ((n.splitOn ".").filter (!own ·))

#guard outer "a/b.T.Get.func1.func2" == "a/b.T.Get" && outer "a.b.functions" == "a.b.functions" && outer "a.func" == "a.func"

/-- What a compiled file of Go calls a function, as the reader does. `folder` gives the start of the names of a package, and `none` is a package of somebody else. -/
def goName (own : String) (folder : String → Option String) (symbol : String) : Option String := do
  -- `F[go.shape.int]` is `F`, and a type argument can have a path in it.
  let (bare, _) := symbol.toList.foldl (init := (([] : List Char), 0)) fun (out, depth) c =>
    if c == '[' then (out, depth + 1) else if c == ']' then (out, depth - 1) else if depth == 0 then (c :: out, depth) else (out, depth)
  let parts := (String.ofList bare.reverse).splitOn "/"
  let base :: rest := parts.getLast!.splitOn "." | none
  let path := "/".intercalate (parts.dropLast ++ [base])
  let start ← if path == "main" then folder own else folder (path.replace "%2e" ".")
  let made (p : String) := p.isEmpty || p.all Char.isDigit || ["func", "gowrap", "deferwrap", "-range"].any fun s => p.startsWith s && (p.drop s.length).any Char.isDigit
  let rest := (rest.map fun p => (((p.replace "(*" "").replace ")" "").splitOn "-").head!).filter (!made ·)
  if rest.isEmpty then none else some s!"{start}.{".".intercalate rest}"

#guard goName "m/x" (fun p => if p == "m/a" then some "a" else none) "m/a.(*T[go.shape.interface { m/b.F() }]).Get.func1.2" == some "a.T.Get"
#guard goName "m/x" (fun p => if p == "m/x" then some "x" else none) "main.main.gowrap1" == some "x.main"
#guard goName "m/x" (fun _ => none) "fmt.Println" == none && goName "m" (fun _ => some "m") "m.T.Get-fm" == some "m.T.Get"

/-- The calls in what `go tool objdump` prints: `TEXT a.F(SB) a.go`, and after it `… [1:5]R_CALL:a.G`. -/
def goCalls (name : String → Option String) (dump : String) : Std.HashSet Call :=
  ((dump.splitOn "\n").foldl (init := ((∅ : Std.HashSet Call), (none : Option String))) fun (out, at_) l =>
    if l.startsWith "TEXT " then (out, name (((l.drop 5).copy.splitOn "(SB)").head!))
    else match at_, l.splitOn "]R_CALL:" with
      | some f, _ :: ts => (ts.foldl (init := out) fun out t =>
          match name ((t.splitOn "\t").head!.trimAscii.copy) with
          | some g => if f == g then out else out.insert (f, g)
          | none => out, at_)
      | _, _ => (out, at_)).1

#guard (goCalls some "TEXT a.F(SB) a.go\n  a.go:2\t0x1\te800\tCALL 0x6\t[1:5]R_CALL:a.G\t\nTEXT a.G(SB) a.go\n  a.go:3\t0x2\tRET").toList == [("a.F", "a.G")]

/-! ### Go -/

/-- The direct calls between functions of the modules of this checkout. Inlining would take calls away, so it is off. -/
def goCompiled (root : String) (files : List String) : IO (List Call) := do
  let mods := files.filter fun f => (f == "go.mod" || f.endsWith "/go.mod") && !(f.splitOn "/").contains "testdata"
  let mut packages := []
  for m in mods do
    let dir := (System.FilePath.mk root / m).parent.get!.toString
    let out ← try Cli.sh "go" #["list", "-export", "-gcflags=all=-l", "-f", "{{.ImportPath}}\t{{.Dir}}\t{{.Export}}", "./..."] dir
      catch e => IO.println s!"NOT COMPARED: {m} does not build: {((((toString e).splitOn "./...: ").getLast!.splitOn "\n").headD "")}"; pure ""
    for l in out.splitOn "\n" do
      if let [path, at_, file] := l.splitOn "\t" then
        let folder := if at_ == root then (path.splitOn "/").getLast! else (at_.drop (root.length + 1)).copy
        packages := (path, folder, file) :: packages
  let start := Std.HashMap.ofList (packages.map fun (p, f, _) => (p, f))
  let sets ← pool 4 (packages.filter (·.2.2 != "")) fun (path, _, file) => do
    return goCalls (goName path (start[·]?)) (← Cli.sh "go" #["tool", "objdump", file] root)
  return (sets.foldl (init := (∅ : Std.HashSet Call)) fun all s => all.insertMany s.toList).toList

/-! ### The command -/

structure Language where
  name : String
  calls : String → List String → IO (List Call)
  /-- What the walk says of these calls: those that the reader lacks, and of these the ones behind a hole. -/
  judge : Cli.Found → List Call → List Call × List Call
  /-- The calls in names of the reader, without those about a name that it does not have. -/
  named : Cli.Found → List Call → List Call

def table (found : Cli.Found) (rels : List String) (name : String → String) : Std.HashMap String (List String) :=
  found.parts.foldl (init := ∅) fun m p => p.links.foldl (init := m) fun m k => if rels.contains k.rel then m.insert (name k.src) (name k.dst :: m.getD (name k.src) []) else m

/-- In Go the compiler copies nothing here, so a call has a link of its own. -/
private def goJudge (found : Cli.Found) (calls : List Call) : List Call × List Call :=
  let (direct, canBe) := (table found ["uses", "takes"] outer, table found ["can-be"] outer)
  -- What the start of a package calls, it calls to make a variable.
  let uses (a : String) := let own := direct.getD a []; if a.endsWith ".init" then own ++ own.flatMap (direct.getD · []) else own
  let lost := lacking uses (canBe.getD · []) calls
  let holes := found.parts.flatMap (·.holes)
  (lost, lost.filter fun (a, b) => holes.any (·.covers found.inside ⟨"uses", a, b, ""⟩))

private def leanRels := ["states", "computes", "proves", "names", "runs", "uses"]

/-- Lean copies small functions into others and keeps no word of it, so any way counts. A call is behind a hole if the caller gets to one that can lead to it. -/
private def leanJudge (found : Cli.Found) (calls : List Call) : List Call × List Call :=
  let next := table found leanRels id
  let fuel := next.fold (fun n _ bs => n + 1 + bs.length) calls.length
  -- Most calls have a link of their own, and then nothing has to be walked.
  let lost := beyond (next.getD · []) fuel (calls.filter fun (a, b) => !(next.getD a []).contains b)
  let holes := found.parts.flatMap (·.holes)
  (lost, lost.filter fun (a, b) =>
    let near := (reached (next.getD · []) fuel a).toList
    holes.any fun h => h.dst.has found.inside b && near.any (h.src.has found.inside))

def languages : List Language := [
  { name := "go", calls := goCompiled, judge := goJudge
    named := fun found calls =>
      let known := found.names.foldl (init := (∅ : Std.HashSet String)) fun s (_, n) => s.insert (outer n)
      calls.filter fun (a, b) => known.contains a && known.contains b },
  { name := "lean", calls := leanCompiled, judge := leanJudge
    named := fun found calls =>
      let names := leanNames (found.names.map (·.2)).eraseDups
      calls.filterMap fun (a, b) => return (← names[a]?, ← names[b]?) }]

/-- What one reader finds in a checkout, as `mitos ask` takes it. -/
def foundBy (r : Cli.Reader) (root : String) (files : List String) : IO Cli.Found := do
  unless r.core do return ← r.read root files []
  let some (_, found) := (← Cli.readCore [r] root files [] (direct := false) (names := false)).head? | throw (.userError s!"the reader {r.name} gave nothing")
  return found

def compare (language checkout : String) : IO UInt32 := do
  let root := (← IO.FS.realPath checkout).toString
  let some l := languages.find? (·.name == language) | throw (.userError s!"there is no such check for {language}. There is one for {", ".intercalate (languages.map (·.name))}")
  let some r := Cli.readers.find? (·.name == language) | throw (.userError s!"no reader is named {language}")
  let files ← Cli.files root
  let found ← foundBy r root files
  if let some why := found.failed then throw (.userError s!"the reader failed: {why}")
  let all ← l.calls root files
  let calls := l.named found all
  if calls.isEmpty then throw (.userError "the compiled code has no call between two functions that the reader knows, so nothing was compared")
  let (lost, told) := l.judge found calls
  if all.length > calls.length then IO.println s!"{Cli.many (all.length - calls.length) "call"} left out, because the reader has no such name or more than one."
  let silent := lost.filter (!told.contains ·)
  IO.println s!"{Cli.many calls.length "direct call"} in compiled code, {lost.length} of them the reader lacks, {told.length} of these behind a hole that it names."
  for l in ((silent.map fun (a, b) => s!"  {a} --to {b}").mergeSort).take 40 do IO.println l
  if silent.length > 40 then IO.println s!"  and {silent.length - 40} more"
  return if silent.isEmpty then 0 else 1

end Coverage.Compiled
