import Cli.Facts

/-! `globMatch`, `closure` and `buildOf` without `partial`. -/

namespace Cli.Total

/-- `*` in one part of a path. -/
def globName : List Char → List Char → Bool
  | [], [] => true
  | '*' :: ps, [] => globName ps []
  | '*' :: ps, x :: xs => globName ps (x :: xs) || globName ('*' :: ps) xs
  | p :: ps, x :: xs => p == x && globName ps xs
  | _, _ => false
termination_by ps xs => ps.length + xs.length

def globParts : List String → List String → Bool
  | [], [] => true
  | ["**"], _ :: _ => true
  | "**" :: ps, [] => globParts ps []
  | "**" :: ps, x :: xs => globParts ps (x :: xs) || globParts ("**" :: ps) xs
  | p :: ps, x :: xs => globName p.toList x.toList && globParts ps xs
  | _, _ => false
termination_by ps xs => ps.length + xs.length

def globMatch (pattern path : String) : Bool :=
  let pattern := if pattern.endsWith "/" then pattern ++ "**" else pattern
  globParts (pattern.splitOn "/") (path.splitOn "/")

/-! ### What a package can see -/

/-- How many packages are still to come. -/
private def left (ps out : List Package) : Nat := ps.countP fun p => !out.any (·.dir == p.dir)

private theorem left_lt {ps out : List Package} {p : Package} (hp : p ∈ ps) (h : ¬ out.any (·.dir == p.dir) = true) :
    left ps (p :: out) < left ps out := by
  have key : ∀ l : List Package, (left l (p :: out) ≤ left l out) ∧ (p ∈ l → left l (p :: out) < left l out) := by
    intro l
    induction l with
    | nil => simp [left]
    | cons q l ih =>
      have e (o : List Package) : left (q :: l) o = left l o + if (!o.any (·.dir == q.dir)) = true then 1 else 0 := by
        simp only [left, List.countP_cons]
      rw [e, e]
      have a : (!(p :: out).any (·.dir == q.dir)) = true → (!out.any (·.dir == q.dir)) = true := by
        simp only [List.any_cons, Bool.not_eq_true', Bool.or_eq_false_iff]; exact And.right
      refine ⟨by split <;> split <;> simp_all <;> omega, fun hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · have h1 : (!(p :: out).any (·.dir == p.dir)) = false := by simp
        have h2 : (!out.any (·.dir == p.dir)) = true := by simpa using h
        rw [h1, h2]; have := ih.1; simp; omega
      · have := ih.2 hq; split <;> split <;> simp_all <;> omega
  exact (key ps).2 hp

def closureGo (ps : List Package) (todo : List String) (out : List Package) : List Package :=
  match todo with
  | [] => out.reverse
  | d :: ds =>
    if _h : out.any (·.dir == d) then closureGo ps ds out else
    match _hf : ps.find? (·.dir == d) with
    | none => closureGo ps ds out
    | some p => closureGo ps (ds ++ p.deps) (p :: out)
termination_by (left ps out, todo.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.right _ (by simp)
  · refine Prod.Lex.left _ _ (left_lt (List.mem_of_find?_eq_some _hf) ?_)
    have := List.find?_some _hf
    simp only [beq_iff_eq] at this
    rwa [this]

def closure (ps : List Package) (dir : String) : List Package := closureGo ps [dir] []

/-- `d` is `dir`, or something that it requires by path does. -/
inductive Requires (ps : List Package) (dir : String) : String → Prop where
  | here : Requires ps dir dir
  | step {d d' p} : Requires ps dir d → ps.find? (·.dir == d) = some p → d' ∈ p.deps → Requires ps dir d'

/-- The state of the search: what is done is there, and its requirements are there or wait. -/
private structure Good (ps : List Package) (todo : List String) (out : List Package) : Prop where
  deps : ∀ p ∈ out, ∀ d ∈ p.deps, d ∈ todo ∨ (∀ q, ps.find? (·.dir == d) = some q → q ∈ out)
  own : ∀ p ∈ out, ps.find? (·.dir == p.dir) = some p

private theorem closureGo_all (ps : List Package) (todo : List String) (out : List Package) (g : Good ps todo out) :
    (∀ d ∈ todo, ∀ q, ps.find? (·.dir == d) = some q → q ∈ closureGo ps todo out) ∧ (∀ p ∈ out, p ∈ closureGo ps todo out) ∧
      Good ps [] (closureGo ps todo out) := by
  fun_induction closureGo ps todo out with
  | case1 out =>
    exact ⟨by simp, by simp, ⟨fun p hp d hd => by simpa using (g.deps p (by simpa using hp) d hd), fun p hp => g.own p (by simpa using hp)⟩⟩
  | case2 out d ds h ih =>
    obtain ⟨p, hp, he⟩ := List.any_eq_true.1 h
    have he : p.dir = d := by simpa using he
    have now : ∀ q, ps.find? (·.dir == d) = some q → q ∈ out := fun q hq => by
      have := g.own p hp; rw [he, hq] at this; cases this; exact hp
    obtain ⟨h1, h2, h3⟩ := ih ⟨fun p hp x hx => by
      rcases g.deps p hp x hx with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr now
        · exact .inl h
      · exact .inr h, g.own⟩
    refine ⟨fun x hx q hq => ?_, h2, h3⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h2 _ (now q hq)
    · exact h1 x hx q hq
  | case3 out d ds h hf ih =>
    obtain ⟨h1, h2, h3⟩ := ih ⟨fun p hp x hx => by
      rcases g.deps p hp x hx with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr fun q hq => by rw [hf] at hq; cases hq
        · exact .inl h
      · exact .inr h, g.own⟩
    refine ⟨fun x hx q hq => ?_, h2, h3⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [hf] at hq; cases hq
    · exact h1 x hx q hq
  | case4 out d ds h p hf ih =>
    have hd : p.dir = d := by have := List.find?_some hf; simpa using this
    obtain ⟨h1, h2, h3⟩ := ih ⟨fun p' hp x hx => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact .inl (List.mem_append_right _ hx)
      · rcases g.deps p' hp x hx with h | h
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inr fun q hq => by rw [hf] at hq; cases hq; simp
          · exact .inl (List.mem_append_left _ h)
        · exact .inr fun q hq => List.mem_cons_of_mem _ (h q hq), fun p' hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · rw [hd]; exact hf
      · exact g.own p' hp⟩
    refine ⟨fun x hx q hq => ?_, fun p' hp => h2 p' (List.mem_cons_of_mem _ hp), h3⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [hf] at hq; cases hq; exact h2 _ (by simp)
    · exact h1 x (List.mem_append_left _ hx) q hq

/-- **Each package that is required, also through others, is there.** -/
theorem closure_all {ps : List Package} {dir d : String} (h : Requires ps dir d) {p : Package}
    (hp : ps.find? (·.dir == d) = some p) : p ∈ closure ps dir := by
  obtain ⟨h1, -, h3⟩ := closureGo_all ps [dir] [] ⟨by simp, by simp⟩
  induction h generalizing p with
  | here => exact h1 _ (by simp) p hp
  | step _ hq hd ih => exact (h3.deps _ (ih hq) _ hd).resolve_left (by simp) p hp

end Cli.Total

/-! ### One search for all of them, and `buildOf` on top of it -/

namespace Cli.Total

/-- What the starts lead to by `next`, in any number of steps. -/
inductive Leads {α : Type} (next : α → List α) (starts : List α) : α → Prop where
  | here {x} : x ∈ starts → Leads next starts x
  | step {x y} : Leads next starts x → y ∈ next x → Leads next starts y

/-- All that the starts lead to, or `none` if that takes more than `n` steps. The caller makes a hole of `none`. -/
def reachAll {α : Type} [BEq α] (next : α → List α) : Nat → List α → List α → Option (List α)
  | _, [], seen => some seen.reverse
  | 0, _ :: _, _ => none
  | n + 1, x :: todo, seen =>
    if seen.contains x then reachAll next n todo seen else reachAll next n (next x ++ todo) (x :: seen)

private theorem reachAll_closed {α : Type} [BEq α] [LawfulBEq α] {next : α → List α} : ∀ {n : Nat} {todo seen out : List α},
    reachAll next n todo seen = some out → (∀ x ∈ seen, ∀ y ∈ next x, y ∈ seen ∨ y ∈ todo) →
    (∀ x ∈ todo, x ∈ out) ∧ (∀ x ∈ seen, x ∈ out) ∧ ∀ x ∈ out, ∀ y ∈ next x, y ∈ out
  | n, [], seen, out, h, hs => by
    cases n <;> (cases h; simpa using hs)
  | n + 1, x :: todo, seen, out, h, hs => by
    unfold reachAll at h
    split at h
    · next hx =>
      have hx : x ∈ seen := by simpa using hx
      obtain ⟨h1, h2, h3⟩ := reachAll_closed h fun a ha y hy => (hs a ha y hy).elim .inl fun h =>
        (List.mem_cons.1 h).elim (fun e => .inl (e ▸ hx)) .inr
      exact ⟨fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ h2 x hx) (h1 y), h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := reachAll_closed h fun a ha y hy => by
        rcases List.mem_cons.1 ha with rfl | ha
        · exact .inr (List.mem_append_left _ hy)
        · rcases hs a ha y hy with h | h
          · exact .inl (List.mem_cons_of_mem _ h)
          · exact (List.mem_cons.1 h).elim (fun e => .inl (e ▸ List.mem_cons_self)) fun h => .inr (List.mem_append_right _ h)
      exact ⟨fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ h2 x List.mem_cons_self) fun h => h1 y (List.mem_append_right _ h),
        fun y hy => h2 y (List.mem_cons_of_mem _ hy), h3⟩

/-- **Nothing that the starts lead to is left out.** -/
theorem reachAll_all {α : Type} [BEq α] [LawfulBEq α] {next : α → List α} {n : Nat} {starts out : List α}
    (h : reachAll next n starts [] = some out) {x : α} (hx : Leads next starts x) : x ∈ out := by
  obtain ⟨h1, -, h3⟩ := reachAll_closed h (by simp)
  induction hx with
  | here h => exact h1 _ h
  | step _ hy ih => exact h3 _ ih _ hy

/-- A name of a target, with the folder of the package in which it is looked up. -/
abbrev Goal := String × String

/-- What one name says by itself, and the names that it leads to. The cases are those of `buildOf`. -/
def target (ps : List Package) (files : List String) (has : FileSet) (g : Goal) : Build × List Goal :=
  match ps.find? (·.dir == g.1) with
  | none => ({ unknown := [g.2] }, [])
  | some p =>
    let name := g.2
    let to (q : Package) (raw : String) : Goal := (q.dir, plain ((raw.splitOn ":").headD ""))
    if name == "@default" then ({}, p.defaults.map (to p))
    else if name == "@test" then match p.testDriver with
      | some d => ({}, [to p d])
      | none => ({ unknown := ["a test driver"] }, [])
    else if let some (q, t) := (closure ps p.dir).findSome? fun q => (q.targets.find? (·.name == name)).map (q, ·) then
      ({ roots := t.globs.flatMap (globFiles files has t.src) }, t.needs.map (to q))
    else if let some i := p.inputs.find? (·.1 == name) then ({ reads := [i.2] }, [])
    else if name.startsWith "+" then
      ({ roots := (p.targets.map (moduleFile ·.src (name.drop 1).copy)).eraseDups.filter has.contains }, [])
    else match name.splitOn "/" with
      | [q, rest] => match (closure ps p.dir).find? (·.name == q) with
        | some q => ({}, [to q (if rest == "" then "@default" else rest)])
        | none => ({}, [])
      | _ =>
        let fs := (p.targets.map (moduleFile ·.src name)).eraseDups.filter has.contains
        if fs.isEmpty then ({ unknown := [name] }, []) else ({ roots := fs }, [])

def buildOf (ps : List Package) (files : List String) (has : FileSet) (p : Package) (names : List String) : Build :=
  let starts := names.map fun raw => (p.dir, plain ((raw.splitOn ":").headD ""))
  let size := (ps.map fun p => 4 + p.defaults.length + (p.targets.map fun t => 1 + t.needs.length).sum).sum
  match reachAll (fun g => (target ps files has g).2) (starts.length + 4 * size * (1 + ps.length)) starts [] with
  | some gs => gs.foldl (init := {}) fun b g => b.add (target ps files has g).1
  | none => { unknown := ["more targets than can be followed"] }

private theorem foldl_roots {f : Goal → Build} {x : String} : ∀ {gs : List Goal} {b : Build},
    (x ∈ b.roots ∨ ∃ g ∈ gs, x ∈ (f g).roots) → x ∈ (gs.foldl (init := b) fun b g => b.add (f g)).roots
  | [], b, h => by simpa using h
  | g :: gs, b, h => by
    refine foldl_roots (gs := gs) ?_
    rcases h with h | ⟨k, hk, h⟩
    · exact .inl (List.mem_append_left _ h)
    · rcases List.mem_cons.1 hk with rfl | hk
      · exact .inl (List.mem_append_right _ h)
      · exact .inr ⟨k, hk, h⟩

/-- **A build has each file that a target of it names**, however many targets lead there, or it says that it has not. -/
theorem buildOf_roots {ps files has p names} {g : Goal} {x : String}
    (hg : Leads (fun g => (target ps files has g).2) (names.map fun raw => (p.dir, plain ((raw.splitOn ":").headD ""))) g)
    (hx : x ∈ (target ps files has g).1.roots) :
    x ∈ (buildOf ps files has p names).roots ∨ (buildOf ps files has p names).unknown ≠ [] := by
  unfold buildOf
  dsimp only
  split
  · next gs h => exact .inl (foldl_roots (.inr ⟨g, reachAll_all h hg, hx⟩))
  · exact .inr (by simp)


end Cli.Total
open Cli in
def rnd (n : Nat) (seed : Nat) : Nat := ((seed * 6364136223846793005 + 1442695040888963407) >>> 24) % n
open Cli in
def main : IO Unit := do
  let root := "/home/user/mitos/.claude/worktrees/agent-aedb8fed97a13d954"
  let onDisk ← files root
  let ps ← readPackages root onDisk
  let has : FileSet := .ofList onDisk
  let set (xs : List String) := (Std.HashSet.ofList xs).toList.mergeSort
  let same (a b : Build) := set a.roots == set b.roots && set a.reads == set b.reads && set a.unknown == set b.unknown
  let mut n := 0; let mut bad := 0; let mut roots := 0
  for p in ps do
    unless (Cli.closure ps p.dir).map (·.dir) == (Total.closure ps p.dir).map (·.dir) do IO.println s!"closure {p.dir}"
    let names := (Cli.closure ps p.dir).flatMap fun q => q.targets.map (·.name) ++ q.targets.map (q.name ++ "/" ++ ·.name) ++ q.targets.map ("+" ++ ·.name) ++ [q.name ++ "/"]
    for t in ["@default", "@test", "nope", "Mitos.Core", ":x", "", "a/b/c"] ++ names do
      n := n + 1
      let a := Cli.buildOf ps onDisk has p [t]; let b := Total.buildOf ps onDisk has p [t]
      roots := roots + a.roots.length
      unless same a b do bad := bad + 1; IO.println s!"differs: {p.dir} {t} {a.unknown} {b.unknown}"
  IO.println s!"targets of this repository: {n}, different {bad}, roots {roots}"
  -- Made-up packages with cycles.
  let mut s := 7; bad := 0; let mut deep := 0
  for _ in [0:3000] do
    let mut qs : List Package := []
    for i in [0:4] do
      let pick (k : Nat) (s : Nat) := ["A", "B", "C", "@default", "@test", "p0/A", "p1/", "p2/B", "+A", "in", "A:x", "zz"].getD (rnd 12 (s + k * 977)) ""
      s := s * 48271 % 2147483647
      let ts := ["A", "B", "C"].take (1 + rnd 3 s) |>.zipIdx.map fun (n, k) => ({ name := n, src := s!"d{i}", globs := [n ++ ".*"], needs := (List.range (rnd 3 (s + k))).map fun j => pick (j + k * 5) s } : Target)
      qs := qs ++ [{ dir := s!"d{i}", name := s!"p{i}", deps := (List.range (rnd 3 (s+9))).map fun j => s!"d{rnd 5 (s + j * 31)}", targets := ts, inputs := [("in", "x/")], defaults := [pick 77 s, pick 78 s], testDriver := if rnd 2 (s+5) == 0 then none else some (pick 80 s) }]
    let fs := (List.range 4).flatMap fun i => ["A.lean", "A/X.lean", "B.lean", "C/Y.lean"].map (s!"d{i}/" ++ ·)
    let p := qs.head!
    let a := Cli.buildOf qs fs (.ofList fs) p ["@default", "@test"]; let b := Total.buildOf qs fs (.ofList fs) p ["@default", "@test"]
    if a.roots.length > 4 then deep := deep + 1
    unless same a b && (Cli.closure qs p.dir).map (·.dir) == (Total.closure qs p.dir).map (·.dir) do bad := bad + 1; if bad < 4 then IO.println s!"differs: {repr a.roots} {a.unknown} | {repr b.roots} {b.unknown}"
  IO.println s!"made up: 3000, different {bad}, with more than 4 roots {deep}"
  let mut g := 0; let mut yes := 0
  let bits := ["a", "b", "*", "**", "a*", "*b", "ab", "*.md", "x.md", ""]
  for i in [0:40000] do
    let str (k n : Nat) := "/".intercalate ((List.range (1 + rnd 4 (i * 31 + k))).map fun j => bits.getD (rnd n (i * 7919 + j * 104729 + k)) "")
    let (p, x) := (str 1 10, str 2 10)
    let r := Cli.globMatch p x
    if r then yes := yes + 1
    unless r == Total.globMatch p x do g := g + 1
  IO.println s!"patterns: 40000, different {g}, that fit {yes}"
#eval main
