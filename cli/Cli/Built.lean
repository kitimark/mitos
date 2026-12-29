module

public import Cli.Targets
import all Cli.Targets
import all Cli.Closure

public section

/-!
# No target gets lost

About `closure` and `buildOf`, which `mitos checks` runs. What one name means is `target`, and the suite `Targets` compares that
with Lake.
-/

namespace Cli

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
    (hg : LeadsTo (fun g => (target ps files has g).2) (names.map (p.dir, ·)) g)
    (hx : x ∈ (target ps files has g).1.roots) :
    x ∈ (buildOf ps files has p names).roots ∨ (buildOf ps files has p names).unknown ≠ [] := by
  unfold buildOf
  dsimp only
  split
  · next gs h => exact .inl (foldl_roots (.inr ⟨g, reachAll_all h hg, hx⟩))
  · exact .inr (by simp)

end Cli
