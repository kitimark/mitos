module

public import Ir.Basic
public import Std.Data.HashSet

public section

/-!
# Equal names are one object in memory

A name is in two or three steps, and its text is long. `shared_eq` says that nothing changes.
-/

namespace Ir
open Std

@[expose] def one {α : Type} [BEq α] [Hashable α] [DecidableEq α] (t : HashSet α) (a : α) : α := match t.get? a with | some b => if b = a then b else a | none => a
theorem one_eq {α : Type} [BEq α] [Hashable α] [DecidableEq α] (t : HashSet α) (a : α) : one t a = a := by
  unfold one; split
  · split
    · assumption
    · rfl
  · rfl

@[expose] def Callee.map (f : Name → Name) : Callee → Callee
  | .known n => .known (f n) | .value p => .value (f p) | .method p m => .method (f p) (f m)
@[expose] def Val.map (f : Name → Name) : Val → Val
  | .func n => .func (f n) | .obj o n => .obj (f o) n | v => v
@[expose] def Step.map (f : Name → Name) (g : String → String) : Step → Step
  | .is d v => .is (f d) (v.map f) | .copy d s => .copy (f d) (f s) | .load d p x => .load (f d) (f p) (g x) | .join d a b => .join (f d) (f a) (f b)
  | .store p x s => .store (f p) (g x) (f s) | .dark d w => .dark (f d) (g w)
  | .call c => .call { site := f c.site, callee := c.callee.map f, args := c.args.map f, outs := c.outs.map f }

theorem Step.map_eq {f : Name → Name} {g : String → String} (hf : ∀ n, f n = n) (hg : ∀ s, g s = s) (s : Step) : s.map f g = s := by
  have hf : f = id := funext hf
  have hg : g = id := funext hg
  subst hf hg
  cases s with
  | is d v => cases v <;> rfl
  | call c => obtain ⟨s, c, a, o⟩ := c; cases c <;> simp [Step.map, Callee.map]
  | _ => rfl

def Step.names : Step → List Name
  | .is d v => d :: match v with | .func n | .obj n _ => [n] | _ => []
  | .copy d s => [d, s] | .load d p _ => [d, p] | .join d a b => [d, a, b] | .store p _ s => [p, s] | .dark d _ => [d]
  | .call c => c.site :: (match c.callee with | .known n | .value n => [n] | .method p m => [p, m]) ++ c.args ++ c.outs

/-- The names of these steps, each with texts that are there once. -/
def table (u : Unit) : HashSet Name × HashSet String :=
  let string (t : HashSet String) (s : String) := if t.contains s then t else t.insert s
  u.steps.foldl (init := (∅, (∅ : HashSet String).insert u.name)) fun t s =>
    let t := match s with | .load _ _ x | .store _ x _ | .dark _ x => (t.1, string t.2 x) | _ => t
    s.names.foldl (init := t) fun (ns, ss) n => if ns.contains n then (ns, ss) else
      let ss := string (string ss n.unit) n.word
      (ns.insert { n with unit := one ss n.unit, word := one ss n.word }, ss)

@[expose] def Unit.map (u : Unit) (f : Name → Name) (g : String → String) : Unit := { u with
  steps := u.steps.map (·.map f g)
  fns := u.fns.map fun F => { F with name := f F.name, params := F.params.map f, outs := F.outs.map f } }
def Unit.shared (u : Unit) : Unit := let t := table u; u.map (one t.1) (one t.2)

/-- Equal names as one object in memory: the unit is the same. -/
theorem Unit.shared_eq (u : Unit) : u.shared = u := by
  have hf : one (table u).1 = id := funext (one_eq _)
  have hg : one (table u).2 = id := funext (one_eq _)
  simp only [Unit.shared, Unit.map, hf, hg, List.map_id]
  have : u.steps.map (·.map id id) = u.steps := by
    conv => rhs; rw [← List.map_id u.steps]
    exact List.map_congr_left fun s _ => s.map_eq (fun _ => rfl) (fun _ => rfl)
  rw [this]; simp
end Ir
