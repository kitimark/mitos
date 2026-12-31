module

public import Std.Data.HashMap

public section

/-!
# Whether the files stood still

Two looks at the files cannot tell an edit that was taken back from no edit, if they only see the text. So a look also has the stamp
of each file: the time of its last change that the system itself writes, `ctime`. No program can set it back. A second edit gives the
old text and a new stamp.

`Look.held` decides, and `held_still` says what that means: each file that was there at the first look had the same text at every
moment up to the second one.

Trusted: the clock of the system goes forward between two edits of one file, and Git lists the files. Not seen: a new file that comes and goes
between the looks, and a file that Git ignores.
-/

namespace Cli

/-- What one look at the files finds. -/
structure Look where
  /-- One name for what is in all files. -/
  name : String
  /-- The files, each with its stamp. -/
  stamps : List (String × String)
  deriving BEq

/-- Whether nothing was written between two looks. -/
def Look.held (a b : Look) : Bool := a.name == b.name && a.stamps == b.stamps

/-- What was written, came or went. It only says why, and `held` decides. -/
def Look.wrote (a b : Look) : List String :=
  let (old, new) := (Std.HashMap.ofList a.stamps, Std.HashMap.ofList b.stamps)
  (a.stamps.filter fun (p, s) => new[p]? != some s).map (·.1) ++ (b.stamps.filter fun (p, _) => !old.contains p).map (·.1)

#guard Look.wrote ⟨"", [("a", "1"), ("b", "1"), ("c", "1")]⟩ ⟨"", [("a", "1"), ("b", "2"), ("d", "1")]⟩ == ["b", "c", "d"]

namespace Held

/-! ### Files that somebody edits -/

structure File where
  text : String
  stamp : Nat

structure Disk where
  file : String → Option File
  clock : Nat

/-- One edit. A file that gets another name, or its old text again, is written like any other. -/
inductive Edit : Disk → Disk → Prop
  | write (d p text) : Edit d { file := fun q => if q = p then some ⟨text, d.clock + 1⟩ else d.file q, clock := d.clock + 1 }
  | remove (d p) : Edit d { d with file := fun q => if q = p then none else d.file q }

inductive Edits (a : Disk) : Disk → Prop
  | none : Edits a a
  | more {b c} : Edits a b → Edit b c → Edits a c

/-- No stamp is from later than now. -/
def Disk.Sound (d : Disk) : Prop := ∀ p f, d.file p = some f → f.stamp ≤ d.clock

/-- Each file is as it was, or its stamp is newer than the old clock. -/
private theorem newer {a b : Disk} (h : Edits a b) :
    a.clock ≤ b.clock ∧ ∀ p f, b.file p = some f → a.file p = some f ∨ a.clock < f.stamp := by
  induction h with
  | none => exact ⟨Nat.le_refl _, fun _ _ h => .inl h⟩
  | more _ e ih =>
    obtain ⟨hc, hf⟩ := ih
    cases e with
    | write p text =>
      refine ⟨by simp only; omega, fun q f hq => ?_⟩
      simp only at hq
      split at hq
      · cases hq; exact .inr (by simp only; omega)
      · exact hf q f hq
    | remove p =>
      refine ⟨hc, fun q f hq => ?_⟩
      simp only at hq
      split at hq
      · cases hq
      · exact hf q f hq

/-- **A stamp that is the same means that nothing happened to the file**, at no moment in between. -/
theorem still {a d b : Disk} (hs : a.Sound) (h1 : Edits a d) (h2 : Edits d b) {p : String} {f g : File}
    (ha : a.file p = some f) (hb : b.file p = some g) (hg : g.stamp = f.stamp) : d.file p = some f := by
  obtain ⟨hc, n1⟩ := newer h1
  obtain ⟨-, n2⟩ := newer h2
  have old := hs p f ha
  have hd : d.file p = some g := (n2 p g hb).resolve_right (by omega)
  have : a.file p = some g := (n1 p g hd).resolve_right (by omega)
  rw [hd, ← this, ha]

/-- What a look finds, if Git names the files with `name` and lists `paths`. The names can be from a moment later than the stamps. -/
structure Git where
  name : Disk → String
  paths : Disk → List String
  /-- It lists only files that are there. -/
  there : ∀ d, ∀ p ∈ paths d, (d.file p).isSome
  show_ : Nat → String
  show_inj : ∀ m n, show_ m = show_ n → m = n

def Git.stamps (g : Git) (d : Disk) : List (String × String) :=
  (g.paths d).map fun p => (p, ((d.file p).map (g.show_ ·.stamp)).getD "")

def Git.look (g : Git) (stamped named : Disk) : Look := ⟨g.name named, g.stamps stamped⟩

/-- **If the looks agree, each file stood still from the first stamp to the last.** -/
theorem held_still (g : Git) {a a' b b' d : Disk} (hs : a.Sound) (h : (g.look a a').held (g.look b b') = true)
    (h1 : Edits a d) (h2 : Edits d b) : ∀ p ∈ g.paths a, d.file p = a.file p := by
  intro p hp
  simp only [Look.held, Git.look, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (g.there a p hp)
  have hm : (p, g.show_ f.stamp) ∈ g.stamps b := by
    rw [← h.2]; exact List.mem_map.2 ⟨p, hp, by simp [hf]⟩
  obtain ⟨q, hq, he⟩ := List.mem_map.1 hm
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (g.there b q hq)
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  simp only [hk, Option.map_some, Option.getD_some] at he
  rw [hf]; exact still hs h1 h2 hf hk (g.show_inj _ _ he)

/-- **An edit that is taken back is seen**, also if each text is again as before. -/
theorem taken_back (g : Git) {a a' d b b' : Disk} (hs : a.Sound) (h1 : Edits a d) (h2 : Edits d b) {p : String}
    (hp : p ∈ g.paths a) (hd : d.file p ≠ a.file p) : (g.look a a').held (g.look b b') = false := by
  cases h : (g.look a a').held (g.look b b') with
  | false => rfl
  | true => exact absurd (held_still g hs h h1 h2 p hp) hd

end Held
end Cli
