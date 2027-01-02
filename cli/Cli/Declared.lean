module

public import Cli.Spelled
import all Cli.Spelled
meta import Cli.Spelled

public section

/-!
# Which declaration to show, and which lines of it
-/

namespace Cli

inductive DeclKind where
  | named
  /-- A field or a method of an interface. Only a question with its name means it. A line in it means what it is a part of. -/
  | part
  /-- A group or a command without a name. Only a question with a line means it. -/
  | unnamed
  /-- A function or a class inside of a function. Few questions want it, so who reads the declarations of a file has to ask for these (`declsOf`). -/
  | inner
  deriving DecidableEq, Repr

/-- Where a declaration is, with its comment and its attributes. The first line of a file is 1. -/
structure Decl where
  kind : DeclKind := .named
  name : String
  file : String
  first : Nat
  last : Nat
  /-- The line of a syntax error of the file, if this place can be wrong because of it. -/
  broken : Option Nat := none
  deriving DecidableEq, Repr

namespace Decl

def has (d : Decl) (line : Nat) : Bool := d.kind != .part && d.first ≤ line && line ≤ d.last

/-- The declaration around a line: the smallest that has it. -/
def around (ds : List Decl) (line : Nat) : Option Decl := (ds.filter (·.has line)).minOn? fun d => d.last - d.first

/-- More lines than this nobody reads at once. -/
def long (d : Decl) : Bool := d.last - d.first ≥ 400

/-- The same with the functions inside of others, which count only in one that is long: of a short one somebody wants all of it. -/
def aroundIn (ds : List Decl) (line : Nat) : Option Decl :=
  match around (ds.filter (·.kind != .inner)) line with
  | some d => if d.long then around (d :: ds.filter fun e => e.kind == .inner && d.first ≤ e.first && e.last ≤ d.last) line else some d
  | none => around ds line

/-- **What it gives has the line.** -/
theorem aroundIn_has {ds : List Decl} {line : Nat} {d : Decl} (h : aroundIn ds line = some d) : d ∈ ds ∧ d.has line := by
  have one {es : List Decl} {e : Decl} (h : around es line = some e) : e ∈ es ∧ e.has line := by
    have hm := List.minOn_eq_of_minOn?_eq_some h
    have := List.isSome_minOn?_iff.mp (Option.isSome_of_eq_some h)
    exact List.mem_filter.1 (hm ▸ List.minOn_mem)
  unfold aroundIn at h
  split at h
  · next e he =>
    have hes := one he
    split at h
    · have := one h
      refine ⟨?_, this.2⟩
      rcases List.mem_cons.1 this.1 with rfl | hm
      · exact (List.mem_filter.1 hes.1).1
      · exact (List.mem_filter.1 hm).1
    · cases h; exact ⟨(List.mem_filter.1 hes.1).1, hes.2⟩
  · exact one h

/-- **It has the line, and none that has the line is smaller**, so none in it does. -/
theorem around_innermost {ds : List Decl} {line : Nat} {d : Decl} (h : around ds line = some d) :
    d ∈ ds ∧ d.has line ∧ ∀ e ∈ ds, e.has line → d.last - d.first ≤ e.last - e.first := by
  have hs := List.isSome_minOn?_iff.mp (Option.isSome_of_eq_some h)
  have hm := List.minOn_eq_of_minOn?_eq_some h
  have hd : d ∈ ds.filter (·.has line) := hm ▸ List.minOn_mem
  refine ⟨(List.mem_filter.1 hd).1, (List.mem_filter.1 hd).2, fun e he hl => ?_⟩
  have he : e ∈ ds.filter (·.has line) := List.mem_filter.2 ⟨he, hl⟩
  have := List.apply_minOn_le_of_mem (f := fun d : Decl => d.last - d.first) he
  rwa [hm] at this

/-- **Nothing is found only if no declaration has the line.** -/
theorem around_none {ds : List Decl} {line : Nat} : around ds line = none ↔ ∀ d ∈ ds, d.has line = false := by
  rw [around, ← Option.not_isSome_iff_eq_none, List.isSome_minOn?_iff]
  simp [List.filter_eq_nil_iff]

/-! ### The lines -/

/-- The lines of a declaration, each with its number. -/
def text (d : Decl) (file : List String) : List (Nat × String) :=
  ((file.drop (d.first - 1)).take (d.last + 1 - d.first)).zipIdx d.first |>.map fun (l, i) => (i, l)

/-- **It is exactly the lines of the file from the first to the last one**, under their own numbers. -/
theorem mem_text {d : Decl} {file : List String} (h : 1 ≤ d.first) {i : Nat} {l : String} :
    (i, l) ∈ d.text file ↔ d.first ≤ i ∧ i ≤ d.last ∧ file[i - 1]? = some l := by
  simp only [text, List.mem_map, Prod.exists, Prod.mk.injEq, List.mem_zipIdx_iff_le_and_getElem?_sub]
  constructor
  · rintro ⟨l, i, ⟨hi, hl⟩, rfl, rfl⟩
    rw [List.getElem?_take, List.getElem?_drop] at hl
    split at hl
    · exact ⟨hi, by omega, by rw [← hl]; congr 1; omega⟩
    · cases hl
  · rintro ⟨h1, h2, h3⟩
    refine ⟨l, i, ⟨h1, ?_⟩, rfl, rfl⟩
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, ← h3]
    congr 1; omega

/-- How many of these lines have room, one behind the other. -/
def fitting {α : Type} (size : α → Nat) : (room : Nat) → List α → Nat
  | _, [] => 0
  | room, l :: ls => if size l < room then fitting size (room - size l - 1) ls + 1 else 0

/-- What is shown of these lines, and how many are left. There are not more than `limit`, and they have room. -/
def cut {α : Type} (size : α → Nat) (limit room : Nat) (ls : List α) : List α × Nat :=
  let n := min limit (fitting size room ls)
  (ls.take n, ls.length - n)

/-- **What is shown and what is said to be left are all of it.** -/
theorem cut_all {α : Type} (size : α → Nat) (limit room : Nat) (ls : List α) :
    (cut size limit room ls).1 <+: ls ∧ (cut size limit room ls).1.length + (cut size limit room ls).2 = ls.length := by
  refine ⟨List.take_prefix .., ?_⟩
  simp only [cut, List.length_take]; omega

/-! ### Each one once -/

/-- A place: a file, a first and a last line. -/
def place (d : Decl) : String × Nat × Nat := (d.file, d.first, d.last)

/-- Whether somebody who is shown `d` has seen `e`. What is in one that is `cuts` can be missing there. -/
def shows (cuts : List (String × Nat × Nat)) (d e : Decl) : Bool :=
  d.place == e.place || d.file == e.file && d.first ≤ e.first && e.last ≤ d.last && !cuts.contains d.place

/-- What to show for these, in this order: none that another one shows. -/
def once (cuts : List (String × Nat × Nat)) (ds : List Decl) : List Decl := ds.foldl add []
where
  add (out : List Decl) (d : Decl) : List Decl := if out.any (shows cuts · d) then out else out.filter (!shows cuts d ·) ++ [d]

theorem shows_trans {cuts : List (String × Nat × Nat)} {a b c : Decl} (h : shows cuts a b) (k : shows cuts b c) : shows cuts a c := by
  simp only [shows, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  rcases h with h | h
  · rcases k with k | k
    · exact .inl (h.trans k)
    · obtain ⟨h1, h2, h3⟩ : a.file = b.file ∧ a.first = b.first ∧ a.last = b.last := by simpa [place] using h
      exact .inr ⟨⟨⟨h1.trans k.1.1.1, h2 ▸ k.1.1.2⟩, h3 ▸ k.1.2⟩, h ▸ k.2⟩
  · rcases k with k | k
    · obtain ⟨k1, k2, k3⟩ : b.file = c.file ∧ b.first = c.first ∧ b.last = c.last := by simpa [place] using k
      exact .inr ⟨⟨⟨h.1.1.1.trans k1, k2 ▸ h.1.1.2⟩, k3 ▸ h.1.2⟩, h.2⟩
    · exact .inr ⟨⟨⟨h.1.1.1.trans k.1.1.1, Nat.le_trans h.1.1.2 k.1.1.2⟩, Nat.le_trans k.1.2 h.1.2⟩, h.2⟩

/-- **Nothing that was asked for is lost.** -/
theorem once_all {cuts : List (String × Nat × Nat)} {ds : List Decl} {d : Decl} (h : d ∈ ds) : ∃ e ∈ once cuts ds, shows cuts e d := by
  suffices ∀ out : List Decl, ∀ d, (d ∈ ds ∨ ∃ e ∈ out, shows cuts e d) → ∃ e ∈ ds.foldl (once.add cuts) out, shows cuts e d from this [] d (.inl h)
  clear h d
  induction ds with
  | nil => simp
  | cons x xs ih =>
    intro out d h
    refine ih _ d ?_
    have self : shows cuts x x := by simp [shows]
    have keep : ∀ e, (e = x ∨ e ∈ out) → ∃ f ∈ once.add cuts out x, shows cuts f e := by
      intro e he
      unfold once.add
      split
      · next ha =>
        obtain rfl | he := he
        · simpa using ha
        · exact ⟨e, he, by simp [shows]⟩
      · by_cases hx : shows cuts x e
        · exact ⟨x, by simp, hx⟩
        · obtain rfl | he := he
          · exact absurd self hx
          · exact ⟨e, by simp [he, hx], by simp [shows]⟩
    rcases h with h | ⟨e, he, hs⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr (keep d (.inl rfl))
      · exact .inl h
    · obtain ⟨f, hf, hfe⟩ := keep e (.inr he)
      exact .inr ⟨f, hf, shows_trans hfe hs⟩

/-- **And nothing is there twice.** -/
theorem once_apart {cuts : List (String × Nat × Nat)} {ds : List Decl} : (once cuts ds).Pairwise fun a b => !shows cuts a b && !shows cuts b a := by
  suffices ∀ out : List Decl, out.Pairwise (fun a b => !shows cuts a b && !shows cuts b a) →
      (ds.foldl (once.add cuts) out).Pairwise fun a b => !shows cuts a b && !shows cuts b a from this [] .nil
  induction ds with
  | nil => simp
  | cons x xs ih =>
    intro out h
    refine ih _ ?_
    unfold once.add
    split
    · exact h
    · next ha =>
      refine List.pairwise_append.2 ⟨h.filter _, by simp, fun a hm b hb => ?_⟩
      obtain rfl := List.mem_singleton.1 hb
      have := (List.mem_filter.1 hm)
      simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at ha
      simp [ha a this.1]; simpa using this.2

/-! ### Which one a name means -/

/-- One way to read what was asked: a name, or a name in a file. -/
structure Reading where
  file : Option String := none
  name : String
  deriving Repr

/-- `«x»` is `x`. -/
def plain (n : String) : String := (n.replace "«" "").replace "»" ""

/-- `a.make.check` for `a.make.check@3:3`. -/
def unplaced (n : String) : String := match (n.splitOn "@").reverse with
  | p :: q :: more => if p != "" && p.all fun c => c.isDigit || c == ':' then "@".intercalate (q :: more).reverse else n
  | _ => n

#guard unplaced "a.make.check@3:3" == "a.make.check" && unplaced "a.T.@@iterator" == "a.T.@@iterator" && unplaced "a.Box@5:3.open" == "a.Box@5:3.open"

/-- The name without the signs that only tell two apart. -/
def said (d : Decl) : String := if d.kind == .inner then unplaced (plain d.name) else plain d.name

def Reading.fits (r : Reading) (d : Decl) : Bool :=
  d.kind != .unnamed && r.file.all (fun f => d.file == f || d.file.endsWith ("/" ++ f)) && (names r.name d.said || d.kind == .inner && names r.name (plain d.name))

/-- The ways to read it, the first that fits something wins. They are those of `mitos uses` (`Wired.others`), so one name means one thing in both. -/
def readings (mods : List (String × String)) (asked : String) : List Reading :=
  let asked := plain asked
  let a := tidy asked
  let dots := withDots a
  let slash := let ps := dots.splitOn "/"; "/".intercalate (ps.dropLast.dropLast ++ [".".intercalate (ps.drop (ps.length - 2))])
  { name := asked } :: (cuts a).map (fun (f, n) => { file := some f, name := n }) ++
    ([some a, fromImport mods a, some dots, some (dots.replace ":" "."), some slash].filterMap id).map ({ name := · })

/-- What a name means. One that is the asked name letter by letter wins over longer ones. -/
def meant (rs : List Reading) (ds : List Decl) : List Decl :=
  let ofOne (r : Reading) := let all := ds.filter r.fits; firstOf [all.filter (fun d => plain d.name == r.name || d.said == r.name), all]
  firstOf (rs.map ofOne)

private theorem mem_firstOf {α : Type} {ls : List (List α)} {x : α} (h : x ∈ firstOf ls) : ∃ l ∈ ls, x ∈ l := by
  unfold firstOf at h
  cases hf : ls.find? (!·.isEmpty) with
  | none => simp [hf] at h
  | some l => exact ⟨l, List.mem_of_find?_eq_some hf, by simpa [hf] using h⟩

private theorem firstOf_nil {α : Type} {ls : List (List α)} : firstOf ls = [] ↔ ∀ l ∈ ls, l = [] := by
  unfold firstOf
  cases hf : ls.find? (!·.isEmpty) with
  | none => simpa using hf
  | some l =>
    have := List.find?_some hf
    simp only [Option.getD_some]
    exact ⟨fun h => by simp [h] at this, fun h => h l (List.mem_of_find?_eq_some hf)⟩

/-- **Each one has the name, in one of the readings.** -/
theorem meant_fits {rs : List Reading} {ds : List Decl} {d : Decl} (h : d ∈ meant rs ds) : d ∈ ds ∧ ∃ r ∈ rs, r.fits d := by
  obtain ⟨l, hl, hd⟩ := mem_firstOf h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hl
  obtain ⟨l, hl, hd⟩ := mem_firstOf hd
  have : d ∈ ds.filter r.fits := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact (List.mem_filter.1 hd).1
    · exact hd
  exact ⟨(List.mem_filter.1 this).1, r, hr, (List.mem_filter.1 this).2⟩

/-- **"Nothing has this name" is said only if no declaration that was read fits in any reading.** It says nothing of a file that was not read. -/
theorem meant_nil {rs : List Reading} {ds : List Decl} : meant rs ds = [] ↔ ∀ r ∈ rs, ∀ d ∈ ds, r.fits d = false := by
  simp only [meant, firstOf_nil, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.filter_eq_nil_iff]
  constructor
  · intro h r hr d hd; simpa using (h r hr).2 d hd
  · intro h r hr
    exact ⟨fun d hd => absurd (List.mem_filter.1 hd).2 (by simp [h r hr d (List.mem_filter.1 hd).1]), fun d hd => by simp [h r hr d hd]⟩

/-- The word that each declaration with this name has in its text. For a pattern it is a part of one. -/
def wordOf (asked : String) : String :=
  let last := lastPart ((withDots (tidy (plain asked))).replace ":" ".")
  let parts := (last.splitOn "*").map fun p => ((p.dropWhile fun c => !(c.isAlphanum || c == '_' || c == '$' || c.toNat > 127))).copy
  parts.foldl (fun a b => if b.length > a.length then b else a) ""

#guard ["Server.Get", "(*Server).Get", "app/server.go:Server.Get", "Get(ctx, id)", "A#Get", "x.dev/shop.Get", "/shop.Orders/Get"].all (wordOf · == "Get")
#guard wordOf "Server.*All" == "All" && wordOf "A.#x" == "x" && wordOf "a.f'" == "f'" && wordOf "*" == ""

end Decl
end Cli
