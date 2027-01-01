module

public import Ir.Basic

public section

/-!
# What the steps of a program mean, and the check of an answer

`Holds W x`: `x` can happen in the whole program `W`. Nothing here knows gRPC or HTTP: a protocol is a list of rules.
`check` looks only at the units that were read. `found` says that this is enough.
-/

namespace Ir

/-- A call of this function sends the operation in argument `op`. -/
structure Sends where
  callee : String
  word : String
  op : Nat
  around : List String := []              -- fields of the object in argument 0

/-- A call of this function serves each row of a table. The handler gets what is in argument `on`. -/
structure Serves where
  callee : String
  word : String
  table : Nat
  service : String
  list : String
  op : String
  handler : String
  on : Nat
  /-- Fields of the object in argument `on - 2` with what runs around each operation. The model of the library fills them. -/
  around : List String := []

/-- A call of this function serves the operation in argument `op` with the function in `handler`. -/
structure ServesOne where
  callee : String
  word : String
  op : Nat
  handler : Nat

structure Protocol where
  name : String
  packages : List String
  sends : List Sends := []
  serves : List Serves := []
  ones : List ServesOne := []
  /-- Fields that only the library reads. A person checks this row. -/
  only : List String := []

@[expose] def Protocol.words (T : Protocol) : List (String × String) :=
  T.sends.map (fun r => (r.callee, r.word)) ++ T.serves.map (fun r => (r.callee, r.word)) ++ T.ones.map (fun r => (r.callee, r.word))

@[expose] def Val.words : Val → Bool | .text _ | .mix _ => true | _ => false

/-- Leaves out what is only a text, for a question that is not about texts. -/
@[expose] def Step.isText : Step → Bool | .is _ v => v.words | .join .. => true | _ => false
/-- A reader marks a place that can hold only lists of texts by its type, with `'` before its name. They are in everything, and a text that comes out of one is not
known then. A place for one text has no mark, since the names of operations are followed on the same ways. -/
@[expose] def Name.isText (n : Name) : Bool := n.text.startsWith "'"
@[expose] def Name.quiet (n : Name) : Name := if n.isText then ⟨"", "", ""⟩ else n
/-- A value of a library with nothing in it that can run (`Only.own`): as a text it can be any. -/
@[expose] def strangeText : Name := ⟨"", " box", "its own box"⟩
@[expose] def Step.quiet : Step → Option Step
  | .is d v => if v.words || d.isText then none else some (.is d v)
  | .copy d s => if d.isText || s.isText then none else some (.copy d s)
  | .load d p f => if d.isText then none else some (if p.isText then .is d (.obj strangeText 0) else .load d p f)
  | .store p f s => if p.isText || s.isText then none else some (.store p f s)
  | .join .. => none
  | .dark d w => if d.isText then none else some (.dark d w)
  | .call c => some (.call { c with args := c.args.map (·.quiet), outs := c.outs.map (·.quiet) })
/-- For a question about calls. Who has no name is nobody. -/
@[expose] def Unit.quiet (u : Unit) : Unit :=
  { u with steps := u.steps.filterMap (·.quiet), fns := u.fns.map fun F => { F with params := F.params.map (·.quiet), outs := F.outs.map (·.quiet) } }

/-- All units. `words u`: the words in the source of `u`. -/
structure World where
  units : List Unit
  words : String → String → Prop

namespace World
variable (W : World)
@[expose] def Has (s : Step) : Prop := ∃ u, u ∈ W.units ∧ s ∈ u.steps
@[expose] def Fun (F : Fn) : Prop := ∃ u, u ∈ W.units ∧ F ∈ u.fns
@[expose] def Meth (i : Impl) : Prop := ∃ u, u ∈ W.units ∧ i ∈ u.impls
end World

@[expose] def Name.sub (o : Name) (path : String) : Name := { o with text := o.text ++ path }
@[expose] def elem (i : Nat) (field : String) : String := s!"[{i}].{field}"

/-- The parts of an object of this size that a step reads. What is added to a list has no number and is at `[*]`. -/
@[expose] def parts (path : String) (n : Nat) : List String := if path = "[*]" then "[*]" :: (List.range n).map fun i => s!"[{i}]" else [path]

@[expose] def Callee.static : Callee → Option String
  | .known f => some f.text
  | .method _ m => some m.text
  | .value _ => none

/-! ### Texts with parts that are not known -/

/-- The texts that these pieces can be. -/
inductive Lang : List String → String → Prop
  | one {p} : Lang [p] p
  | more {p x t ps} : Lang ps t → Lang (p :: ps) (p ++ (x ++ t))

@[expose] def glue : List String → List String → List String
  | [p], q :: qs => (p ++ q) :: qs
  | p :: ps, qs => p :: glue ps qs
  | [], qs => qs

@[expose] def Val.pieces : Val → List String
  | .text s => [s]
  | .mix (p :: ps) => p :: ps
  | _ => ["", ""]

/-- One text after another. What is no text can be any. -/
@[expose] def Val.join (v w : Val) : Val :=
  match glue v.pieces w.pieces with
  | [s] => .text s
  | ps => .mix ps


/-- `u` says at least as much as `v`. -/
@[expose] def Val.Covers (u v : Val) : Prop := u = v ∨ (u.words = true ∧ v.words = true ∧ ∀ s, Lang v.pieces s → Lang u.pieces s)

theorem Val.pieces_ne (v : Val) : v.pieces ≠ [] := by unfold Val.pieces; split <;> simp

theorem Lang.inv {ps s} (h : Lang ps s) : ∃ p qs, ps = p :: qs ∧ ((qs = [] ∧ s = p) ∨ ∃ x t, Lang qs t ∧ s = p ++ (x ++ t)) := by
  cases h with
  | one => exact ⟨_, _, rfl, .inl ⟨rfl, rfl⟩⟩
  | more h => exact ⟨_, _, rfl, .inr ⟨_, _, h, rfl⟩⟩
theorem Lang.nil {s} (h : Lang [] s) : False := by obtain ⟨_, _, e, _⟩ := h.inv; cases e
theorem Lang.single {p s} (h : Lang [p] s) : s = p := by
  obtain ⟨_, _, e, h⟩ := h.inv; cases e
  rcases h with h | ⟨_, _, h, _⟩
  · exact h.2
  · exact h.nil.elim

theorem lang_glue {ps qs s} (hp : ps ≠ []) (hq : qs ≠ []) : Lang (glue ps qs) s ↔ ∃ a b, Lang ps a ∧ Lang qs b ∧ s = a ++ b := by
  induction ps generalizing s with
  | nil => exact absurd rfl hp
  | cons p ps ih =>
    obtain ⟨q, qs, rfl⟩ := List.exists_cons_of_ne_nil hq
    cases ps with
    | nil =>
      simp only [glue]; constructor
      · intro h; obtain ⟨_, _, e, ⟨rfl, rfl⟩ | ⟨x, t, h, rfl⟩⟩ := h.inv <;> cases e
        · exact ⟨_, _, .one, .one, rfl⟩
        · exact ⟨p, q ++ (x ++ t), .one, .more h, by simp [String.append_assoc]⟩
      · rintro ⟨a, b, ha, hb, rfl⟩
        have := ha.single; subst this
        obtain ⟨_, _, e, ⟨rfl, rfl⟩ | ⟨x, t, h, rfl⟩⟩ := hb.inv <;> cases e
        · exact .one
        · rw [← String.append_assoc]; exact .more h
    | cons p' ps =>
      simp only [glue]; constructor
      · intro h; obtain ⟨_, _, e, ⟨e', -⟩ | ⟨x, t, h, rfl⟩⟩ := h.inv <;> cases e
        · cases ps <;> simp [glue] at e'
        · obtain ⟨a, b, ha, hb, rfl⟩ := (ih (by simp)).1 h
          exact ⟨p ++ (x ++ a), b, .more ha, hb, by simp [String.append_assoc]⟩
      · rintro ⟨a, b, ha, hb, rfl⟩
        obtain ⟨_, _, e, ⟨e', -⟩ | ⟨x, t, h, rfl⟩⟩ := ha.inv <;> cases e
        · cases e'
        · simp only [String.append_assoc]; exact .more ((ih (by simp)).2 ⟨_, _, h, hb, rfl⟩)

theorem Val.lang_join {v w : Val} {s} : Lang (v.join w).pieces s ↔ ∃ a b, Lang v.pieces a ∧ Lang w.pieces b ∧ s = a ++ b := by
  have : (v.join w).pieces = glue v.pieces w.pieces := by
    have h : glue v.pieces w.pieces ≠ [] := by
      obtain ⟨p, ps, e⟩ := List.exists_cons_of_ne_nil v.pieces_ne
      obtain ⟨q, qs, e'⟩ := List.exists_cons_of_ne_nil w.pieces_ne
      rw [e, e']; cases ps <;> simp [glue]
    unfold Val.join; split
    · rename_i e; rw [e]; rfl
    · obtain ⟨p, ps, e⟩ := List.exists_cons_of_ne_nil h
      rw [e]; rfl
  rw [this]; exact lang_glue v.pieces_ne w.pieces_ne
theorem Val.words_join (v w : Val) : (v.join w).words = true := by unfold Val.join; split <;> rfl
theorem Val.lang_any (s : String) : Lang Val.any.pieces s := by
  have : Lang ["", ""] ("" ++ (s ++ "")) := .more .one
  simpa [Val.pieces] using this

theorem Val.Covers.lang {u v : Val} (h : u.Covers v) {s} (l : Lang v.pieces s) : Lang u.pieces s := by
  rcases h with rfl | h
  · exact l
  · exact h.2.2 s l
/-- What is no text is covered only by itself. -/
theorem Val.Covers.eq {u v : Val} (h : u.Covers v) (n : v.words = false) : u = v := by
  rcases h with h | h
  · exact h
  · simp [n] at h
theorem Val.Covers.text {t s : String} (h : (Val.text t).Covers (.text s)) : t = s := by
  rcases h with h | h
  · cases h; rfl
  · exact (h.2.2 s .one).single.symm

inductive Fact where
  | can (p : Name) (v : Val)                 -- at p there can be v
  | goes (c : Call) (f : Name)               -- this call can go to f
  | sends (c : Call) (op : String)
  | serves (r : Serves) (c : Call) (op : String) (h : Name)   -- by this row of the rules
  | takes (c : Call) (op : String) (h : Name)

@[expose] def kept (T : Protocol) (d : Name) : Bool := T.only.any (d.text.endsWith ·)

inductive Holds (T : Protocol) (W : World) : Fact → Prop
  | is {d v} : W.Has (.is d v) → Holds T W (.can d v)
  | copy {d s v} : W.Has (.copy d s) → Holds T W (.can s v) → Holds T W (.can d v)
  | load {d p f o n x v} : W.Has (.load d p f) → Holds T W (.can p (.obj o n)) → x ∈ parts f n → Holds T W (.can (o.sub x) v) → Holds T W (.can d v)
  | dark {d p f} : W.Has (.load d p f) → Holds T W (.can p .any) → Holds T W (.can d .any)
  | join {d a b v w} : W.Has (.join d a b) → Holds T W (.can a v) → Holds T W (.can b w) → Holds T W (.can d (v.join w))
  | unknown {d w} : W.Has (.dark d w) → Holds T W (.can d .any)
  /-- Only for objects that are known. A store through a place that is not known says nothing here: what code can do with such an object is not in this meaning. -/
  | store {p f s o n v} : W.Has (.store p f s) → Holds T W (.can p (.obj o n)) → Holds T W (.can s v) → Holds T W (.can (o.sub f) v)
  | known {c f} : W.Has (.call c) → c.callee = .known f → Holds T W (.goes c f)
  | value {c p f} : W.Has (.call c) → c.callee = .value p → Holds T W (.can p (.func f)) → Holds T W (.goes c f)
  | method {c p m t i} : W.Has (.call c) → c.callee = .method p m → Holds T W (.can p (.inst t)) → W.Meth i → i.type = t → i.word = m.word →
      Holds T W (.goes c i.fn)
  | arg {c f F a q v} : Holds T W (.goes c f) → W.Fun F → F.name = f → (a, q) ∈ c.args.zip F.params → Holds T W (.can a v) → Holds T W (.can q v)
  | ret {c f F o r v} : Holds T W (.goes c f) → W.Fun F → F.name = f → (o, r) ∈ c.outs.zip F.outs → Holds T W (.can r v) → Holds T W (.can o v)
  /-- A function whose code nobody gave. -/
  | ext {c f o} : Holds T W (.goes c f) → (∀ F, W.Fun F → F.name ≠ f) → o ∈ c.outs → Holds T W (.can o .any)
  /-- Calls of something that is not known, or of a method of an interface: the value can be a library's. -/
  | lost {c p o} : W.Has (.call c) → (c.callee = .value p ∨ ∃ m, c.callee = .method p m) → Holds T W (.can p .any) → o ∈ c.outs → Holds T W (.can o .any)
  /-- A function that is used as a value can be called by a library, with anything. -/
  | taken {d f F q} : W.Has (.is d (.func f)) → kept T d = false → W.Fun F → F.name = f → q ∈ F.params → Holds T W (.can q .any)
  | anyone {F q} : W.Fun F → F.method = true → q ∈ F.params → Holds T W (.can q .any)
  | sends {c r a op} : W.Has (.call c) → r ∈ T.sends → c.callee.static = some r.callee → c.args[r.op]? = some a → Holds T W (.can a (.text op)) →
      Holds T W (.sends c op)
  | serves {c r a o n s l k i m h} : W.Has (.call c) → r ∈ T.serves → c.callee.static = some r.callee → c.args[r.table]? = some a →
      Holds T W (.can a (.obj o n)) → Holds T W (.can (o.sub r.service) (.text s)) → Holds T W (.can (o.sub r.list) (.obj l k)) → i < k →
      Holds T W (.can (l.sub (elem i r.op)) (.text m)) → Holds T W (.can (l.sub (elem i r.handler)) (.func h)) →
      Holds T W (.serves r c s!"/{s}/{m}" h)
  | one {c r a b op h} : W.Has (.call c) → r ∈ T.ones → c.callee.static = some r.callee → c.args[r.op]? = some a → c.args[r.handler]? = some b →
      Holds T W (.can a (.text op)) → Holds T W (.can b (.func h)) → Holds T W (.takes c op h)
  /-- The library hands the server to the first parameter of the handler, and anything to the others. -/
  | pass {c r a op h F q v} : Holds T W (.serves r c op h) → c.args[r.on]? = some a → W.Fun F → F.name = h →
      F.params[0]? = some q → Holds T W (.can a v) → Holds T W (.can q v)
  | rest {r c op h F q} : Holds T W (.serves r c op h) → W.Fun F → F.name = h → q ∈ F.params.drop 1 → Holds T W (.can q .any)

/-! ### What a reader promises -/

/-- `p` can be written only in its own unit, and in those that have its word. -/
@[expose] def May (W : World) (u : Unit) (p : Name) : Prop := u.name = p.unit ∨ (p.word ≠ "" ∧ W.words u.name p.word)

/-- Each unit with a store has this word, also if its source does not. So the units that can write a part of an object are known before they are read. -/
@[expose] def storeWord : String := "a store"

structure Promise (T : Protocol) (W : World) : Prop where
  is : ∀ u ∈ W.units, ∀ d v, .is d v ∈ u.steps → May W u d
  copy : ∀ u ∈ W.units, ∀ d s, .copy d s ∈ u.steps → May W u d
  load : ∀ u ∈ W.units, ∀ d p f, .load d p f ∈ u.steps → May W u d
  join : ∀ u ∈ W.units, ∀ d a b, .join d a b ∈ u.steps → May W u d
  dark : ∀ u ∈ W.units, ∀ d w, .dark d w ∈ u.steps → May W u d
  store : ∀ u ∈ W.units, ∀ p f s, .store p f s ∈ u.steps → W.words u.name storeWord
  outs : ∀ u ∈ W.units, ∀ c, .call c ∈ u.steps → ∀ o ∈ c.outs, May W u o
  /-- Who calls a function by its name, or uses it as a value, writes its word. -/
  known : ∀ u ∈ W.units, ∀ c f, .call c ∈ u.steps → c.callee = .known f → May W u f
  taken : ∀ u ∈ W.units, ∀ d f, .is d (.func f) ∈ u.steps → May W u f
  /-- Where a value of a type gets into an interface, all methods of the type are listed. -/
  impls : ∀ u ∈ W.units, ∀ d t, .is d (.inst t) ∈ u.steps → ∀ i, W.Meth i → i.type = t → i ∈ u.impls
  fn : ∀ u ∈ W.units, ∀ F ∈ u.fns, u.name = F.name.unit
  params : ∀ F, W.Fun F → ∀ q ∈ F.params, q.unit = F.name.unit ∧ q.word = F.name.word
  method : ∀ i, W.Meth i → ∀ F, W.Fun F → F.name = i.fn → F.method = true
  /-- Who calls a function of a rule writes its word. -/
  rule : ∀ u ∈ W.units, ∀ c, .call c ∈ u.steps → ∀ r ∈ T.words, c.callee.static = some r.1 → W.words u.name r.2
  /-- Nobody but the library calls what stands in a given field. -/
  kept : ∀ c p f, W.Has (.call c) → c.callee = .value p → Holds T W (.can p (.func f)) → (∀ d, W.Has (.is d (.func f)) → Ir.kept T d = true) → False

end Ir
