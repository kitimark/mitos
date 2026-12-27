/-!
# Mitos from scratch: the types, and the one theorem that the design needs

A sketch that compiles, not the product. It needs only Lean: `lean research_notes/redesign/Sketch.lean`.

A *unit* is what one build command compiles at once: a Go package, a Lake library, a `.proto` file, the
YAML of one environment. A *reader* turns a unit into facts. The core joins facts and knows no language.
-/

namespace Mitos.Sketch

/-! ## What readers give -/

abbrev Rel := String
abbrev UnitId := String

structure Place where
  path : String
  line : Nat
  deriving DecidableEq, Repr

structure Reader where
  name   : String
  /-- Whether Lean has checked this reader. If not, each answer that rests on it says so. -/
  proved : Bool := false
  deriving DecidableEq, Repr

/-- "In this unit, at this place, `subject` stands in relation `rel` to `object`." Names carry their
kind, as in `go:pkg.T.M`, `rpc:/repo.Server/Get` and `lean:Mitos.Rules.Table`. -/
structure Fact where
  rel     : Rel
  subject : String
  object  : String
  unit    : UnitId
  place   : Place
  reader  : Reader
  deriving DecidableEq, Repr

/-- All that Mitos knows. `units` comes from the build tool. `covered` holds what was read to the end. -/
structure World where
  units   : List UnitId
  facts   : List Fact
  covered : List (Rel × UnitId)

/-! ## Rules are data -/

/-- One join: the next fact has relation `rel`, and its subject (or its object, if `reverse`) is the name
that the chain ends in. -/
structure Step where
  rel     : Rel
  reverse : Bool := false
  deriving DecidableEq, Repr

/-- The name that a fact is looked up by, and the one that it leads to. -/
def Step.enter (s : Step) (f : Fact) : String := if s.reverse then f.object else f.subject
def Step.leave (s : Step) (f : Fact) : String := if s.reverse then f.subject else f.object

/-- A protocol, a build system or a language adds rules, and no code. -/
structure Rule where
  question : String
  name     : String
  steps    : List Step
  deriving DecidableEq, Repr

/-! ## The engine -/

def next (W : World) (s : Step) (at_ : String) : List Fact :=
  W.facts.filter fun f => f.rel == s.rel && s.enter f == at_

/-- Every chain of facts from the name `at_`. A chain is the evidence of one answer. -/
def chains (W : World) : List Step → String → List (List Fact)
  | [], _ => [[]]
  | s :: rest, at_ => (next W s at_).flatMap fun f => (chains W rest (s.leave f)).map (f :: ·)

/-- What was not read, and could change this answer: the units still to read, and for what. -/
def unread (W : World) : List Step → String → List (Rel × UnitId)
  | [], _ => []
  | s :: rest, at_ =>
    (W.units.map (s.rel, ·)).filter (!W.covered.contains ·) ++
      (next W s at_).flatMap fun f => unread W rest (s.leave f)

structure Answer where
  /-- One list of facts for each way to get there. -/
  evidence : List (List Fact)
  /-- Empty exactly when this is the whole answer. -/
  unread   : List (Rel × UnitId)
  /-- The readers that this answer trusts without a proof. -/
  trusts   : List Reader
  deriving Repr

def ask (W : World) (r : Rule) (name : String) : Answer where
  evidence := chains W r.steps name
  unread   := (unread W r.steps name).eraseDups
  trusts   := (((chains W r.steps name).flatten.map (·.reader)).filter (!·.proved)).eraseDups

/-! ## What "that is all of them" means -/

/-- `W'` is what Mitos could know after it read more: the same units, every old fact, and new facts only
where `W` had said that it had not read. -/
structure ReadMore (W W' : World) : Prop where
  units : W'.units = W.units
  keep  : ∀ f ∈ W.facts, f ∈ W'.facts
  new   : ∀ f ∈ W'.facts, f ∉ W.facts → f.unit ∈ W.units ∧ (f.rel, f.unit) ∉ W.covered

theorem mem_next {W : World} {s : Step} {a : String} {f : Fact} :
    f ∈ next W s a ↔ f ∈ W.facts ∧ f.rel = s.rel ∧ s.enter f = a := by
  simp [next, List.mem_filter]

/-- More reading never takes an answer away. -/
theorem chains_keep {W W' : World} (h : ReadMore W W') :
    ∀ (steps : List Step) (a : String), ∀ c ∈ chains W steps a, c ∈ chains W' steps a
  | [], _, _, hc => hc
  | s :: rest, a, c, hc => by
    simp only [chains, List.mem_flatMap, List.mem_map] at hc ⊢
    obtain ⟨f, hf, c', hc', rfl⟩ := hc
    have hf' := mem_next.1 hf
    exact ⟨f, mem_next.2 ⟨h.keep f hf'.1, hf'.2⟩, c', chains_keep h rest _ c' hc', rfl⟩

/-- **The theorem that the design needs.** If an answer lists nothing unread, then no further reading can
add to it or take from it. So "nobody uses this" is an answer, and not a shrug. -/
theorem whole {W W' : World} (h : ReadMore W W') :
    ∀ (steps : List Step) (a : String), unread W steps a = [] →
      ∀ c, c ∈ chains W' steps a ↔ c ∈ chains W steps a
  | [], _, _, _ => Iff.rfl
  | s :: rest, a, hu, c => by
    refine ⟨fun hc => ?_, chains_keep h (s :: rest) a c⟩
    simp only [unread, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, List.filter_eq_nil_iff,
      List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hu
    simp only [chains, List.mem_flatMap, List.mem_map] at hc ⊢
    obtain ⟨f, hf, c', hc', rfl⟩ := hc
    obtain ⟨hf1, hf2, hf3⟩ := mem_next.1 hf
    have old : f ∈ W.facts := by
      refine Decidable.byContradiction fun hn => ?_
      obtain ⟨hm, hc⟩ := h.new f hf1 hn
      have := hu.1 f.unit hm
      rw [← hf2] at this
      simp [hc] at this
    have hf' : f ∈ next W s a := mem_next.2 ⟨old, hf2, hf3⟩
    exact ⟨f, hf', c', (whole h rest _ (hu.2 f hf') c').1 hc', rfl⟩

/-- The same for what `ask` returns. -/
theorem ask_whole {W W' : World} (h : ReadMore W W') (r : Rule) (a : String)
    (hu : (ask W r a).unread = []) :
    ∀ c, c ∈ (ask W' r a).evidence ↔ c ∈ (ask W r a).evidence := by
  refine whole h r.steps a ?_
  cases e : unread W r.steps a with
  | nil => rfl
  | cons x xs => simp [ask, e, List.eraseDups_cons] at hu

/-- An answer names each unproved reader that its evidence rests on, and no other. -/
theorem trusts_exact (W : World) (r : Rule) (a : String) (x : Reader) :
    x ∈ (ask W r a).trusts ↔
      x.proved = false ∧ ∃ c ∈ (ask W r a).evidence, ∃ f ∈ c, f.reader = x := by
  simp only [ask, List.mem_eraseDups, List.mem_filter, List.mem_map, List.mem_flatten]
  constructor
  · rintro ⟨⟨f, ⟨c, hc, hf⟩, rfl⟩, hp⟩; exact ⟨by simpa using hp, c, hc, f, hf, rfl⟩
  · rintro ⟨hp, c, hc, f, hf, rfl⟩; exact ⟨⟨f, ⟨c, hc, hf⟩, rfl⟩, by simp [hp]⟩

/-! ## Two protocols, as data

gRPC and a build system have nothing in common, and the engine above runs both. -/

/-- From a client method to the server method that answers it. -/
def grpc : Rule := ⟨"answered by", "grpc", [⟨"client-of", false⟩, ⟨"serves", true⟩]⟩

/-- From a changed file to the checks that compile what uses it. -/
def build : Rule := ⟨"checked by", "build", [⟨"in-unit", false⟩, ⟨"needs", true⟩, ⟨"compiles", true⟩]⟩

section Example

def go : Reader := ⟨"go/types", false⟩
def lake : Reader := ⟨"lake", false⟩
def fact (rel s o u : String) (r : Reader) (path : String := "x") (line : Nat := 1) : Fact :=
  ⟨rel, s, o, u, ⟨path, line⟩, r⟩

def w : World where
  units := ["go:client", "go:server"]
  facts := [fact "client-of" "go:Client.Get" "rpc:/repo.Server/Get" "go:client" go,
            fact "serves" "go:Server.Get" "rpc:/repo.Server/Get" "go:server" go]
  covered := [("client-of", "go:client"), ("client-of", "go:server"),
              ("serves", "go:client"), ("serves", "go:server")]

-- One handler, and the answer is whole.
example : ((ask w grpc "go:Client.Get").evidence.map (·.map (·.subject)),
    (ask w grpc "go:Client.Get").unread) = ([["go:Client.Get", "go:Server.Get"]], []) := by decide +kernel

-- Without the server's unit the answer is empty, and it says which unit could change that.
example : let w' := { w with facts := w.facts.take 1, covered := w.covered.take 3 }
    ((ask w' grpc "go:Client.Get").evidence, (ask w' grpc "go:Client.Get").unread) =
      ([], [("serves", "go:server")]) := by decide +kernel

/-- The shape of a real miss: only the nightly compiles a unit that a change breaks. -/
def b : World where
  units := ["lake"]
  facts := [fact "in-unit" "Rules.lean" "core" "lake" lake,
            fact "needs" "core" "core" "lake" lake, fact "needs" "mutant:pair" "core" "lake" lake,
            fact "compiles" "ci" "core" "lake" lake, fact "compiles" "nightly" "mutant:pair" "lake" lake]
  covered := [("in-unit", "lake"), ("needs", "lake"), ("compiles", "lake")]

example : (ask b build "Rules.lean").evidence.map (fun c => (c.map (·.subject)).tail) =
    [["core", "ci"], ["mutant:pair", "nightly"]] := by decide +kernel

end Example

#print axioms ask_whole
#print axioms trusts_exact

end Mitos.Sketch
