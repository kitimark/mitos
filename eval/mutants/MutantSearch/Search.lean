module

public import MutantSearch.Props

/-!
The counterexample search of `mitos-refute` (#1084) and the `Refute.lean` text it writes.

The search tries small fact lists in a fixed order, with no seed: lengths 1 to 3 over the small
universe `u1`, then over the larger `u2`. At each input it evaluates `falsify` (`MutantSearch.Props`)
on the resolver it was given. `mitos-refute` compiles nothing: it writes the mutated
`Mitos/Impl/Resolve.lean` with an import of this module and a `main` that calls `run`, and runs that
file with `lean --run`. The `Refute.lean` it writes is a hint for the comparator, which stays the judge.
-/

@[expose] public section

namespace MutantSearch
open Mitos

/-- How many identities and scopes a fact of the input may take. -/
structure Universe where
  idents : Nat
  scopes : Nat
  deriving Repr

def u1 : Universe := ⟨2, 1⟩

def u2 : Universe := ⟨3, 2⟩

def maxLen : Nat := 3

/-- The identities as (kind, key): the third has the first one's key under another kind. -/
def identList : List (Char × Char) := [('n', 'p'), ('n', 'q'), ('m', 'p')]

def repoList : List Char := ['a', 'b']

def originList : List Assumption := [.extractor "x", .ai "g"]

def scopeList : List Scope := [.runtime, .dev]

def ident (i : Nat) : Identity :=
  let (k, n) := identList.getD i ('n', 'p')
  ⟨String.singleton k, String.singleton n⟩

/-- A requirement, a provision, and a binding to each of the first two identities. -/
def kindList : List FactKind := [.requires, .provides, .binds (ident 0), .binds (ident 1)]

def Universe.width (u : Universe) : Nat :=
  u.idents * kindList.length * repoList.length * originList.length * u.scopes

/-- The fact with id `id` for option `o < u.width`. The digits of `o`, least significant first, pick
the scope, the origin, the repository, the kind and the identity. -/
def Universe.fact (u : Universe) (id o : Nat) : Located :=
  let sc := o % u.scopes
  let o := o / u.scopes
  let og := o % originList.length
  let o := o / originList.length
  let rp := o % repoList.length
  let o := o / repoList.length
  let kd := o % kindList.length
  let ix := o / kindList.length
  { id, repo := String.singleton (repoList.getD rp 'a'), rev := "", path := "",
    origin := originList.getD og (.extractor "x"),
    fact := { kind := kindList.getD kd .requires, ident := ident ix, span := ⟨0, 0⟩,
              scope := scopeList.getD sc .runtime } }

/-- Input `n < u.width ^ len` of length `len`: fact `j` has id `j` and takes digit `j` of `n` in base
`u.width`, the first fact the most significant. -/
def Universe.input (u : Universe) (len n : Nat) : List Located :=
  (List.range len).map fun j => u.fact j (n / u.width ^ (len - 1 - j) % u.width)

theorem Universe.input_ids (u : Universe) (len n : Nat) :
    (u.input len n).map (·.id) = List.range len := by
  simp [Universe.input, Universe.fact, Function.comp_def]

/-- Every input the search tries is well formed: its ids are `0, …, len - 1`. -/
theorem Universe.input_wf (u : Universe) (len n : Nat) : WellFormed (u.input len n) := by
  unfold WellFormed
  rw [Universe.input_ids]
  exact List.nodup_range

/-- A property the search found false for `R`, at its `index`-th input (counting from 1). It
carries the proof that the input is well formed and that `falsify` returned the witness, so every
hit refutes its property (`Hit.refutes`). -/
structure Hit (R : Resolver) where
  target  : Spec.Obligation
  input   : List Located
  witness : Witness
  index   : Nat
  wf      : WellFormed input
  falsified : falsify R input target = some witness

/-- What the `Refute.lean` of a hit states is true: the obligation is false for `R`. -/
theorem Hit.refutes {p : Spec.Programs} (h : Hit p.resolve) : ¬ h.target.Holds p :=
  falsify_refutes h.wf h.falsified

/-- The obligations the search decides. -/
def searched : List Spec.Obligation := obligations.filter decides

structure Result (R : Resolver) where
  /-- The targets found false, in the order asked. -/
  hits    : List (Hit R)
  /-- The targets not found false, when the search looked for each. -/
  missing : List Spec.Obligation
  /-- The first input at which any of `searched` is false, and the first such target. -/
  first   : Option (Hit R)
  /-- How many inputs it tried. -/
  tried   : Nat

def Result.found {R : Resolver} (r : Result R) : List Spec.Obligation := r.hits.map (·.target)

/-- The hits in the order of `targets`. Only a search for each target (not `stopAtFirst`) has
targets it missed. -/
def Result.of {R : Resolver} (targets : List Spec.Obligation) (stopAtFirst : Bool) (hits : List (Hit R))
    (first : Option (Hit R)) (tried : Nat) : Result R :=
  { hits := targets.filterMap fun t => hits.find? (·.target == t),
    missing := if stopAtFirst then [] else targets.filter fun t => !hits.any (·.target == t),
    first, tried }

/-- Tries the inputs of `us` in order. With `stopAtFirst`, it stops at the first input where any of
`searched` is false and reports every target of `targets` false there; otherwise it goes on until
each of `targets` has its own first input, or the inputs run out. -/
def search (R : Resolver) (us : List Universe) (targets : List Spec.Obligation) (stopAtFirst : Bool) :
    Result R := Id.run do
  let mut hits : List (Hit R) := []
  let mut first : Option (Hit R) := none
  let mut tried := 0
  for u in us do
    for len in List.range' 1 maxLen do
      for n in [0:u.width ^ len] do
        let open_ := targets.filter fun t => !hits.any (·.target == t)
        if first.isSome && (stopAtFirst || open_.isEmpty) then
          return Result.of targets stopAtFirst hits first tried
        let fs := u.input len n
        tried := tried + 1
        let check := if first.isNone then searched else open_
        -- `falsifyWith fs res ds t` is `falsify R fs t`, with `R fs` and `derivations fs`
        -- computed once for all targets.
        let res := R fs
        let ds := derivations fs
        for t in check do
          match hw : falsifyWith fs res ds t with
          | none => pure ()
          | some w =>
            let h : Hit R := { target := t, input := fs, witness := w, index := tried,
                               wf := u.input_wf len n, falsified := hw }
            if first.isNone then first := some h
            if targets.contains t && !hits.any (·.target == t) &&
                (!stopAtFirst || (first.map (·.index) == some tried)) then
              hits := hits ++ [h]
  return Result.of targets stopAtFirst hits first tried

/-! ### The `Refute.lean` text -/

def strText (s : String) : String :=
  "(strNoLiterals [" ++ ", ".intercalate (s.toList.map Char.quote) ++ "])"

def identText (i : Identity) : String := s!"⟨{strText i.kind}, {strText i.key}⟩"

def kindText : FactKind → String
  | .provides => ".provides"
  | .requires => ".requires"
  | .binds i => s!"(.binds {identText i})"

def scopeText : Scope → String
  | .runtime => ".runtime"
  | .dev => ".dev"
  | .test => ".test"
  | .build => ".build"

def originText : Assumption → String
  | .extractor n => s!"(.extractor {strText n})"
  | .humanDeclaredOutsideSource n => s!"(.humanDeclaredOutsideSource {strText n})"
  | .ai n => s!"(.ai {strText n})"

/-- One fact of an input, from column 3. A field on a continuation line starts in the column of the
first field of its braces, as Lean's parser of a structure instance wants it. -/
def locText (l : Located) : String :=
  s!"\{ id := {l.id}, repo := {strText l.repo}, rev := {strText l.rev}, path := {strText l.path},\n" ++
  s!"     origin := {originText l.origin},\n" ++
  s!"     fact := \{ kind := {kindText l.fact.kind}, ident := {identText l.fact.ident},\n" ++
  s!"               span := ⟨{l.fact.span.start}, {l.fact.span.len}⟩, scope := {scopeText l.fact.scope} } }"

def inputText (name : String) (fs : List Located) : String :=
  s!"def {name} : List Located :=\n  [" ++ ",\n   ".intercalate (fs.map locText) ++ "]\n"

/-- The `have` line: `fs`, the well-formedness proof, then `i` for `UnresolvedExact`. -/
def haveText (fsName : String) : Witness → String
  | .none => s!"  have := h {fsName} (by unfold WellFormed; decide)"
  | .id i => s!"  have := h {fsName} (by unfold WellFormed; decide) {i}"

def theoremText (o : Spec.Obligation) (fsName : String) (w : Witness) : String :=
  s!"theorem {nameOf o} : ¬ Spec.Obligation.Holds ⟨Impl.resolve, Impl.impact⟩ .{nameOf o} := by\n  intro h\n{haveText fsName w}\n" ++
    "  revert this\n  decide\n"

/-- The `Refute.lean` for `hits`, in the shape of the hand-written ones: one `fsN` per distinct input,
one theorem per hit, each closed by `decide`. -/
def refuteText {R : Resolver} (hits : List (Hit R)) : String := Id.run do
  let mut inputs : Array (List Located) := #[]
  let mut thms : Array String := #[]
  for h in hits do
    let i := match inputs.findIdx? (· == h.input) with
      | some i => i
      | none => inputs.size
    if i == inputs.size then inputs := inputs.push h.input
    thms := thms.push (theoremText h.target s!"fs{i}" h.witness)
  let defs := (inputs.toList.zipIdx.map fun (fs, i) => inputText s!"fs{i}" fs)
  return "import Mitos.Core.Spec.Obligation\nimport Mitos.Impl.Resolve\nimport Mitos.Impl.Impact\n\nnamespace Mitos.Refute\nopen Mitos\n\n" ++
    "def strNoLiterals (cs : List Char) : String := String.ofList cs\n\n" ++
    "\n".intercalate defs ++ "\n" ++ "\n".intercalate thms.toList ++ "\nend Mitos.Refute\n"

/-! ### The program `mitos-refute` runs -/

/-- `run R [out, mode, name…]`. `mode` is `all` (each named obligation's own first input, over `u1` then
`u2`), `first` (the first input where any target is false, over `u1` then `u2`), or `control` (as
`first` over `u1` only, for the unmutated resolver). It writes `out` when it finds anything and
prints one line per fact, after any message Lean printed while it elaborated the file:
`search: tried N`, `search: first <name> <index>`, `search: found <name> <index>`,
`search: missing <name>`, and `search: undecided <name>` for each obligation asked for that it does not
decide. -/
def run (R : Resolver) (args : List String) : IO UInt32 := do
  let out :: mode :: names := args
    | IO.eprintln "usage: <run file> <out> all|first|control [<obligation>...]"; return 2
  let mut named : List Spec.Obligation := []
  for n in names do
    match ofName? n with
    | some o => named := named ++ [o]
    | none => IO.eprintln s!"not an obligation: {n}"; return 2
  let (us, stop) ← match mode with
    | "all" => pure ([u1, u2], false)
    | "first" => pure ([u1, u2], true)
    | "control" => pure ([u1], true)
    | m => do IO.eprintln s!"unknown mode {m}"; return 2
  let targets := if mode == "all" then named.filter decides else searched
  let r := search R us targets stop
  IO.println s!"search: tried {r.tried}"
  let asked := match mode with | "all" => named | "control" => obligations | _ => []
  for o in asked.filter (!decides ·) do
    IO.println s!"search: undecided {nameOf o}"
  if let some h := r.first then IO.println s!"search: first {nameOf h.target} {h.index}"
  for h in r.hits do IO.println s!"search: found {nameOf h.target} {h.index}"
  for t in r.missing do IO.println s!"search: missing {nameOf t}"
  unless r.hits.isEmpty || mode == "control" do IO.FS.writeFile out (refuteText r.hits)
  return 0

end MutantSearch
