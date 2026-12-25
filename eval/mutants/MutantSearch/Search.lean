module

public import MutantSearch.Props
-- The generated program imports it, so a build of the search builds it too.
public import Mitos.Impl.Rules.Types

/-!
The counterexample search of `mitos-refute` (#1084) and the `Refute.lean` text it writes.

The search tries small scans in a fixed order, with no seed: 1 to 3 observations over the small
universe `u1`, each with nothing skipped and with one unknown file skipped, then over the larger `u2`.
At each input it evaluates `falsify` (`MutantSearch.Props`) on the programs it was given. `mitos-refute`
compiles nothing: it writes the mutated `Mitos/Impl/Rules/Index.lean` and `Resolve.lean` as one file, with
an import of this module and a `main` that calls `run`, and runs that file with `lean --run`. The `Refute.lean` it writes is a hint for the comparator, which stays the judge.
-/

@[expose] public section

namespace MutantSearch
open Mitos Mitos.Rules Mitos.Rules.Examples
open Mitos.Run (Placed)

/-- An observation of `Mitos.Rules.Examples`, and the text that names it there. `extra` is the text of
the fields that `placed` changes in it. -/
structure Base where
  text   : String
  extra  : String := ""
  placed : Placed

def small : List Base :=
  [⟨"needDb", "", needDb⟩, ⟨"haveDb", "", haveDb⟩, ⟨"bindDb 1 \"deploy\"", "", bindDb 1 "deploy"⟩,
    ⟨"orders", "", orders⟩]

/-- The same, each under an identity that the first ones do not have. The last has the first one's
name under another kind. -/
def other : List Base :=
  [("needDb", needDb, "env", "LOG"), ("bindDb 1 \"deploy\"", bindDb 1 "deploy", "env", "LOG"),
    ("orders", orders, "svc", "mail"), ("haveDb", haveDb, "npm", "DB")].map fun (t, p, k, n) =>
      ⟨t, s!", ident := some ⟨{k.quote}, {n.quote}⟩", { p with ident := some ⟨k, n⟩ }⟩

/-- What an observation of a scan may be, how many scopes it may have, and what the scan may have
skipped. -/
structure Universe where
  bases  : List Base
  scopes : Nat
  skips  : List (List Skip)

def skipList : List (List Skip) := [[], [⟨"x", none, none, none⟩]]

def u1 : Universe := ⟨small, 1, skipList⟩

/-- `u1` has tried the skipped file, so this one stays small enough to run to its end. -/
def u2 : Universe := ⟨small ++ other, 2, [[]]⟩

def maxLen : Nat := 3

def repoList : List String := ["a", "b"]

def originList : List Assumption := [.extractor "x", .ai "g"]

def scopeList : List Scope := [.runtime, .dev]

def Universe.width (u : Universe) : Nat :=
  u.bases.length * repoList.length * originList.length * u.scopes

/-- An observation of a scan, with its base. -/
structure Item where
  base   : Base
  placed : Placed

/-- The observation with id `id` for option `o < u.width`. The digits of `o`, least significant first,
pick the scope, the origin, the repository and the base. -/
def Universe.item (u : Universe) (id o : Nat) : Item :=
  let sc := o % u.scopes
  let o := o / u.scopes
  let og := o % originList.length
  let o := o / originList.length
  let rp := o % repoList.length
  let b := u.bases.getD (o / repoList.length) ⟨"needDb", "", needDb⟩
  { base := b
    placed := { b.placed with
      id, repo := repoList.getD rp "a", origin := originList.getD og (.extractor "x")
      scope := scopeList.getD sc .runtime } }

def Universe.size (u : Universe) (len : Nat) : Nat := u.width ^ len * u.skips.length

/-- What input `n < u.size len` of length `len` holds: observation `j` has id `j` and takes digit `j` of
`n / u.skips.length` in base `u.width`, the first the most significant. -/
def Universe.items (u : Universe) (len n : Nat) : List Item :=
  (List.range len).map fun j =>
    u.item j (n / u.skips.length / u.width ^ (len - 1 - j) % u.width)

/-- The last digit of `n` says what the scan skipped. -/
def Universe.input (u : Universe) (len n : Nat) : Scan :=
  { placed := (u.items len n).map (·.placed), skipped := u.skips.getD (n % u.skips.length) [] }

theorem Universe.input_ids (u : Universe) (len n : Nat) :
    (u.input len n).placed.map (·.id) = List.range len := by
  simp [Universe.input, Universe.items, Universe.item, Function.comp_def]

/-- Every scan the search tries is well formed: its ids are `0, …, len - 1`. -/
theorem Universe.input_wf (u : Universe) (len n : Nat) : (u.input len n).WellFormed := by
  unfold Scan.WellFormed
  rw [Universe.input_ids]
  exact List.nodup_range

/-- A property the search found false for `R` and `E`, at its `index`-th input (counting from 1). It
carries the proof that the input is well formed and that `falsify` returned the witness, so every
hit refutes its property (`Hit.refutes`). -/
structure Hit (R : Resolver) (E : Edges) where
  target  : Obligation
  items   : List Item
  input   : Scan
  witness : Witness
  index   : Nat
  wf      : input.WellFormed
  falsified : falsify R E input target = some witness

/-- What the `Refute.lean` of a hit states is true: the obligation is false for the programs. -/
theorem Hit.refutes {p : Programs} (h : Hit p.resolve p.edges) : ¬ h.target.Holds p :=
  falsify_refutes h.wf h.falsified

/-- The obligations the search decides. -/
def searched : List Obligation := obligations.filter decides

structure Result (R : Resolver) (E : Edges) where
  /-- The targets found false, in the order asked. -/
  hits    : List (Hit R E)
  /-- The targets not found false, when the search looked for each. -/
  missing : List Obligation
  /-- The first input at which any of `searched` is false, and the first such target. -/
  first   : Option (Hit R E)
  /-- How many inputs it tried. -/
  tried   : Nat

def Result.found {R : Resolver} {E : Edges} (r : Result R E) : List Obligation := r.hits.map (·.target)

/-- The hits in the order of `targets`. Only a search for each target (not `stopAtFirst`) has
targets it missed. -/
def Result.of {R : Resolver} {E : Edges} (targets : List Obligation) (stopAtFirst : Bool) (hits : List (Hit R E))
    (first : Option (Hit R E)) (tried : Nat) : Result R E :=
  { hits := targets.filterMap fun t => hits.find? (·.target == t),
    missing := if stopAtFirst then [] else targets.filter fun t => !hits.any (·.target == t),
    first, tried }

/-- Tries the inputs of `us` in order. With `stopAtFirst`, it stops at the first input where any of
`searched` is false and reports every target of `targets` false there; otherwise it goes on until
each of `targets` has its own first input, or the inputs run out. -/
def search (R : Resolver) (E : Edges) (us : List Universe) (targets : List Obligation) (stopAtFirst : Bool) :
    Result R E := Id.run do
  let mut hits : List (Hit R E) := []
  let mut first : Option (Hit R E) := none
  let mut tried := 0
  for u in us do
    for len in List.range' 1 maxLen do
      for n in [0:u.size len] do
        let open_ := targets.filter fun t => !hits.any (·.target == t)
        if first.isSome && (stopAtFirst || open_.isEmpty) then
          return Result.of targets stopAtFirst hits first tried
        let S := u.input len n
        tried := tried + 1
        let check := if first.isNone then searched else open_
        -- `falsifyWith S fs es t` is `falsify R E S t`, with the findings and the edges computed
        -- once for all targets.
        let fs := R table S .dependency
        let es := E table S
        for t in check do
          match hw : falsifyWith S fs es t with
          | none => pure ()
          | some w =>
            let h : Hit R E := { target := t, items := u.items len n, input := S, witness := w
                                 index := tried, wf := u.input_wf len n, falsified := hw }
            if first.isNone then first := some h
            if targets.contains t && !hits.any (·.target == t) &&
                (!stopAtFirst || (first.map (·.index) == some tried)) then
              hits := hits ++ [h]
  return Result.of targets stopAtFirst hits first tried

/-! ### The `Refute.lean` text -/

def scopeText : Scope → String
  | .runtime => ".runtime"
  | .dev => ".dev"
  | .test => ".test"
  | .build => ".build"

def statusText : Status → String
  | .confirmed => ".confirmed"
  | .inferred => ".inferred"

def originText : Assumption → String
  | .extractor n => s!".extractor {n.quote}"
  | .humanDeclaredOutsideSource n => s!".humanDeclaredOutsideSource {n.quote}"
  | .ai n => s!".ai {n.quote}"

def listText (f : α → String) (l : List α) : String := "[" ++ ", ".intercalate (l.map f) ++ "]"

def optionText (f : α → String) : Option α → String
  | none => "none"
  | some a => s!"some ({f a})"

def itemText (i : Item) : String :=
  s!"\{ {i.base.text} with id := {i.placed.id}, repo := {i.placed.repo.quote}, " ++
    s!"origin := {originText i.placed.origin}, scope := {scopeText i.placed.scope}{i.base.extra} }"

def skipText (k : Skip) : String :=
  s!"⟨{k.repo.quote}, {optionText String.quote k.path}, {optionText (listText String.quote) k.types}⟩"

def inputText (name : String) (is : List Item) (S : Scan) : String :=
  s!"def {name} : Scan :=\n  \{ placed := [" ++ ",\n      ".intercalate (is.map itemText) ++
    s!"]\n    skipped := {listText skipText S.skipped} }\n"

def edgeText (e : Edge) : String :=
  s!"\{ requiringRepo := {e.requiringRepo.quote}, providingRepo := {e.providingRepo.quote}\n" ++
  s!"      ident := ⟨{e.ident.kind.quote}, {e.ident.key.quote}⟩, scope := {scopeText e.scope}\n" ++
  s!"      key := ⟨{e.key.rule.quote}, {listText String.quote e.key.param}, {e.key.support}⟩\n" ++
  s!"      assumes := {listText originText e.assumes}, status := {statusText e.status}\n" ++
  s!"      through := {listText String.quote e.through} }"

/-- The `have` line: what the obligation says of the scan, as `falsify_refutes` reads it. -/
def haveText (input : String) (o : Obligation) (w : Witness) : String :=
  match o, w with
  | .resolve_subjects_exact, _ => s!"h chainTable {input} .dependency chainTable_ok (by decide)"
  | .edges_exact, .edge e => s!"h chainTable {input} chainTable_ok (by decide)\n    {edgeText e}"
  | .edges_exact, .none | .edges_nodup, _ => s!"h chainTable {input} chainTable_ok (by decide)"
  | _, _ => s!"Each.at h .dependency chainTable_ok (S := {input}) (by decide)"

/-- Rewriting with `lookup_eq` takes the hash maps out, and `decide` computes the rest. -/
def theoremText (o : Obligation) (input : String) (w : Witness) : String :=
  s!"theorem {nameOf o} : ¬ Obligation.Holds ⟨resolve, edges, impact⟩ .{nameOf o} := by\n" ++
    s!"  intro h\n  have := {haveText input o w}\n  revert this\n" ++
    "  simp only [edges, edgesOf, resolve, known, index, held, lookup_eq]\n  decide\n"

/-- The `Refute.lean` for `hits`, in the shape of the hand-written ones: one `SN` per distinct input,
one theorem per hit, each closed by `decide`. -/
def refuteText {R : Resolver} {E : Edges} (hits : List (Hit R E)) : String := Id.run do
  let mut inputs : Array String := #[]
  let mut thms : Array String := #[]
  for h in hits do
    let text (n : Nat) := inputText s!"S{n}" h.items h.input
    let i := match (List.range inputs.size).find? fun n => inputs[n]? == some (text n) with
      | some i => i
      | none => inputs.size
    if i == inputs.size then inputs := inputs.push (text i)
    thms := thms.push (theoremText h.target s!"S{i}" h.witness)
  return "import Mitos.Core.Spec.Rules.Examples\nimport Mitos.Core.Spec.Rules.Obligation\n" ++
    "import Mitos.Impl.Rules.Resolve\nimport Mitos.Impl.Rules.Impact\n\nnamespace Mitos.Refute\n" ++
    "open Mitos Mitos.Rules Mitos.Rules.Examples Mitos.Impl.Rules\n\n" ++
    "\n".intercalate inputs.toList ++ "\n" ++ "\n".intercalate thms.toList ++ "\nend Mitos.Refute\n"

/-! ### The program `mitos-refute` runs -/

/-- `run R E [out, mode, name…]`. `mode` is `all` (each named obligation's own first input, over `u1` then
`u2`), `first` (the first input where any target is false, over `u1` then `u2`), or `control` (as
`first` over `u1` only, for the unmutated resolver). It writes `out` when it finds anything and
prints one line per fact, after any message Lean printed while it elaborated the file:
`search: tried N`, `search: first <name> <index>`, `search: found <name> <index>`,
`search: missing <name>`, and `search: undecided <name>` for each obligation asked for that it does not
decide. -/
def run (R : Resolver) (E : Edges) (args : List String) : IO UInt32 := do
  let out :: mode :: names := args
    | IO.eprintln "usage: <run file> <out> all|first|control [<obligation>...]"; return 2
  let mut named : List Obligation := []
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
  let r := search R E us targets stop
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
