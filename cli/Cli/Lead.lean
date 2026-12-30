module

public import Cli.Apart
public import Cli.Code
public import Mitos.Leads

public section

/-!
# `mitos ask A --to B`: whether one thing leads to another, and how
-/

namespace Cli
open Mitos

structure Led where
  asked : String
  goal : String
  result : Leads
  start : State
  back : Bool
  /-- What a `NO` is not about. -/
  limits : List String
  /-- What is general on the way, or nothing. -/
  through : String := ""

/-- The holes that can have a link of a name that fits a pattern and that nobody listed. -/
def Wired.more (w : Wired) (asked : String) (q : Query) : List Hole := if asked.contains '*' then w.unlisted q else []

/-- What is said, before it has its words. `Cli/Proofs/Lead.lean` proves that a `NO` is one in the code. -/
def Wired.decide (w : Wired) (asked goal : String) (A B : List State) (back : Bool) : Option Leads :=
  let q := w.query back
  let a := w.asks A B back (asked.contains '*')
  leads w.graph a.query a.starts a.goals (w.more asked q).isEmpty (w.more goal q.flip).isEmpty

/-- What the readers say of names that somebody can use without a trace. It belongs to a `NO` about them, as it does to the list of their users. -/
def Wired.notes (w : Wired) (used : List State) : List String :=
  let all := unique (used.filterMap fun s => w.note s true true)
  all.take 3 ++ if all.length > 3 then [s!"The same holds for {all.length - 3} more of these names."] else []

/-- How one of `A` leads to one of `B`. A name with a `*` stands for all that it fits, also for names that nobody listed. -/
def Wired.lead (w : Wired) (asked goal : String) (A B : List State) (back : Bool) : IO Led := do
  let q := w.query back
  let ⟨own, starts, _⟩ := w.asks A B back (asked.contains '*')
  let some r := w.decide asked goal A B back | throw (.userError "the search did not pass its check")
  let r : Leads := match r with | .unknown near far => .unknown (near ++ w.more asked q) (far ++ w.more goal q.flip) | r => r
  -- The first step says where the way begins.
  let start := match r with
    | .way t steps => match steps.head? with
      | some (u, l) => (starts.find? fun s => own.wires.any fun x =>
          x.rel == l.rel && x.source == s.point && x.target == u.point && l.near (if x.back then .dst else .src) == s.name).getD t
      | none => t
    | _ => A.headD ⟨"", asked⟩
  -- The end of a name is enough in a question, so the answer says what it was.
  let whole (name : String) : List State → String
    | [s] => if name.contains '*' then name else s!"{s.point} {s.name}"
    | _ => name
  let r : Leads := match r with | .way t steps => .way (shownState t) (steps.map fun (s, l) => (shownState s, l)) | r => r
  return { asked := whole asked A, goal := whole goal B, result := r, start := shownState start, back, limits := w.config.notFollowed.toList ++ w.notes (if back then A else B)
           through := match r with | .way _ steps => w.general (steps.map (·.1)) | _ => "" }

def Led.code (l : Led) (w : Wired) (root : String) : IO Code := match l.result with
  | .way _ steps => codeOf root w.spans (steps.map (·.2.place.path))
  | _ => pure {}

def Led.exit (l : Led) : UInt32 := match l.result with | .unknown .. => 3 | _ => 0

def Led.text (l : Led) (c : Code) (limit : Nat) : String :=
  let cut (hs : List Hole) := let ls := alike (unique (hs.map (·.why))); (ls.take limit).map ("  ? " ++ ·) ++
    if ls.length > limit then [s!"  … and {ls.length - limit} more (--all)"] else []
  let backwards := if l.back then "backwards " else ""
  "\n".intercalate <| match l.result with
    | .way t steps => s!"YES: {l.start.point} {l.start.name} leads to {t.point} {t.name} in {many steps.length "step"}{if l.back then ", backwards" else ""}." ::
        (if l.through == "" then [] else [s!"This way goes through {l.through}."]) ++
        steps.map fun (s, k) => s!"  {s.name}  {k.place.text}" ++ (c.line k.place).elim "" ("\n      " ++ ·)
    | .no given => ["NO" ++ givenText (unique (given.flatMap (·.who))), s!"No link leads {backwards}from {l.asked} to {l.goal}, however far."] ++ l.limits
    | .unknown near far => s!"OPEN: no way {backwards}from {l.asked} to {l.goal} is known, and there can be one." ::
        "Not known after the start:" :: cut near ++ "Not known before the end:" :: cut far

def Led.json (l : Led) : Lean.Json :=
  let s (s : State) : Lean.Json := .mkObj [("kind", s.point), ("name", s.name)]
  let strs (xs : List String) : Lean.Json := .arr ((unique xs).map Lean.Json.str).toArray
  .mkObj <| ("complete", l.exit == 0) :: match l.result with
    | .way t steps => [("leads", "yes"), ("through", if l.through == "" then .null else l.through), ("start", s l.start), ("end", s t),
        ("way", .arr (steps.map fun (u, k) => .mkObj [("rel", k.rel), ("to", s u), ("at", k.at_)]).toArray)]
    | .no given => [("leads", "no"), ("given", strs (given.flatMap (·.who))), ("not_followed", strs l.limits)]
    | .unknown near far => [("leads", "unknown"), ("open_because", strs ((near ++ far).map (·.why)))]

end Cli
