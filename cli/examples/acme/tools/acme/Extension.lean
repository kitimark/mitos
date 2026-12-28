module

public import Mitos.Extension

@[expose] public section

open Mitos

/-! What a link means in this company. A reviewer reads this part only. -/

/-- A line `<route> -> <function>` of a `.routes` file, without empty lines and comments. -/
def route (l : String) : Option (String × String) :=
  match l.splitOn " -> " with
  | [r, f] => some (r, f)
  | _ => none

def blank (l : String) : Bool := l == "" || l.startsWith "#"

inductive Means (i : Input) : Fact → Prop where
  /-- `b.Publish("t", …)` publishes to t. -/
  | publishes (c : Call) (t : String) (rest : List Arg) : c ∈ i.calls → c.callee = "bus.Client.Publish" →
      c.args = .text t :: rest → Means i ⟨"publishes", c.caller, t, c.place⟩
  /-- `b.Subscribe("t", f)` lets f handle t. -/
  | handles (c : Call) (t f : String) : c ∈ i.calls → c.callee = "bus.Client.Subscribe" →
      c.args = [.text t, .name f] → Means i ⟨"handles", f, t, c.place⟩
  | runs (f : File) (l r c : String) (n : Nat) : f ∈ i.files → (l, n) ∈ (f.text.splitOn "\n").zipIdx 1 → blank l = false →
      route l = some (r, c) → Means i ⟨"runs", r, c, ⟨f.path, n⟩⟩

/-! How it is read, and the proof. -/

def ofCall (c : Call) : List Fact × List Gap :=
  let at_ := s!"{c.place.path}:{c.place.line}"
  if c.callee = "bus.Client.Publish" then
    match c.args with
    | .text t :: _ => ([⟨"publishes", c.caller, t, c.place⟩], [])
    | _ => ([], [⟨"publishes", some c.caller, none, s!"{at_} publishes to a topic that is computed"⟩])
  else if c.callee = "bus.Client.Subscribe" then
    match c.args with
    | [.text t, .name f] => ([⟨"handles", f, t, c.place⟩], [])
    | _ => ([], [⟨"handles", none, none, s!"{at_} subscribes in a way that is not read"⟩])
  else ([], [])

def ofLine (f : File) (l : String) (n : Nat) : List Fact × List Gap :=
  if blank l then ([], []) else
    match route l with
    | some (r, c) => ([⟨"runs", r, c, ⟨f.path, n⟩⟩], [])
    | none => ([], [⟨"runs", none, none, s!"{f.path}:{n} has a line that is no route: {l}"⟩])

def parts (i : Input) : List (List Fact × List Gap) :=
  i.calls.map ofCall ++ i.files.flatMap fun f => ((f.text.splitOn "\n").zipIdx 1).map fun (l, n) => ofLine f l n

def extension : Proved where
  name := "acme"
  files := ["**/*.routes"]
  calls := ["bus.Client.Publish", "bus.Client.Subscribe"]
  rels := ["publishes", "handles", "runs"]
  newCode := false
  read i := ⟨(parts i).flatMap (·.1), (parts i).flatMap (·.2)⟩
  Means := Means
  sound := by
    intro i f hf
    simp only [parts, List.flatMap_append, List.mem_append, List.mem_flatMap, List.mem_map] at hf
    rcases hf with ⟨_, ⟨c, hc, rfl⟩, h⟩ | ⟨_, ⟨g, hg, ⟨l, n⟩, hl, rfl⟩, h⟩
    · unfold ofCall at h
      split at h
      · split at h <;> simp at h
        subst h; exact .publishes c _ _ hc ‹_› ‹_›
      · split at h
        · split at h <;> simp at h
          subst h; exact .handles c _ _ hc ‹_› ‹_›
        · simp at h
    · unfold ofLine at h
      split at h
      · simp at h
      · split at h <;> simp at h
        subst h; exact .runs g l _ _ n hg hl (by simpa using ‹¬ blank l = true›) ‹_›
  complete := by
    intro i f hf
    left
    simp only [parts, List.flatMap_append, List.mem_append, List.mem_flatMap, List.mem_map]
    cases hf with
    | publishes c t rest hc hn ha => exact .inl ⟨_, ⟨c, hc, rfl⟩, by simp [ofCall, hn, ha]⟩
    | handles c t f hc hn ha => exact .inl ⟨_, ⟨c, hc, rfl⟩, by simp [ofCall, hn, ha]⟩
    | runs g l r c n hg hl hb hr => exact .inr ⟨_, ⟨g, hg, (l, n), hl, rfl⟩, by simp [ofLine, hb, hr]⟩

def main := extension.main
