module

public import Cli.Codec
public import Cli.Found.Line
public import Cli.Sealed

public section

/-!
# What a reader found, as it is kept

A reader prints JSON. That is read once, and then the facts are kept as a table, which is smaller and faster to load. `Facts.load_save` proves that the
table has the same facts.
-/

namespace Cli
open Codec

def joinPlace : String × Nat → String | (p, 0) => p | (p, n) => s!"{p}:{n}"

/-- `a.go:7` as `a.go` and 7. Many places have one path. Line 0 is for a place that is not written like this. -/
def cutPlace (s : String) : String × Nat :=
  let cut := match (s.splitOn ":").reverse with
    | n :: path@(_ :: _) => (":".intercalate path.reverse, n.toNat?.getD 0)
    | _ => (s, 0)
  if joinPlace cut = s then cut else (s, 0)

theorem join_cut (s : String) : joinPlace (cutPlace s) = s := by
  have keep (c : String × Nat) : joinPlace (if joinPlace c = s then c else (s, 0)) = s := by split; assumption; rfl
  exact keep _

#guard cutPlace "a/b.go:7" == ("a/b.go", 7)
#guard ["a.go", "", "a:b", "a.go:07", "a:0", "a:3:4"].map cutPlace == [("a.go", 0), ("", 0), ("a:b", 0), ("a.go:07", 0), ("a:0", 0), ("a:3", 4)]

namespace Kept

@[inline] def place : Codec String := (pair text nat).of cutPlace joinPlace join_cut
@[inline] def texts : Codec (List String) := list text

@[inline] def link : Codec Mitos.Link :=
  (pair text (pair text (pair text place))).of (fun l => (l.rel, l.src, l.dst, l.at_)) (fun (a, b, c, d) => ⟨a, b, c, d⟩) fun _ => rfl

@[inline] def region : Codec Mitos.Region :=
  (either unit (either text text)).of (fun | .any => .inl () | .name n => .inr (.inl n) | .group g => .inr (.inr g))
    (fun | .inl _ => .any | .inr (.inl n) => .name n | .inr (.inr g) => .group g) (by intro r; cases r <;> rfl)

@[inline] def hole : Codec Mitos.Hole :=
  (pair text (pair region (pair region text))).of (fun h => (h.rel, h.src, h.dst, h.why)) (fun (a, b, c, d) => ⟨a, b, c, d⟩) fun _ => rfl

@[inline] def span : Codec Span :=
  (pair text (pair text (pair nat (pair nat text)))).of (fun s => (s.name, s.file, s.first, s.last, s.of)) (fun (a, b, c, d, e) => ⟨a, b, c, d, e⟩) fun _ => rfl

def group : Codec GroupLine :=
  (pair text (pair (option texts) (pair (option texts) (pair bool (pair (option texts) (pair (option texts) (pair bool (pair bool (option text))))))))).of
    (fun g => (g.name, g.under, g.files, g.registered, g.names, g.words, g.loosely, g.own, g.of)) (fun (a, b, c, d, e, f, g, h, i) => ⟨a, b, c, d, e, f, g, h, i⟩) fun _ => rfl

def question : Codec Question :=
  (either text (either text (either (pair text texts) (either text (either text (either (pair texts text) text)))))).of
    (fun
      | .file p => .inl p
      | .there p => .inr (.inl p)
      | .folder p es => .inr (.inr (.inl (p, es)))
      | .real p => .inr (.inr (.inr (.inl p)))
      | .variable n => .inr (.inr (.inr (.inr (.inl n))))
      | .command r d => .inr (.inr (.inr (.inr (.inr (.inl (r, d))))))
      | .beside p => .inr (.inr (.inr (.inr (.inr (.inr p))))))
    (fun
      | .inl p => .file p
      | .inr (.inl p) => .there p
      | .inr (.inr (.inl (p, es))) => .folder p es
      | .inr (.inr (.inr (.inl p))) => .real p
      | .inr (.inr (.inr (.inr (.inl n)))) => .variable n
      | .inr (.inr (.inr (.inr (.inr (.inl (r, d)))))) => .command r d
      | .inr (.inr (.inr (.inr (.inr (.inr p))))) => .beside p)
    (by intro q; cases q <;> rfl)

def answer : Codec UInt64 := nat.of (·.toNat) (·.toUInt64) (by simp)

/-- The kinds that are most of all lines come first, since they take the fewest bytes then. A new kind of fact, or a new field of one, does not compile until
it has its place here. -/
def fact : Codec Fact :=
  (either (pair text link) (either (pair text hole) (either (pair text (pair text (pair text (pair (option text) (pair (option text) (pair bool (option span)))))))
    (either (pair text (pair text text)) (either group (either (pair text texts) (either text (either (pair text text) (either texts (either (pair text (pair texts texts)) (either (pair (option text) question) (either (pair text (pair texts (pair bool bool))) (either (pair texts texts) text))))))))))))).of
    (fun
      | .link u l => .inl (u, l)
      | .hole u h => .inr (.inl (u, h))
      | .name u r n f o g s => .inr (.inr (.inl (u, r, n, f, o, g, s)))
      | .read u r w => .inr (.inr (.inr (.inl (u, r, w))))
      | .group g => .inr (.inr (.inr (.inr (.inl g))))
      | .apart w ns => .inr (.inr (.inr (.inr (.inr (.inl (w, ns))))))
      | .call j => .inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))
      | .lostCall t w => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (t, w))))))))
      | .files r => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl r))))))))
      | .program n r w => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (n, r, w))))))))))
      | .asked u q => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (u, q)))))))))))
      | .unless s hs d o => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (s, hs, d, o))))))))))))
      | .alone r a => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, a)))))))))))))
      | .resolves b => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr b)))))))))))))
    (fun
      | .inl (u, l) => .link u l
      | .inr (.inl (u, h)) => .hole u h
      | .inr (.inr (.inl (u, r, n, f, o, g, s))) => .name u r n f o g s
      | .inr (.inr (.inr (.inl (u, r, w)))) => .read u r w
      | .inr (.inr (.inr (.inr (.inl g)))) => .group g
      | .inr (.inr (.inr (.inr (.inr (.inl (w, ns)))))) => .apart w ns
      | .inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))) => .call j
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (t, w)))))))) => .lostCall t w
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl r)))))))) => .files r
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (n, r, w)))))))))) => .program n r w
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (u, q))))))))))) => .asked u q
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (s, hs, d, o)))))))))))) => .unless s hs d o
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, a))))))))))))) => .alone r a
      | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr b)))))))))))) => .resolves b)
    (by intro f; cases f <;> rfl)

/-- It changes with each change of a file that says how the table is written. A table of another version is never read as one of this. -/
def version : UInt64 := hash [include_str "Kept.lean", include_str "Line.lean", include_str "Basic.lean", include_str ".." / "Asked.lean", include_str ".." / "Codec.lean"]

end Kept

/-- What is kept of one reader: each question with the hash of its answer, and what it found. -/
structure Snapshot where
  asked : List (Question × UInt64) := []
  facts : List Fact
  deriving DecidableEq

def Kept.snapshot : Codec Snapshot :=
  (pair (list (pair question answer)) (list fact)).of (fun s => (s.asked, s.facts)) (fun (a, f) => ⟨a, f⟩) fun _ => rfl

def Snapshot.save (s : Snapshot) : ByteArray := Sealed.close (encode Kept.snapshot s)
def Snapshot.load (b : ByteArray) : Option Snapshot := (Sealed.open? b).bind (decode Kept.snapshot)

/-- **What is kept is what the reader said**: the same facts in the same order. That the reader is right, and that its JSON is read right, is not said here. -/
theorem Snapshot.load_save (s : Snapshot) : load (save s) = some s := by
  rw [load, save, Sealed.open?_iff.2 rfl, Option.bind_some, decode_encode]

/-- info: 'Cli.Snapshot.load_save' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Snapshot.load_save

end Cli
