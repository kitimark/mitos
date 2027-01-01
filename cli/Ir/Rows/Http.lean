module

public import Cli.Route
import all Cli.Route
public import Ir.Mean

public section

/-!
# The name of an HTTP operation, from what is known of its texts

A client has an address, as pieces with a part that is not known between each two of them: `["/users/", ""]` is `"/users/" + id`. `client` gives the operation, and
`client_named` says what the name means: **each address that the program can make asks for something that the name takes**, or there is no name and the place is open.

Assumed, as in `readers/README.md` (Names of HTTP operations), and written as `Part` and `Base`: a value that stands alone between two `/` is one part of the path, and
one that stands in front of a `/` ends where a part ends.
-/

namespace Ir.Rows.Http
open Cli.Route

/-! ### What a server sees of an address. All proofs rest on this. -/

def hex (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48) else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87) else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55) else none
def bytes : List Char → List UInt8
  | '%' :: a :: b :: r => match hex a, hex b with
    | some x, some y => (x * 16 + y).toUInt8 :: bytes r
    | _, _ => 37 :: bytes (a :: b :: r)
  | c :: r => (String.singleton c).toUTF8.toList ++ bytes r
  | [] => []
/-- `a%3Ab` is `a:b`. What is no text after that stays as it is written. -/
def decode (s : List Char) : String := (String.fromUTF8? ⟨(bytes s).toArray⟩).getD (String.ofList s)

def stop (c : Char) : Bool := c == '?' || c == '#'
/-- Without the query. -/
@[expose] def cut (s : List Char) : List Char := s.takeWhile (!stop ·)
@[expose] def split : List Char → List (List Char)
  | [] => [[]]
  | '/' :: r => [] :: split r
  | c :: r => match split r with
    | p :: ps => (c :: p) :: ps
    | [] => [[c]]
/-- The parts of a path, from behind its first `/`. -/
@[expose] def parts (t : List Char) : List String := (split (cut t)).map decode

/-- What stands behind the scheme and the host, if the address has a host. -/
@[expose] def behindHost (s : List Char) : Option (List Char) :=
  let host (n : Nat) := some ((s.drop n).dropWhile (· != '/'))
  if "http://".toList.isPrefixOf s then host 7 else if "https://".toList.isPrefixOf s then host 8 else if "//".toList.isPrefixOf s then host 2 else none
/-- The parts that a server gets for this address. `folder`: where the page is that asks. -/
@[expose] def asked (folder : List String) (s : List Char) : List String :=
  match (behindHost s).getD s with
  | '/' :: t => parts t
  | [] => if (behindHost s).isSome then [""] else folder ++ [""]
  | t => if (behindHost s).isSome then [""] else folder ++ parts t

/-! ### An address of which something is known -/

/-- `none` is a part that is not known. -/
abbrev Known := List (Option Char)
@[expose] def known : List String → Known
  | [] => []
  | [p] => p.toList.map some
  | p :: ps => p.toList.map some ++ none :: known ps

/-- A value that is one part of a path, or some of one. -/
@[expose] def Part (x : List Char) : Prop := (∀ c ∈ x, c ≠ '/' ∧ stop c = false) ∧ decode x ≠ ""
/-- A value in front of a `/`: a host, a folder, both or nothing. -/
@[expose] def Base (folder : List String) (x : List Char) : Prop := ∃ front, ∀ t, asked folder (x ++ '/' :: t) = front ++ parts t

/-- `s` is this address with a part for each value that is not known. -/
inductive Fills : Known → List Char → Prop
  | nil : Fills [] []
  | char {c k s} : Fills k s → Fills (some c :: k) (c :: s)
  | part {x k s} : Part x → Fills k s → Fills (none :: k) (x ++ s)

/-- All addresses that these pieces can be. The first value is a base if a `/` is behind it. -/
inductive Makes (folder : List String) : Known → List Char → Prop
  | fills {k s} : (∀ t, k ≠ none :: some '/' :: t) → Fills k s → Makes folder k s
  | base {x k s} : Base folder x → Fills k s → Makes folder (none :: some '/' :: k) (x ++ '/' :: s)

@[expose] def cutK (k : Known) : Known := k.takeWhile fun | some c => !stop c | none => true
@[expose] def splitK : Known → List Known
  | [] => [[]]
  | some '/' :: r => [] :: splitK r
  | c :: r => match splitK r with
    | p :: ps => (c :: p) :: ps
    | [] => [[c]]

/-- Signs that no name has. -/
def strange (c : Char) : Bool := "{}*/?#\\ ".toList.contains c || c.toNat < 33
/-- One part of the path. `.` and `..` change the path, so they have no name. -/
@[expose] def seg (k : Known) : Option Seg :=
  if k = [none] then some .any
  else if k.all (·.isSome) then
    let s := decode (k.filterMap id)
    if s = "." ∨ s = ".." ∨ s.toList.any strange = true then none else some (.text s)
  else none
@[expose] def path : List Known → Option Path
  | [] => some .done
  | k :: ks => do let s ← seg k; let p ← path ks; return .part s p
/-- Only the last part can be empty. -/
@[expose] def plain : List Known → Bool
  | [] => true
  | [_] => true
  | k :: ks => !k.isEmpty && plain ks

@[expose] def named (method : String) (front : Bool) (k : Known) : Option Op :=
  let ps := splitK (cutK k)
  if plain ps then (path ps).bind fun p => if p.texts.isEmpty && (front || p != .part (.text "") .done) then none else some { method := some method, prefixed := front, path := p } else none

@[expose] def afterHost (k : Known) : Option Known :=
  let host (n : Nat) := some ((k.drop n).dropWhile (· != some '/'))
  let starts (p : String) := (p.toList.map some).isPrefixOf k
  if starts "http://" then host 7 else if starts "https://" then host 8 else none
/-- The operation that a client asks for, or nothing if the address is not known well enough. -/
@[expose] def client (method : String) (k : Known) : Option Op :=
  match afterHost k with
  | some (some '/' :: t) => named method true t       -- the host can be a server of somebody else
  | some _ => none
  | none => match k with
    | some '/' :: some '/' :: _ => none
    | some '/' :: t => named method false t
    | none :: some '/' :: t => named method true t
    | none :: _ | [] => none
    | k => if (k.takeWhile (· != some '/')).any (fun c => c == none || c == some ':') then none else named method true k

/-! ### The proof -/

theorem Fills.append {a b s t} (h : Fills a s) (g : Fills b t) : Fills (a ++ b) (s ++ t) := by
  induction h with
  | nil => exact g
  | char _ ih => exact .char ih
  | part p _ ih => rw [List.append_assoc]; exact .part p ih

theorem cut_append {x s : List Char} (h : ∀ c ∈ x, stop c = false) : cut (x ++ s) = x ++ cut s := by
  induction x with
  | nil => rfl
  | cons c x ih => simp [cut, h c (by simp)]; exact ih fun c hc => h c (by simp [hc])

theorem Fills.cut {k s} (h : Fills k s) : Fills (cutK k) (Http.cut s) := by
  induction h with
  | nil => exact .nil
  | @char c k s h ih =>
    by_cases e : stop c = true
    · simp only [cutK, Http.cut, List.takeWhile_cons, e]; exact .nil
    · have e : stop c = false := by simpa using e
      simp only [cutK, Http.cut, List.takeWhile_cons, e]; exact .char ih
  | part p _ ih => rw [cut_append fun c hc => (p.1 c hc).2]; simp only [cutK, List.takeWhile_cons]; exact .part p ih

theorem split_ne (s : List Char) : split s ≠ [] := by
  unfold split; split
  · simp
  · simp
  · split <;> simp
theorem split_slash (r : List Char) : split ('/' :: r) = [] :: split r := by simp [split]
theorem split_char {c : Char} (r : List Char) (h : c ≠ '/') {p ps} (e : split r = p :: ps) : split (c :: r) = (c :: p) :: ps := by
  rw [split.eq_3 _ _ (by simpa using h), e]
theorem split_append {x : List Char} (h : ∀ c ∈ x, c ≠ '/') {s p ps} (e : split s = p :: ps) : split (x ++ s) = (x ++ p) :: ps := by
  induction x with
  | nil => exact e
  | cons c x ih => exact split_char _ (h c (by simp)) (ih fun c hc => h c (by simp [hc]))

/-- The parts of one are the parts of the other. -/
inductive Each : List Known → List (List Char) → Prop
  | nil : Each [] []
  | cons {k s ks ss} : Fills k s → Each ks ss → Each (k :: ks) (s :: ss)

theorem Fills.split {k s} (h : Fills k s) : Each (splitK k) (Http.split s) := by
  induction h with
  | nil => exact .cons .nil .nil
  | @char c k s h ih =>
    by_cases e : c = '/'
    · subst e; rw [split_slash]; simp only [splitK]; exact .cons .nil ih
    · obtain ⟨p, ps, he⟩ := List.exists_cons_of_ne_nil (split_ne s)
      rw [split_char _ e he]
      rw [splitK.eq_3 _ _ (by simpa using e)]
      rw [he] at ih; cases hk : splitK k with
      | nil => rw [hk] at ih; cases ih
      | cons q qs => rw [hk] at ih; cases ih with | cons a b => exact .cons (.char a) b
  | @part x k s p h ih =>
    obtain ⟨q, qs, he⟩ := List.exists_cons_of_ne_nil (split_ne s)
    rw [split_append (fun c hc => (p.1 c hc).1) he]
    rw [splitK.eq_3 _ _ (by simp)]
    rw [he] at ih; cases hk : splitK k with
    | nil => rw [hk] at ih; cases ih
    | cons q qs => rw [hk] at ih; cases ih with | cons a b => exact .cons (.part p a) b

theorem Fills.all {k s} (h : Fills k s) (a : k.all (·.isSome) = true) : k.filterMap id = s := by
  induction h with
  | nil => rfl
  | char _ ih => simp at a; simp [ih (by simpa using a)]
  | part => simp at a

theorem seg_takes {k s g} (h : Fills k s) (e : seg k = some g) : g.takes (decode s) = true := by
  unfold seg at e
  split at e
  · rename_i hk; subst hk; cases e
    cases h with | @part x _ s p h => cases h; simpa [Seg.takes] using p.2
  · split at e
    · rename_i a; simp only at e; split at e
      · cases e
      · cases e; rw [h.all a]; simp [Seg.takes]
    · cases e

theorem path_takes {ks ss p} (h : Each ks ss) (e : path ks = some p) : p.takes (ss.map decode) = true := by
  induction h generalizing p with
  | nil => cases e; rfl
  | cons a _ ih =>
    simp only [path, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨g, hg, q, hq, rfl⟩ := e
    simp [Path.takes, seg_takes a hg, ih hq]

theorem named_takes {m front k o s} (h : Fills k s) (e : named m front k = some o) {xs f} (hx : xs = f ++ parts s) (hf : front = false → f = []) :
    o.takes ⟨m, xs⟩ = true := by
  unfold named at e
  simp only at e
  split at e
  · simp only [Option.bind_eq_some_iff] at e
    obtain ⟨p, hp, e⟩ := e
    split at e
    · cases e
    · cases e
      have t := path_takes h.cut.split hp
      subst hx
      simp only [Op.takes, Option.all_some, BEq.rfl, Bool.true_and]
      cases front with
      | false => simp [hf rfl]; exact t
      | true =>
        have all (f : List String) : p.takesEnd (f ++ parts s) = true := by
          induction f with
          | nil =>
            have t : p.takes (parts s) = true := t
            simp only [List.nil_append]; cases h : parts s with
            | nil => rw [h] at t; simpa [Path.takesEnd] using t
            | cons a b => rw [h] at t; simp [Path.takesEnd, t]
          | cons a f ih => simp [Path.takesEnd, ih]
        simpa using all f
  · cases e

/-- A known start is the start of each address. -/
theorem Fills.start {a : List Char} {k s} (h : Fills (a.map some ++ k) s) : ∃ t, s = a ++ t ∧ Fills k t := by
  induction a generalizing s with
  | nil => exact ⟨s, rfl, by simpa using h⟩
  | cons c a ih =>
    change Fills (some c :: (a.map some ++ k)) s at h
    cases h with | char h => obtain ⟨t, e, h'⟩ := ih h; exact ⟨t, by rw [e]; rfl, h'⟩

theorem Fills.host {k s t} (h : Fills k s) (e : k.dropWhile (· != some '/') = some '/' :: t) : ∃ u, s.dropWhile (· != '/') = '/' :: u ∧ Fills t u := by
  induction h with
  | nil => cases e
  | @char c k s h ih =>
    by_cases hc : c = '/'
    · subst hc; simp at e ⊢; subst e; exact h
    · rw [List.dropWhile_cons_of_pos (by simpa using hc)] at e ⊢; exact ih e
  | @part x k s p h ih =>
    rw [List.dropWhile_cons_of_pos (by simp)] at e
    obtain ⟨u, hu, hf⟩ := ih e
    refine ⟨u, ?_, hf⟩
    rw [List.dropWhile_append_of_pos fun c hc => by simpa using (p.1 c hc).1]; exact hu

theorem prefix_some {p : List Char} {k : Known} (h : (p.map some).isPrefixOf k = true) : k = p.map some ++ k.drop p.length := by
  have := List.prefix_iff_eq_append.1 (List.isPrefixOf_iff_prefix.1 h); simpa using this.symm

theorem no_colon {k s} (h : Fills k s) (n : ∀ c ∈ k.takeWhile (· != some '/'), c ≠ none ∧ c ≠ some ':') : ':' ∉ s.takeWhile (· != '/') := by
  induction h with
  | nil => simp
  | @char c k s h ih =>
    by_cases e : c = '/'
    · subst e; simp
    · rw [List.takeWhile_cons_of_pos (by simpa using e)] at n ⊢
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => (n (some c) (by simp)).2 (by rw [h]), ih fun c hc => n c (by simp [hc])⟩
  | part => exact absurd rfl (n none (by simp)).1
theorem mem_takeWhile_append {a t : List Char} {c : Char} {f} (h : c ∈ a.takeWhile f) : c ∈ (a ++ t).takeWhile f := by
  induction a with
  | nil => cases h
  | cons x a ih =>
    by_cases e : f x = true
    · rw [List.takeWhile_cons_of_pos e] at h; rw [List.cons_append, List.takeWhile_cons_of_pos e]
      rcases List.mem_cons.1 h with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    · rw [List.takeWhile_cons_of_neg e] at h; cases h

theorem decode_nil : decode [] = "" := by
  have : String.fromUTF8? ⟨#[]⟩ = some "" := by decide
  simp [decode, bytes, this]
theorem Fills.slash {k r} (h : Fills k ('/' :: r)) : ∃ q, k = some '/' :: q := by
  generalize e : '/' :: r = s at h
  cases h with
  | nil => cases e
  | char => cases e; exact ⟨_, rfl⟩
  | @part x _ _ p =>
    cases x with
    | nil => exact absurd decode_nil p.2
    | cons c x => cases e; exact absurd rfl (p.1 '/' (by simp)).1

theorem isPrefix (a t : List Char) : a.isPrefixOf (a ++ t) = true := List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)

theorem asked_host {folder s u} (h : behindHost s = some ('/' :: u)) : asked folder s = [] ++ parts u := by
  unfold asked; rw [h]; rfl

/-- **Each address that the program can make asks for something that the name takes.** -/
theorem client_named {folder m k o s} (h : Makes folder k s) (e : client m k = some o) : o.takes ⟨m, asked folder s⟩ = true := by
  cases h with
  | base b h =>
    obtain ⟨front, hb⟩ := b
    have a {t} : afterHost (none :: some '/' :: t) = none := by simp [afterHost, List.isPrefixOf]
    simp only [client, a] at e
    exact named_takes h e (hb _) (by simp)
  | fills nb h =>
    unfold client at e
    split at e
    · -- a host
      rename_i t a
      have get {p : String} {n : Nat} (hn : n = p.toList.length) (i : (p.toList.map some).isPrefixOf k = true) (d : (k.drop n).dropWhile (· != some '/') = some '/' :: t) :
          ∃ r u, s = p.toList ++ r ∧ r.dropWhile (· != '/') = '/' :: u ∧ Fills t u := by
        have q := prefix_some i
        rw [← hn] at q
        obtain ⟨r, e, h'⟩ := Fills.start (q ▸ h)
        obtain ⟨u, hu, hf⟩ := h'.host d; exact ⟨r, u, e, hu, hf⟩
      unfold afterHost at a
      simp only at a
      split at a
      · rename_i i; obtain ⟨r, u, rfl, hr, hf⟩ := get (n := 7) rfl i (by simpa using a)
        refine named_takes (f := []) hf e ?_ (by simp)
        have : behindHost ("http://".toList ++ r) = some ('/' :: u) := by unfold behindHost; rw [ite_eq_left (isPrefix _ _)]; exact congrArg some hr
        exact asked_host this
      · split at a
        · rename_i n i; obtain ⟨r, u, rfl, hr, hf⟩ := get (n := 8) rfl i (by simpa using a)
          refine named_takes (f := []) hf e ?_ (by simp)
          have : behindHost ("https://".toList ++ r) = some ('/' :: u) := by
            unfold behindHost; rw [ite_eq_right (by simp [List.isPrefixOf]), ite_eq_left (isPrefix _ _)]; exact congrArg some hr
          exact asked_host this
        · cases a
    · cases e
    · split at e
      · cases e
      · -- from the root
        rename_i t hn a
        cases h with | @char _ _ s h =>
        have : behindHost ('/' :: s) = none := by
          have : ∀ r, s ≠ '/' :: r := by
            rintro r rfl
            obtain ⟨k, e⟩ := h.slash; exact hn k (by rw [e])
          cases s with
          | nil => simp [behindHost, List.isPrefixOf]
          | cons c s => have : c ≠ '/' := fun e => this s (by rw [e]); simp [behindHost, List.isPrefixOf, Ne.symm this]
        exact named_takes (f := []) h e (by simp [asked, this]) (by simp)
      · -- a value that is only one part and a `/`
        rename_i t a
        exact absurd rfl (nb t)
      · cases e
      · cases e
      · -- below the folder of the page
        rename_i h1 h2 h3 h4
        split at e
        · cases e
        · rename_i hc
          cases h with
          | nil => exact absurd rfl h4
          | part => exact absurd rfl (h3 _)
          | @char c k s h =>
            have c1 : c ≠ '/' := by
              rintro rfl
              exact h1 _ rfl
            have nc := no_colon (.char (c := c) h) (by simpa using hc)
            have b : behindHost (c :: s) = none := by
              have no (p : String) (w : ':' ∈ p.toList.takeWhile (· != '/')) : p.toList.isPrefixOf (c :: s) = false := by
                rw [Bool.eq_false_iff]; intro i
                obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 i
                exact nc (ht ▸ mem_takeWhile_append w)
              unfold behindHost
              rw [no "http://" (by decide), no "https://" (by decide)]
              simp [List.isPrefixOf, Ne.symm c1]
            refine named_takes (f := folder) (.char h) e ?_ (by simp)
            simp only [asked, b, Option.getD_none, Option.isSome_none, Bool.false_eq_true, ite_false]
            split
            · rename_i he; cases he; exact absurd rfl c1
            · rename_i he; cases he
            · rfl

/-- info: 'Ir.Rows.Http.client_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms client_named

end Ir.Rows.Http
