module

public import Plugins.GoGrpcConn.Imports

@[expose] public section

/-!
# The statement that opens the connection
-/

namespace GoGrpcConn

open Models.GoLex Models.GoPattern Models.GoScope Models.GoGrpcConn Shared.Go

/-- With fewer open brackets a block ends no later. -/
theorem closeFrom_mono {ts : List Token} {i d m : Nat} (h : closeFrom ts i d = some m) (e : Nat)
    (he : e ≤ d) : ∃ n ≤ m, closeFrom ts i e = some n := by
  induction ts generalizing i d e with
  | nil => cases h
  | cons t ts ih =>
    have hle := (closeFrom_bounds h).1
    unfold closeFrom at h ⊢
    split at h
    · rename_i ho
      simp only [ho, ite_true]
      exact ih h (e + 1) (by omega)
    · rename_i ho
      simp only [ho, Bool.false_eq_true, ite_false]
      split at h
      · rename_i hc
        simp only [hc, ite_true]
        split
        · exact ⟨i, hle, rfl⟩
        · split at h
          · omega
          · exact ih h (e - 1) (by omega)
      · rename_i hc
        simp only [hc, Bool.false_eq_true, ite_false]
        split
        · exact ⟨i, hle, rfl⟩
        · split at h
          · cases h
            rename_i h1 h2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
            exact absurd ⟨by omega, h2.2⟩ h1
          · exact ih h e he

/-- Inside a block, every block ends no later than it does. -/
theorem close_inside {ts : List Token} {i j m : Nat} (h : close ts i = some m) (hi : i ≤ j)
    (hj : j ≤ m) : ∃ n ≤ m, close ts j = some n := by
  have key (k : Nat) : ∀ (l : List Token) (i d : Nat), closeFrom l i d = some m → i + k ≤ m →
      ∃ n ≤ m, closeFrom (l.drop k) (i + k) 0 = some n := by
    induction k with
    | zero => exact fun l i d h _ => closeFrom_mono h 0 (Nat.zero_le d)
    | succ k ih =>
      intro l i d h hk
      cases l with
      | nil => cases h
      | cons t l =>
        have next : ∃ e, closeFrom l (i + 1) e = some m := by
          unfold closeFrom at h
          split at h
          · exact ⟨_, h⟩
          · split at h
            · split at h
              · cases h; omega
              · exact ⟨_, h⟩
            · split at h
              · cases h; omega
              · exact ⟨_, h⟩
        obtain ⟨e, he⟩ := next
        have := ih l (i + 1) e he (by omega)
        rwa [show i + 1 + k = i + (k + 1) from by omega] at this
  have := key (j - i) _ i 0 h (by omega)
  rwa [List.drop_drop, show i + (j - i) = j from by omega] at this

/-- `ended` of the model. -/
def isEnd (a : Array Token) (i : Nat) : Bool := row a i [.punct ','] || row a i [.punct ')']

/-- `same` of the model. -/
def isSame (a : Array Token) (i j : Nat) : Bool :=
  a[i]?.any fun t => t.kind == .ident && a[j]?.any fun u => t.text == u.text

/-- `credentials` of the model. -/
def File.credentials (f : File) (g i : Nat) : Bool :=
  row f.tokens i [.ident, .punct '.', .word "WithTransportCredentials", .punct '('] &&
    isSame f.tokens g i && isCalled f.tokens (i + 2) &&
    match f.close (i + 4) with
    | some e => isEnd f.tokens (e + 1)
    | none => false

/-- `onlyCredentials` of the model from `j` on. It does not look into brackets that end before `z`,
where no argument of the call can start. -/
def File.onlyCredentials (f : File) (g z : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, j =>
    if z ≤ j then true
    else match f.close j with
      | none => f.onlyCredentials g z n (j + 1)
      | some m =>
        if m < z then f.onlyCredentials g z n (m + 1)
        else if m == z && after f.tokens j (.punct ',') && !f.credentials g j then false
        else f.onlyCredentials g z n (j + 1)

theorem File.Right.credentials {f : File} (h : f.Right) (g i : Nat) :
    f.credentials g i = Models.GoGrpcConn.credentials f.tokens.toList g i := by
  simp only [File.credentials, Models.GoGrpcConn.credentials, row_eq, isSame, same, isCalled_eq,
    h.close,
    isEnd, ended, Array.getElem?_toList]
  cases Models.GoScope.close f.tokens.toList (i + 4) <;> rfl

theorem File.Right.onlyCredentials {f : File} (h : f.Right) (g z n j : Nat) (hn : z ≤ j + n) :
    f.onlyCredentials g z n j = allFrom (fun j => !(After f.tokens.toList j (.punct ',') &&
      Models.GoScope.close f.tokens.toList j == some z) ||
        Models.GoGrpcConn.credentials f.tokens.toList g j) j z := by
  induction n generalizing j with
  | zero =>
    rw [File.onlyCredentials, eq_comm, allFrom_iff]
    intro k h1 h2
    omega
  | succ n ih =>
    unfold File.onlyCredentials
    split
    · rw [eq_comm, allFrom_iff]
      intro k h1 h2
      omega
    · rename_i hz
      have step {p : Nat → Bool} (m : Nat) (hm : j ≤ m)
          (hp : ∀ k, j ≤ k → k ≤ m → k < z → p k = true) :
          allFrom p (m + 1) z = allFrom p j z := by
        rw [Bool.eq_iff_iff, allFrom_iff, allFrom_iff]
        refine ⟨fun h k h1 h2 => ?_, fun h k h1 h2 => h k (by omega) h2⟩
        rcases Nat.lt_or_ge m k with h3 | h3
        · exact h k h3 h2
        · exact hp k h1 h3 h2
      rw [h.close]
      cases hc : Models.GoScope.close f.tokens.toList j with
      | none =>
        simp only
        rw [ih _ (by omega)]
        refine step j (Nat.le_refl j) fun k h1 h2 _ => ?_
        obtain rfl : k = j := by omega
        simp [hc]
      | some m =>
        have hm := (close_bounds hc).1
        simp only
        split
        · rename_i hmz
          rw [ih _ (by omega)]
          refine step m hm fun k h1 h2 _ => ?_
          obtain ⟨n, hn, hk⟩ := close_inside hc h1 h2
          have : n ≠ z := by omega
          simp [hk, this]
        · rw [after_eq, h.credentials]
          split
          · rename_i hb
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb
            obtain ⟨⟨rfl, ha⟩, hb⟩ := hb
            rw [eq_comm, ← Bool.not_eq_true, allFrom_iff]
            intro hall
            have := hall j (Nat.le_refl j) (by omega)
            simp [ha, hc, hb] at this
          · rename_i hb
            rw [ih _ (by omega)]
            refine step j (Nat.le_refl j) fun k h1 h2 _ => ?_
            obtain rfl : k = j := by omega
            simp only [hc]
            cases ha : After f.tokens.toList k (.punct ',')
            · simp
            · cases hb' : Models.GoGrpcConn.credentials f.tokens.toList g k
              · by_cases hz : m = z
                · simp [hz, ha, hb'] at hb
                · simp [hz]
              · simp

/-- The names of the two packages in this file. -/
structure Names where
  grpc : Std.HashSet (List Char)
  os : Std.HashSet (List Char)

structure Names.Right (a : Array Token) (names : Names) : Prop where
  grpc (q : Nat) : isPackage a names.grpc q = package a.toList grpcPath "grpc" q
  os (q : Nat) : isPackage a names.os q = package a.toList "os" "os" q

/-- `fromEnv` of the model. -/
def isEnv (a : Array Token) (names : Names) (i : Nat) : Bool :=
  row a i [.ident, .punct '.', .word "Getenv", .punct '(', .string, .punct ')'] &&
    isCalled a (i + 2) && isEnd a (i + 6) && isPackage a names.os i

/-- `target` of the model. -/
def File.target (f : File) (i : Nat) : Option Nat :=
  if row f.tokens i [.word "NewClient"] || row f.tokens i [.word "Dial"] then f.argument (i + 2) 0
  else if row f.tokens i [.word "DialContext"] then f.argument (i + 2) 1
  else none

/-- `inHeader` of the model. -/
def isInHeader (a : Array Token) (i : Nat) : Bool :=
  after a i (.word "if") || after a i (.word "for") || after a i (.word "switch") ||
    after a i (.punct ',')

theorem isInHeader_eq (a : Array Token) (i : Nat) : isInHeader a i = inHeader a.toList i := by
  simp only [isInHeader, inHeader, after_eq]

/-- `dials` of the model. -/
def File.dials (f : File) (names : Names) (i : Nat) : Option (Nat × Nat) :=
  let a := f.tokens
  if row a i [.ident, .punct ',', .ident, .punct ':', .punct '=', .ident, .punct '.', .ident,
      .punct '('] && isCalled a (i + 7) && !isInHeader a i then
    match f.target (i + 7) with
    | none => none
    | some t =>
      match f.close (i + 9) with
      | none => none
      | some z =>
        if isEnv a names t && isPackage a names.grpc (i + 5) &&
            f.onlyCredentials (i + 5) z (z - (t + 1)) (t + 1) then some (t, z)
        else none
  else none

theorem File.Right.dials {f : File} (h : f.Right) {names : Names} (hn : names.Right f.tokens)
    (i : Nat) : f.dials names i = Models.GoGrpcConn.dials f.tokens.toList i := by
  have hf (t : Nat) : isEnv f.tokens names t = fromEnv f.tokens.toList t := by
    simp only [isEnv, fromEnv, row_eq, isCalled_eq, isEnd, ended, hn.os]
  have ht : f.target (i + 7) = Models.GoGrpcConn.target f.tokens.toList (i + 7) := by
    simp only [File.target, Models.GoGrpcConn.target, row_eq, h.argument]
  simp only [File.dials, Models.GoGrpcConn.dials, row_eq, isCalled_eq, isInHeader_eq, ht,
    h.close]
  split
  · cases Models.GoGrpcConn.target f.tokens.toList (i + 7) with
    | none => rfl
    | some t =>
      cases Models.GoScope.close f.tokens.toList (i + 9) with
      | none => rfl
      | some z =>
        simp only [Option.bind_eq_bind, Option.bind_some, hf, hn.grpc,
          h.onlyCredentials (i + 5) z (z - (t + 1)) (t + 1) (by omega),
          Models.GoGrpcConn.onlyCredentials]
        rw [Bool.and_right_comm]
        rfl
  · rfl

end GoGrpcConn
