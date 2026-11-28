import MitosGate.Util

/-!
# The excerpt of a failed comparator log

When a comparator run fails, `mitos-gate accept` prints part of its log under the gate's `FAIL`
line. The last `tailLines` lines alone often hide the cause: Lake prints a Lean error where it
occurs, and linter warnings and Lake's own summary follow it (#292). So the excerpt is the first
`errorMessages` error messages of the log and then its tail, in the log's order.

Lake starts each message with its level and a colon (`error:`, `warning:`, `info:`, `trace:`), and
a Lean message goes on over the next lines, as the goal of `unsolved goals` does. An error message
is shown from its `error:` line up to the next message, `messageLines` lines at most. Where lines
are left out between two printed lines, one line says how many. Lines left out above the first
printed line get no such line, so a log with no `error:` line above its tail prints as its tail
alone (`excerpt_eq_tail`).

The excerpt has at most `maxLines` lines (`excerpt_length_le`). A line's length is not bounded.
A plugin controls the log, so every line goes through `ciLine` (`excerpt_not_startsCommand`,
`excerpt_no_break`). A log line prints after `  | `. The gate's own line about left-out lines has
no `|`, so no log line prints as one (`line_ne_gap`).
-/

namespace MitosGate.Excerpt

def tailLines : Nat := 15

def errorMessages : Nat := 5

def messageLines : Nat := 20

def maxLines : Nat := errorMessages * (messageLines + 1) + tailLines

example : maxLines = 120 := rfl

def isError (l : String) : Bool := l.startsWith "error:"

def isHeader (l : String) : Bool :=
  isError l || l.startsWith "warning:" || l.startsWith "info:" || l.startsWith "trace:"

inductive Piece where
  | line (l : String)
  | gap (hidden : Nat)
  deriving DecidableEq

def Piece.text : Piece → String
  | .line l => s!"  | {l}"
  | .gap n => s!"  ({n} {if n = 1 then "line" else "lines"} not shown)"

def Piece.line? : Piece → Option String
  | .line l => some l
  | .gap _ => none

def gapOf (hidden : Nat) : List Piece := if hidden = 0 then [] else [.gap hidden]

/-- The lines of a message after its first line, where `rest` is the log after that line. -/
def messageBody (rest : List String) : List String :=
  (rest.takeWhile (!isHeader ·)).take (messageLines - 1)

/-- The first `n` error messages of `ls`, then `tail`. -/
def pieces : Nat → List String → List String → List Piece
  | 0, ls, tail => gapOf ls.length ++ tail.map .line
  | n + 1, ls, tail =>
    match ls.dropWhile (!isError ·) with
    | [] => gapOf ls.length ++ tail.map .line
    | e :: rest =>
      gapOf (ls.takeWhile (!isError ·)).length ++ .line e ::
        ((messageBody rest).map .line ++ pieces n (rest.drop (messageBody rest).length) tail)

def withoutLeadingGap : List Piece → List Piece
  | .gap _ :: ps => ps
  | ps => ps

def selection (ls : List String) : List Piece :=
  withoutLeadingGap
    (pieces errorMessages (ls.take (ls.length - tailLines)) (ls.drop (ls.length - tailLines)))

def excerpt (ls : List String) : List String := (selection ls).map fun p => ciLine p.text

/-- The excerpt of a comparator's output, without the lines that say nothing about a failure:
Lake's finished jobs, the export's list of names and the frames of a backtrace. -/
def ofLog (out : String) : List String :=
  let frame (l : String) := l == "backtrace:" || (l.startsWith "/" && (l.splitOn " [0x").length > 1)
  excerpt ((out.splitOn "\n").filter fun l =>
    !(l.startsWith "✔") && !(l.startsWith "Exporting") && !frame l)

example : selection (["error: a", "goal", "warning: w"] ++ List.replicate 17 "x") =
    [.line "error: a", .line "goal", .gap 3] ++ (List.replicate 15 "x").map .line := by
  decide +kernel

/-! Mathlib has the next two lemmas under these names. `gate/` may import only `Init`, `Std` and
`Lean` (`Imports.gateImports`). -/

theorem mem_takeWhile_imp {α : Type} {p : α → Bool} {ls : List α} {l : α}
    (h : l ∈ ls.takeWhile p) : p l = true := by
  induction ls with
  | nil => simp at h
  | cons a ls ih =>
    rw [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · assumption
      · exact ih h
    · simp at h

theorem dropWhile_eq_nil_iff {α : Type} {p : α → Bool} {ls : List α} :
    ls.dropWhile p = [] ↔ ∀ l ∈ ls, p l = true := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    rw [List.dropWhile_cons]
    split <;> simp_all

theorem isHeader_of_isError {l : String} (h : isError l = true) : isHeader l = true := by
  simp [isHeader, h]

theorem gapOf_length (n : Nat) : (gapOf n).length ≤ 1 := by
  unfold gapOf
  split <;> simp

theorem gapOf_lines (n : Nat) : (gapOf n).filterMap Piece.line? = [] := by
  unfold gapOf
  split <;> rfl

theorem lines_map_line (ls : List String) : (ls.map Piece.line).filterMap Piece.line? = ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [Piece.line?, ih]

theorem messageBody_length (rest : List String) :
    (messageBody rest).length ≤ messageLines - 1 := by
  simp only [messageBody, List.length_take]
  omega

theorem messageBody_append_drop (rest : List String) :
    messageBody rest ++ rest.drop (messageBody rest).length = rest := by
  have h : messageBody rest <+: rest :=
    (List.take_prefix _ _).trans (List.takeWhile_prefix _)
  rw [List.prefix_iff_eq_take] at h
  conv => lhs; lhs; rw [h]
  exact List.take_append_drop _ _

theorem messageBody_no_error (rest : List String) : (messageBody rest).filter isError = [] := by
  rw [List.filter_eq_nil_iff]
  intro l hl he
  have hm := mem_takeWhile_imp (List.mem_of_mem_take hl)
  simp [isHeader_of_isError he] at hm

/-- `ls` split at its first error line. -/
theorem split_at_error {ls rest : List String} {e : String}
    (h : ls.dropWhile (!isError ·) = e :: rest) :
    ls = ls.takeWhile (!isError ·) ++
      e :: (messageBody rest ++ rest.drop (messageBody rest).length) := by
  rw [messageBody_append_drop, ← h, List.takeWhile_append_dropWhile]

theorem errors_at_error {ls rest : List String} {e : String}
    (h : ls.dropWhile (!isError ·) = e :: rest) :
    ls.filter isError = e :: (rest.drop (messageBody rest).length).filter isError := by
  have he : isError e = true := by
    have := List.head_dropWhile_not (!isError ·) (l := ls) (by simp [h])
    simpa [h] using this
  have ht : (ls.takeWhile (!isError ·)).filter isError = [] := by
    rw [List.filter_eq_nil_iff]
    intro l hl hl'
    have := mem_takeWhile_imp hl
    simp [hl'] at this
  conv => lhs; rw [split_at_error h]
  rw [List.filter_append, ht, List.nil_append, List.filter_cons_of_pos he, List.filter_append,
    messageBody_no_error, List.nil_append]

theorem pieces_of_no_error {ls : List String} (h : ∀ l ∈ ls, isError l = false) (n : Nat)
    (tail : List String) : pieces n ls tail = gapOf ls.length ++ tail.map .line := by
  cases n with
  | zero => rfl
  | succ n =>
    have : ls.dropWhile (!isError ·) = [] := by
      rw [dropWhile_eq_nil_iff]
      intro l hl
      simp [h l hl]
    simp only [pieces, this]

theorem pieces_length (n : Nat) (ls tail : List String) :
    (pieces n ls tail).length ≤ n * (messageLines + 1) + tail.length + 1 := by
  induction n generalizing ls with
  | zero =>
    have := gapOf_length ls.length
    simp only [pieces, List.length_append, List.length_map]
    omega
  | succ n ih =>
    rw [pieces]
    split
    · have := gapOf_length ls.length
      simp only [List.length_append, List.length_map]
      omega
    · rename_i e rest _
      have hg := gapOf_length (ls.takeWhile (!isError ·)).length
      have hb := messageBody_length rest
      have := ih (rest.drop (messageBody rest).length)
      simp only [messageLines] at hb this ⊢
      simp only [List.length_append, List.length_cons, List.length_map]
      omega

theorem pieces_lines_sublist (n : Nat) (ls tail : List String) :
    ((pieces n ls tail).filterMap Piece.line?).Sublist (ls ++ tail) := by
  induction n generalizing ls with
  | zero =>
    simp only [pieces, List.filterMap_append, gapOf_lines, lines_map_line, List.nil_append]
    exact List.sublist_append_right ls tail
  | succ n ih =>
    rw [pieces]
    split
    · simp only [List.filterMap_append, gapOf_lines, lines_map_line, List.nil_append]
      exact List.sublist_append_right ls tail
    · rename_i e rest h
      simp only [List.filterMap_append, List.filterMap_cons, Piece.line?, gapOf_lines,
        lines_map_line, List.nil_append]
      conv => rhs; rw [split_at_error h]
      simp only [List.append_assoc, List.cons_append]
      exact (List.nil_sublist _).append
        (((List.Sublist.refl _).append (ih _)).cons_cons e)

theorem pieces_tail_suffix (n : Nat) (ls tail : List String) :
    tail.map Piece.line <:+ pieces n ls tail := by
  induction n generalizing ls with
  | zero => exact List.suffix_append _ _
  | succ n ih =>
    rw [pieces]
    split
    · exact List.suffix_append _ _
    · exact ((ih _).trans (List.suffix_append _ _)).trans
        ((List.suffix_cons _ _).trans (List.suffix_append _ _))

theorem pieces_shows_errors (n : Nat) (ls tail : List String) :
    ∀ e ∈ (ls.filter isError).take n, Piece.line e ∈ pieces n ls tail := by
  induction n generalizing ls with
  | zero => simp
  | succ n ih =>
    intro e he
    rw [pieces]
    split
    · rename_i h
      rw [dropWhile_eq_nil_iff] at h
      have : ls.filter isError = [] := by
        rw [List.filter_eq_nil_iff]
        intro l hl hl'
        simpa [hl'] using h l hl
      simp [this] at he
    · rename_i e' rest h
      rw [errors_at_error h, List.take_succ_cons, List.mem_cons] at he
      rcases he with rfl | he
      · simp
      · exact List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _ (ih _ e he)))

theorem withoutLeadingGap_lines (ps : List Piece) :
    (withoutLeadingGap ps).filterMap Piece.line? = ps.filterMap Piece.line? := by
  unfold withoutLeadingGap
  split <;> rfl

theorem withoutLeadingGap_gapOf_lines (hidden : Nat) (tail : List String) :
    withoutLeadingGap (gapOf hidden ++ tail.map .line) = tail.map .line := by
  unfold gapOf
  split
  · cases tail <;> rfl
  · rfl

theorem withoutLeadingGap_gapOf_line (hidden : Nat) (l : String) (ps : List Piece) :
    withoutLeadingGap (gapOf hidden ++ .line l :: ps) = .line l :: ps := by
  unfold gapOf
  split <;> rfl

theorem mem_withoutLeadingGap {ps : List Piece} {l : String} (h : Piece.line l ∈ ps) :
    Piece.line l ∈ withoutLeadingGap ps := by
  unfold withoutLeadingGap
  split
  · simpa using h
  · exact h

theorem suffix_withoutLeadingGap {ps : List Piece} {ls : List String}
    (h : ls.map Piece.line <:+ ps) : ls.map Piece.line <:+ withoutLeadingGap ps := by
  unfold withoutLeadingGap
  split
  · rename_i n ps
    rcases List.suffix_cons_iff.mp h with h | h
    · cases ls <;> simp at h
    · exact h
  · exact h

/-- The log lines the excerpt shows, in its order, are lines of the log at increasing positions.
So the excerpt prints no line of the log twice, also where an error message reaches the tail. -/
theorem selection_lines_sublist (ls : List String) :
    ((selection ls).filterMap Piece.line?).Sublist ls := by
  have := pieces_lines_sublist errorMessages (ls.take (ls.length - tailLines))
    (ls.drop (ls.length - tailLines))
  rwa [List.take_append_drop, ← withoutLeadingGap_lines] at this

theorem selection_length (n : Nat) (ls tail : List String) :
    (withoutLeadingGap (pieces n ls tail)).length ≤ n * (messageLines + 1) + tail.length := by
  cases n with
  | zero => simp [pieces, withoutLeadingGap_gapOf_lines]
  | succ n =>
    rw [pieces]
    split
    · simp [withoutLeadingGap_gapOf_lines]
    · rename_i e rest _
      have hb := messageBody_length rest
      have hp := pieces_length n (rest.drop (messageBody rest).length) tail
      simp only [messageLines] at hb hp ⊢
      simp only [withoutLeadingGap_gapOf_line, List.length_cons, List.length_append,
        List.length_map]
      omega

theorem excerpt_length_le (ls : List String) : (excerpt ls).length ≤ maxLines := by
  have ht : (ls.drop (ls.length - tailLines)).length ≤ tailLines := by
    simp only [List.length_drop]
    omega
  simp only [excerpt, selection, List.length_map]
  exact Nat.le_trans (selection_length ..) (Nat.add_le_add_left ht _)

/-- Each line is a line of the log after `  | `, or the gate's line about left-out lines. -/
theorem excerpt_line (ls : List String) :
    ∀ x ∈ excerpt ls,
      (∃ l ∈ ls, x = ciLine s!"  | {l}") ∨ ∃ n, x = ciLine (Piece.gap n).text := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  cases p with
  | gap n => exact .inr ⟨n, rfl⟩
  | line l =>
    refine .inl ⟨l, (selection_lines_sublist ls).subset ?_, rfl⟩
    exact List.mem_filterMap.mpr ⟨_, hp, rfl⟩

theorem line_ne_gap (l : String) (n : Nat) :
    ciLine (Piece.line l).text ≠ ciLine (Piece.gap n).text := by
  intro h
  have h3 := congrArg (·.toList.take 3) (ciLine_injective h)
  simp only [Piece.text, String.toList_append, List.append_assoc] at h3
  rw [List.take_append_of_le_length (by decide), List.take_append_of_le_length (by decide)] at h3
  exact absurd h3 (by decide)

theorem excerpt_not_startsCommand (ls : List String) :
    ∀ x ∈ excerpt ls, ¬ startsCommand x := by
  intro x hx
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
  exact ciLine_not_startsCommand _

theorem excerpt_no_break (ls : List String) :
    ∀ x ∈ excerpt ls, ∀ c ∈ ['\n', '\x0b', '\x0c', '\r', '\u0085', '\u2028', '\u2029'],
      c ∉ x.toList := by
  intro x hx
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
  exact ciLine_no_break _

/-- Each of the log's first `errorMessages` error lines is printed. -/
theorem excerpt_shows_errors (ls : List String) :
    ∀ e ∈ (ls.filter isError).take errorMessages, ciLine s!"  | {e}" ∈ excerpt ls := by
  intro e he
  refine List.mem_map.mpr ⟨.line e, mem_withoutLeadingGap ?_, rfl⟩
  conv at he => rw [← List.take_append_drop (ls.length - tailLines) ls]
  rw [List.filter_append, List.take_append] at he
  rcases List.mem_append.mp he with he | he
  · exact pieces_shows_errors _ _ _ e he
  · exact (pieces_tail_suffix _ _ _).subset
      (List.mem_map.mpr ⟨e, (List.mem_filter.mp (List.mem_of_mem_take he)).1, rfl⟩)

theorem tail_eq (ls : List String) :
    (ls.reverse.take tailLines).reverse = ls.drop (ls.length - tailLines) := by
  rw [List.take_reverse, List.reverse_reverse]

/-- The excerpt ends with the log's last `tailLines` lines, which were the whole excerpt before
#292. -/
theorem excerpt_ends_with_tail (ls : List String) :
    ((ls.reverse.take tailLines).reverse.map fun l => ciLine s!"  | {l}") <:+ excerpt ls := by
  rw [tail_eq]
  have := (suffix_withoutLeadingGap (pieces_tail_suffix errorMessages
    (ls.take (ls.length - tailLines)) (ls.drop (ls.length - tailLines)))).map
      fun p => ciLine p.text
  rwa [List.map_map] at this

/-- With no error line above the log's tail, the excerpt is that tail alone. -/
theorem excerpt_eq_tail {ls : List String}
    (h : ∀ l ∈ ls.take (ls.length - tailLines), isError l = false) :
    excerpt ls = (ls.reverse.take tailLines).reverse.map fun l => ciLine s!"  | {l}" := by
  rw [tail_eq, excerpt, selection, pieces_of_no_error h, withoutLeadingGap_gapOf_lines,
    List.map_map]
  rfl

theorem excerpt_of_no_error {ls : List String} (h : ∀ l ∈ ls, isError l = false) :
    excerpt ls = (ls.reverse.take tailLines).reverse.map fun l => ciLine s!"  | {l}" :=
  excerpt_eq_tail fun l hl => h l (List.mem_of_mem_take hl)

theorem excerpt_of_short {ls : List String} (h : ls.length ≤ tailLines) :
    excerpt ls = ls.map fun l => ciLine s!"  | {l}" := by
  have h0 : ls.length - tailLines = 0 := by omega
  rw [excerpt_eq_tail (by simp [h0]), tail_eq, h0, List.drop_zero]

end MitosGate.Excerpt
