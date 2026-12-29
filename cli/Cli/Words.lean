module

public section

/-!
# Is a made-up project free of private names?

A person who may not show their code can show a small made-up project on which `mitos` is wrong too. This looks at each word
in it: it is made up in the agreed way, or it is on a list that everybody can read. It allows what is known, and does not look
for what is private, because nobody has a list of that.

`accepted` says what an accepted case is, about `refused`, which `mitos trial check` runs.
-/

namespace Cli.Trial

/-- One file of a case. `bytes` is an error with the reason if it is no file that can be read as text, such as a link. -/
structure Entry where
  path : String
  bytes : Except String ByteArray

/-- What a word is made of. All else is between words. -/
def inWord (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The agreed way: one letter, one letter and one digit, or a number of one or two digits. Also a `_` alone. -/
def madeUp : List Char → Bool
  | [a] => inWord a
  | [a, b] => a.isAlphanum && b.isDigit
  | _ => false

/-- A letter of a plain text: what a keyboard has, and the end of a line. -/
def plain (c : Char) : Bool := (' ' ≤ c && c ≤ '~') || c == '\t' || c == '\n'

/-- `w` is a whole word of `text`: what is right before it and right after it is in no word. -/
def IsWord (w text : List Char) : Prop :=
  ∃ before after, text = before ++ w ++ after ∧ w ≠ [] ∧ (∀ c ∈ w, inWord c) ∧
    (∀ c ∈ before.getLast?, !inWord c) ∧ (∀ c ∈ after.head?, !inWord c)

/-- The words of a text, each with its line. `word` is what was read of a word so far, the last letter first. -/
def wordsFrom (line : Nat) (word : List Char) : List Char → List (Nat × List Char)
  | [] => if word.isEmpty then [] else [(line, word.reverse)]
  | c :: cs =>
    if inWord c then wordsFrom line (c :: word) cs else
      (if word.isEmpty then [] else [(line, word.reverse)]) ++ wordsFrom (if c == '\n' then line + 1 else line) [] cs

private theorem wordsFrom_word {w after : List Char} (hw : ∀ c ∈ w, inWord c) (ha : ∀ c ∈ after.head?, !inWord c) (line : Nat) (word : List Char)
    (h : word ≠ [] ∨ w ≠ []) : (line, word.reverse ++ w) ∈ wordsFrom line word (w ++ after) := by
  induction w generalizing word with
  | nil =>
    have hne : word ≠ [] := by simpa using h
    cases after with
    | nil => simp [wordsFrom, hne]
    | cons c cs =>
      have hc : inWord c = false := by simpa using ha c (by simp)
      simp [wordsFrom, hne, hc]
  | cons c w ih =>
    have hc : inWord c = true := hw c (by simp)
    simpa [wordsFrom, hc] using ih (fun d hd => hw d (by simp [hd])) (c :: word) (.inl (by simp))

/-- No word is lost, wherever it is. -/
private theorem wordsFrom_all {w text : List Char} (h : IsWord w text) (line : Nat) : ∃ l, (l, w) ∈ wordsFrom line [] text := by
  obtain ⟨before, after, rfl, hne, hw, hb, ha⟩ := h
  suffices ∀ word, (before = [] → word = []) → ∃ l, (l, w) ∈ wordsFrom line word (before ++ (w ++ after)) by
    simpa using this [] (fun _ => rfl)
  induction before generalizing line with
  | nil => intro word h0; exact ⟨line, by simpa [h0 rfl] using wordsFrom_word hw ha line [] (.inr hne)⟩
  | cons c cs ih =>
    intro word _
    have hcs : ∀ d ∈ cs.getLast?, !inWord d := by
      intro d hd
      cases cs with
      | nil => simp at hd
      | cons e es => exact hb d (by simpa [List.getLast?_cons_cons] using hd)
    by_cases hc : inWord c = true
    · have : cs ≠ [] := by rintro rfl; simpa [hc] using hb c (by simp)
      obtain ⟨l, hl⟩ := ih line hcs (c :: word) (fun h => absurd h this)
      exact ⟨l, by simpa [wordsFrom, hc] using hl⟩
    · obtain ⟨l, hl⟩ := ih (if c == '\n' then line + 1 else line) hcs [] (fun _ => rfl)
      exact ⟨l, by simp only [List.cons_append, wordsFrom, hc]; exact List.mem_append_right _ hl⟩

/-- What is wrong with one text. An error names the place, and the word as it is. -/
def strangers (known : List String) (place : String) (text : String) : List String :=
  (if text.toList.all plain then [] else [s!"{place} has a letter that is not plain ASCII"]) ++
  (wordsFrom 1 [] text.toList).filterMap fun (l, w) =>
    if madeUp w || known.contains (String.ofList w) then none else some s!"{place}:{l} has the word {String.ofList w}"

def Entry.refused (known : List String) (e : Entry) : List String :=
  strangers known s!"the name {e.path.quote}" e.path ++
  match e.bytes with
  | .error why => [s!"{e.path} {why}"]
  | .ok bytes => match String.fromUTF8? bytes with
    | none => [s!"{e.path} is not plain ASCII"]
    | some text => strangers known e.path text

def maxFiles : Nat := 12
def maxLines : Nat := 120
def maxColumns : Nat := 160

/-- A large case can be a copy of real code, and nobody reads it to the end. -/
def tooLarge (es : List Entry) : Bool :=
  let lines := es.flatMap fun e => match e.bytes with
    | .ok bytes => (((String.fromUTF8? bytes).getD "").splitOn "\n")
    | .error _ => []
  es.length > maxFiles || lines.length > maxLines || lines.any (·.length > maxColumns)

/-- All that speaks against a case, and nothing if it is accepted. `known` are the public words. -/
def refused (known : List String) (es : List Entry) : List String :=
  (if tooLarge es then [s!"it is larger than {maxFiles} files, {maxLines} lines or {maxColumns} letters in a line"] else []) ++
  es.flatMap (·.refused known)

/-- What an accepted text has: plain letters, and only words that are made up or public. -/
def Clean (known : List String) (text : String) : Prop :=
  (∀ c ∈ text.toList, plain c) ∧ ∀ w, IsWord w text.toList → madeUp w ∨ String.ofList w ∈ known

private theorem clean_of_strangers {known : List String} {place text : String} (h : strangers known place text = []) : Clean known text := by
  simp only [strangers, List.append_eq_nil_iff] at h
  refine ⟨?_, fun w hw => ?_⟩
  · by_cases hp : text.toList.all plain
    · simpa using hp
    · simp [hp] at h
  · obtain ⟨l, hl⟩ := wordsFrom_all hw 1
    have := List.filterMap_eq_nil_iff.mp h.2 (l, w) hl
    exact Decidable.or_iff_not_imp_left.mpr (by simpa using this)

/-- Each file of an accepted case is a text. In it and in its path, a file name included, each word is made up in the agreed way
or public. Strings and comments are parts of the text like all else. -/
theorem accepted {known : List String} {es : List Entry} (h : refused known es = []) (e : Entry) (he : e ∈ es) :
    Clean known e.path ∧ ∃ text : String, e.bytes = .ok text.toByteArray ∧ Clean known text := by
  have h := List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2 e he
  simp only [Entry.refused, List.append_eq_nil_iff] at h
  refine ⟨clean_of_strangers h.1, ?_⟩
  have h2 := h.2
  split at h2
  · simp at h2
  · rename_i bytes hb
    split at h2
    · simp at h2
    · rename_i text ht
      refine ⟨text, ?_, clean_of_strangers h2⟩
      rw [hb]
      simp only [String.fromUTF8?] at ht
      split at ht
      · cases ht; simp
      · simp at ht

end Cli.Trial
