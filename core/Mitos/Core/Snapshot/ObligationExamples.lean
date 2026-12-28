module

public import Mitos.Core.Snapshot.Bound
public import Mitos.Core.Snapshot.Examples
public import Mitos.Core.Snapshot.Version

public section

/-!
# What `Correct` refuses

`exists_correct` says that the statements can be met together, and `Correct.unique` that they leave no
choice. The rest are files that no correct reader takes, and programs that lose or misread a snapshot.
Where a theorem takes `Unique`, `Mitos.Proofs.Snapshot` proves it.
-/

namespace Mitos.Snapshot

open Query (J)

/-- A text has one value. -/
@[expose] def Unique : Prop := ∀ {v w : J}, JsonText.encoding v = JsonText.encoding w → v = w

/-- `Correct` is these four statements. -/
theorem correct_iff {write read} : Correct ⟨write, read⟩ ↔
    WriteExact write ∧ ReadExact read ∧ ReadVersion read ∧ ReadRules read :=
  ⟨fun h => ⟨h .write_exact, h .read_exact, h .read_version, h .read_rules⟩,
    fun ⟨a, b, c, d⟩ o => by cases o <;> assumption⟩

/-- Two correct codecs are the same functions, so what a refusal says is fixed too. -/
theorem Correct.unique {p q : Programs} (hp : Correct p) (hq : Correct q) : p = q := by
  obtain ⟨w, r⟩ := p
  obtain ⟨w', r'⟩ := q
  obtain ⟨p1, p2, p3, p4⟩ := correct_iff.1 hp
  obtain ⟨q1, q2, q3, q4⟩ := correct_iff.1 hq
  simp only [Programs.mk.injEq]
  refine ⟨funext fun s => Option.ext fun b => (p1 s b).trans (q1 s b).symm, funext fun b => ?_⟩
  have key : ∀ x, x ≠ .error .malformed → (r b = x ↔ r' b = x) := by
    rintro ((_ | _ | _) | _) hx
    · exact (p3 b _).trans (q3 b _).symm
    · exact (p4 b _).trans (q4 b _).symm
    · exact absurd rfl hx
    · exact (p2 b _).trans (q2 b _).symm
  by_cases h : r b = .error .malformed
  · by_cases h' : r' b = .error .malformed
    · rw [h, h']
    · exact absurd h (((key _ h').2 rfl).symm ▸ h')
  · exact ((key _ h).1 rfl).symm

open Classical in
/-- The statements can be met together: no file has two answers. -/
theorem exists_correct (unique : Unique) : ∃ p, Correct p := by
  let read : Reader := fun b =>
    if h : ∃ s : Snapshot, s.Ok ∧ s.Fits ∧ b = s.encoding then .ok h.choose
    else if h : ∃ n, OtherVersion n b then .error (.version h.choose)
    else if h : ∃ n, OtherRules n b then .error (.rules h.choose)
    else .error .malformed
  have ok : ∀ b s, (s.Ok ∧ s.Fits ∧ b = s.encoding) → read b = .ok s := fun b s h => by
    have hx : ∃ s : Snapshot, s.Ok ∧ s.Fits ∧ b = s.encoding := ⟨s, h⟩
    simp only [read, hx, dite_true]
    exact congrArg _ (encoding_injective unique (hx.choose_spec.2.2.symm.trans h.2.2))
  have not_ok {b} : (∃ n, OtherVersion n b) ∨ (∃ n, OtherRules n b) →
      ¬ ∃ s : Snapshot, s.Ok ∧ s.Fits ∧ b = s.encoding := by
    rintro (⟨n, hn⟩ | ⟨n, hn⟩) ⟨s, hs, -, rfl⟩
    · exact encoding_not_otherVersion s n hn
    · exact hn.2.1 ((encoding_otherRules hn).trans hs.rules)
  refine ⟨⟨fun s => if s.Fits then some s.encoding else none, read⟩, correct_iff.2 ⟨?_, ?_, ?_, ?_⟩⟩
  · intro s b
    by_cases h : s.Fits <;> simp [h, eq_comm]
  · refine fun b s => ⟨fun h => ?_, ok b s⟩
    simp only [read] at h
    split at h
    · next hx => cases h; exact hx.choose_spec
    · split at h
      · cases h
      · split at h <;> cases h
  · refine fun b n => ⟨fun h => ?_, fun h => ?_⟩
    · simp only [read] at h
      split at h
      · cases h
      · split at h
        · next hx => cases h; exact hx.choose_spec
        · split at h <;> cases h
    · have hx : ∃ n, OtherVersion n b := ⟨n, h⟩
      simp only [read, not_ok (.inl hx), hx, dite_true, dite_false]
      exact congrArg (Except.error ∘ Refusal.version) (hx.choose_spec.unique h)
  · refine fun b n => ⟨fun h => ?_, fun h => ?_⟩
    · simp only [read] at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · next hx => cases h; exact hx.choose_spec
          · cases h
    · have hx : ∃ n, OtherRules n b := ⟨n, h⟩
      have hv : ¬ ∃ n, OtherVersion n b := fun ⟨m, hm⟩ => h.not_otherVersion hm
      simp only [read, not_ok (.inr hx), hv, hx, dite_true, dite_false]
      exact congrArg (Except.error ∘ Refusal.rules) (hx.choose_spec.unique h)

/-! ## Files that an exact reader does not take -/

section Refusals

variable {read : Reader} (h : ReadExact read) (unique : Unique)
include h unique

/-- What it reads from lines of canonical JSON is the snapshot with those lines. -/
theorem ReadExact.lines {vs : List J} {s : Snapshot} (hr : read (joined vs) = .ok s) :
    vs = s.lines := joined_injective unique ((h _ s).1 hr).2.2

/-- A twin, an unknown name, a gap in the ids and whatever else `Ok` refuses. -/
theorem ReadExact.refuses_ill_formed {s t : Snapshot} (hs : ¬ s.Ok) : read s.encoding ≠ .ok t :=
  fun hr => hs (lines_injective (h.lines unique hr) ▸ ((h _ t).1 hr).1)

/-- A file with lines missing or added, wherever they stood and however many, since the manifest gives
the count. A cut at the end of a line is one of these. -/
theorem ReadExact.refuses_count {s t : Snapshot} {vs : List J}
    (hn : vs.length ≠ s.builds.length + s.files.length) :
    read (joined (jManifest s :: vs)) ≠ .ok t := fun hr => by
  have hl := h.lines unique hr
  have hm : jManifest s = jManifest t := (List.cons.inj hl).1
  have := congrArg List.length hl
  rw [← lines_length hm] at this
  simp [Snapshot.lines] at this
  exact hn this

theorem ReadExact.refuses_cut {s t : Snapshot} {n : Nat} (hn : n < s.lines.length) :
    read (joined (s.lines.take n)) ≠ .ok t := by
  cases n with
  | zero => exact fun hr => nomatch h.lines unique hr
  | succ n =>
    simp only [Snapshot.lines, List.take_succ_cons] at hn ⊢
    refine h.refuses_count unique ?_
    simp only [List.length_cons, List.length_append, List.length_map, List.length_take] at hn ⊢
    omega

/-- The fields of the manifest are these, in this order: none is unknown, missing or repeated. -/
theorem ReadExact.names {ms : List (String × J)} {vs : List J} {s : Snapshot}
    (hr : read (joined (.obj ms :: vs)) = .ok s) :
    ms.map Prod.fst = ["version", "rules", "builds", "files", "entries", "repos", "extractors"] := by
  have hl := (List.cons.inj (h.lines unique hr)).1
  simp only [jManifest, JsonText.Value.obj.injEq] at hl
  simp [hl]

end Refusals

/-! ## Wrong programs -/

namespace Examples

/-- A reader that does not check `Ok`, and so takes a scan of no repository. -/
theorem trusting_reader {read : Reader} (unique : Unique)
    (hr : ∀ s : Snapshot, read s.encoding = .ok s) : ¬ ReadExact read := fun h =>
  h.refuses_ill_formed unique (s := { small with repos := [], files := [] }) empty_refused.1 (hr _)

theorem names : toString version = "6" ∧ toString 1 = "1" ∧ toString 4 = "4" ∧ toString 5 = "5" := by
  simp [← String.toList_inj, version, toString, Nat.toList_repr, Nat.toDigits_of_lt_base]

/-- A reader that says nothing of why. -/
theorem silent_reader : ¬ ReadExact (fun _ => .error .malformed) ∧
    ¬ ReadVersion (fun _ => .error .malformed) ∧ ¬ ReadRules (fun _ => .error .malformed) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact nomatch (h _ small).2 ⟨small_ok.1, small_ok.2, rfl⟩
  · refine nomatch (h "{\"version\":5}".toUTF8 5).2 ⟨by decide, .inl ⟨⟨"}", by simp, .empty, ?_⟩, ?_⟩⟩
    · rw [names.2.2.2]; decide +kernel
    · decide
  · refine nomatch (h "{\"version\":6,\"rules\":1,".toUTF8 1).2 ⟨by decide, by decide, .empty, ?_⟩
    rw [names.1, names.2.1]; decide +kernel

/-- An old report. It holds a `null`, and its version stands at its end. -/
def oldReport : ByteArray := "{\"commit\":null,\"version\":4}\n".toUTF8

theorem oldReport_version : OtherVersion 4 oldReport := by
  refine ⟨by decide, .inr ⟨?_, ⟨"{\"commit\":null,".toUTF8, by rw [names.2.2.1]; decide +kernel⟩, by decide⟩⟩
  rintro m ⟨c, -, h⟩
  obtain ⟨r, hr⟩ := starts_iff.1 h
  have e : bytes "{\"version\":" = [123, 34, 118] ++ bytes "ersion\":" := by decide +kernel
  have o : oldReport.data.toList.take 3 = [123, 34, 99] := by decide +kernel
  simp only [bytes_append, e, List.append_assoc] at hr
  rw [hr] at o
  simp at o

/-- A reader that looks at the start of the file alone says nothing of an old report. -/
theorem front_reader {read : Reader} (h : read oldReport = .error .malformed) : ¬ ReadVersion read :=
  fun hv => nomatch h.symm.trans ((hv _ 4).2 oldReport_version)

/-- A writer that writes nothing. -/
theorem silent_writer : ¬ WriteExact (fun _ => none) := fun h =>
  nomatch (h small _).2 ⟨small_ok.2, rfl⟩

/-- A writer that writes a number above the bound. -/
theorem boundless_writer {write : Writer} {b : ByteArray}
    (h : write { small with rules := Query.maxNumber + 1 } = some b) : ¬ WriteExact write :=
  fun hw => absurd ((hw _ b).1 h).1 (by decide +kernel)

/-- A writer that writes the file of another snapshot. A reader with the same mistake would bring the
first one back, so no round trip refuses this. -/
theorem other_writer {write : Writer} (unique : Unique) {s t : Snapshot}
    (h : write s = some t.encoding) (hne : s ≠ t) : ¬ WriteExact write := fun hw =>
  hne (encoding_injective unique ((hw _ _).1 h).2).symm

/-- One that leaves out the files that were not read, so that a gap is lost. -/
theorem dropping_writer {write : Writer} (unique : Unique)
    (h : write every = some
      { every with files := every.files.filter (!·.isSkipped) }.encoding) : ¬ WriteExact write :=
  other_writer unique h (by decide +kernel)

/-- `small` with nothing that a person read of its repositories. -/
def unreviewed : Snapshot :=
  { small with repos := small.repos.map fun r => ⟨r.name, r.url, r.commit, r.licence, r.unnamed, [], []⟩ }

/-- One that forgets what a person read of the repositories, so that no call has a release. -/
theorem forgetting_writer {write : Writer} (unique : Unique)
    (h : write small = some unreviewed.encoding) : ¬ WriteExact write :=
  other_writer unique h (by decide +kernel)

/-- One that swaps the start and the length of a span. -/
theorem swapping_writer {write : Writer} (unique : Unique)
    (h : write (withFound [⟨0, ⟨"go.module", [⟨"path", ⟨7, 6⟩, "x/shop"⟩]⟩⟩]) = some
      (withFound [⟨0, ⟨"go.module", [⟨"path", ⟨6, 7⟩, "x/shop"⟩]⟩⟩]).encoding) :
    ¬ WriteExact write := other_writer unique h (by decide +kernel)

end Examples

end Mitos.Snapshot
