# Slice `ask`: from the output of a reader to an answer about code

Verdict: ISSUES. Revision `ab4599a426faf61a95c8ead25517a8cfb4500dd0`. Nothing was committed. All runs are of the real `mitos` of this revision.

In short:

- The theorems of `Mitos/` start at a `Ledger`. The ledger is made by `Found.parse` and `wired`, about 140 lines that nobody proved. Six
  wrong `COMPLETE` answers come from there when a reader or an extension prints something odd, and one comes from the cache with **real Go code**.
- Both functions can be made pure and proved with little work. All three prototypes compile with no `sorry` and the standard axioms:
  "no line is lost" and "a true line gives a true part"; "each link, hole and unit of a source is in the ledger"; "a `*` leaves out no name that
  leads anywhere". The first two behave as today on all that I compared.
- One statement of `readers/README.md` is false today, and is proved for a one-line fix.

## 1. Responsibilities

| File | What is in it | Mixed IO and decision |
|---|---|---|
| `Found.lean` (180) | texts and places 16-43 (`Span`, `textHash`, `Place`); groups 45-61, 81-104 (`Group`, `spelling`, `lastPart`, `inFolder`, `inside`); what a reader said 63-79, 105-111; the line format and the ledger parts, all in `parse` 115-178; `unique` 93 | `parse` is pure, but one loop with 10 mutable values, 64 lines in all, decides three things: what one line means, which groups exist, which parts there are |
| `Reader.lean` (162) | the table of readers 19-72; the build of one 74-116; the cache of outputs 118-139; what a failed reader means 141-151; run and parse 153-160 | `kept`: when an old output counts. `Reader.failed`: whether a failure opens the answer |
| `Extension.lean` (71) | ask for `wants`, check the proof, run it | `Wants.read` chooses the calls that the extension gets (56-57) |
| `Wired.lean` (187) | gather (IO) 43-64; **assemble, pure but inside of the same IO function** 65-123; look up a name 125-142, 162-170; a walk 144-160, 172-185 | `wired`: 81 lines, IO only in the first 22 |
| `Config.lean` (121) | the format 19-70; read one table 72-95; load and check 97-119 | `Config.load`: the last three checks are pure |
| `Code.lean` (129) | text of the project for the printed answer | reads files in `codeOf` and `found` only. It never changes an answer |
| `Ask.lean` (104) | choose what to show, and write it, in one function of 62 lines (33-94); JSON 96-104 | none |
| `Lead.lean` (69) | decide (22-41), text, JSON | `lead` is IO only for a `throw` |
| `Rules.lean` (57) | decide (19-50), text | `judge` is IO only for a `throw` |
| `Main.lean` | options 85-117; why nothing is found 119-140; ask 142-168; rules 170-176 | `nothing` reads files and decides |

## 2. What can be wrong, from the worst

1. **When an old output still counts** (`Reader.lean:120`, `:156`). Wrong today, see B1 and B2. No theorem helps: what a tool reads is not in Lean.
   A test is the better tool.
2. **The unit and relation that nobody read** (`Wired.lean:65-77`). Wrong today, see B3. A theorem is the right tool.
3. **What a line means** (`Found.lean:128-170`). Wrong today, see B4 to B7.
4. **Lines to parts** (`Found.lean:171-177`). Right today. Proved in the prototype.
5. **Sources to ledger** (`Wired.lean:62-123`). Keeps all today. Proved in the prototype.
6. **What a `*` stands for** (`Wired.lean:164`, used by `Lead.lean:26` and `Rules.lean:45`). `leads_no` takes it as an assumption (`hn`, `hf`), and nothing
   showed it. Proved for the code as it is.
7. **The verdict of a rule** (`Rules.lean:19-50`). `never_holds` is about one start. That all starts and the `*` together give `[holds]` is not proved. Looks right. Not prototyped.
8. **A slip in `mitos.toml` that is not reported.** Wrong today, see B8. Tests are enough.

### Prototype 1: `ask-facts.lean`, 306 lines, about 130 of them proofs

`Found.parse` becomes `Fact.ofJson` (one line is one fact or an error, no state) and `Found.ofFacts` (all facts at once).

```lean
/-- The trusted sentence, for the lines of a reader and not for what we made of them. -/
def Tells (fs : List Fact) (g : Groups) (u : String) (W : World) : Prop :=
  ∀ l, W l → (∃ w, .read u l.rel w ∈ fs) → .link u l ∈ fs ∨ ∃ h, .hole u h ∈ fs ∧ h.covers g l = true

theorem Found.part_true (h : Found.ofFacts fs = .ok f) (hp : p ∈ f.parts) (ht : Tells fs g p.unit W) : p.True g W
theorem Found.keeps (h : Found.ofFacts fs = .ok f) :
    (∀ u l, .link u l ∈ fs → l ∈ f.links) ∧ ∀ u o, .hole u o ∈ fs → o ∈ f.holes
theorem Found.parse_lines (h : Found.parse' name rels text = .ok f) :
    ∃ fs, Found.ofFacts fs = .ok f ∧ ∀ l ∈ lines text, ∃ x ∈ fs, (Json.parse l).bind (Fact.ofJson name rels) = .ok x
theorem lines_read_back … : (∀ l ∈ p.links, ∃ j ∈ p.lines, Fact.ofJson name rels j = .ok (.link p.unit l)) ∧ …holes
```

- `part_true` gives exactly what `Ledger.accounted` asks for. So the trusted sentence moves from our data to the lines that a reader prints.
- `lines_read_back` closes a gap in what is said of a proved extension. `Proved.part_true` is about `Extension.part`, but `mitos` uses the lines that were
  printed and read again. It is proved for JSON values. That `Json.parse (j.compress) = j` is not proved in Lean's library. A property test fits there.
- What stood in the way: the loop with mutable maps. A small `bucket` with one lemma (`mem_bucket`, 12 lines) replaces it.
- **It does the same as today.** Compared as a compiled program with the real `Found.parse`: 5,000 changed copies of real outputs of all three readers and
  40,000 of a small one with all kinds of lines (a line dropped, doubled, swapped, cut, a field dropped or changed, fields of two lines mixed).
  45,000 the same (24,038 read, 20,962 refused), 0 different. For 3,031 refused ones another line is named first, or the group has the reader's name in front.
- Not covered by it: `parse_lines` says that a line became *a* fact, not that it was the only one in that line. That is B4.

### Prototype 2: `ask-assemble.lean`, 240 lines, about 80 of them proofs

`wired` becomes `gather : IO Gathered` (22 lines, all of the IO) and `Gathered.assemble` (pure), cut into `filled`, `apart`, `known`, `extended`, `mine`, `vouched`, `ledger`, `spots`.

```lean
theorem kept_part (hp : p ∈ G.sources) : ∃ p' ∈ …, p' ∈ (G.ledger b).parts ∧ Keeps p p'   -- same unit, who, read, links; no hole less
theorem Keeps.part_true (h : Keeps p p') (ht : p.True g W) : p'.True g W
theorem kept_unit (hp : p ∈ G.sources) : p.unit ∈ (G.ledger b).units
theorem left_out (h : LeftOut G u r) (hu : u ∈ (G.ledger true).units) :
    ∃ o ∈ (G.ledger true).holes G.rels, o.rel = r ∧ o.src = .any ∧ o.dst = .any
```

- `left_out` says: a relation that no source read in a unit opens the answer. **It is false for the code of today** (B3). `strict := true` is the fix: a
  reader does not speak for its own relations as "another language".
- Same as `wired` (units, parts, holes, spots, spans, failures, and who is in each group) on `examples/acme` with its extension and with two planted wrong names, on
  `examples/shop`, a small Go project, this repository with `--use lean` (10,040 links), and two with a fake reader. The fix changes nothing on the real ones.
  It changes the one of B3.

### Prototype 3: `ask-unlisted.lean`, 47 lines, 25 of them proof. No change to the code

```lean
theorem Wired.unlisted_nil (h : w.unlisted q = []) (hs : /- the ends of known links are in `spots` -/) (ha : Accounted w.graph.ledger q.rels W) :
    ∀ l, W l → ∀ x ∈ q.wires, x.rel = l.rel → (x.source, l.near x.given) ∈ w.spots
```

`hs` is about `Gathered.spots` and still has to be proved there. It is a fold over a `HashSet`, so the lemma has the same shape as `mem_bucket`.

### Next to prove, not tried

- `judge`: with `verdict = .holds` and `must = []`, no start that the pattern fits reaches a target. It needs `unlisted_nil`, `never_holds` and `Reach.back_iff`, and `judge` as an `Except`.
- `nearest` and the lists of `Walked.text`: what is shown and what is counted are all of it (`near ++ far = shown`). One case of `Written` tests it now.

### Where a theorem is the wrong tool

- **"A group that is not known has every name"** is the first line of `inside` (`Found.lean:100`). A theorem would say the definition again. The test in `Suite/Reader` is enough.
  What matters is that a name with two files is in the groups of both. It is false (B7).
- **The cache key.** "The same key gives the same output" cannot be said without the file system. What can be pure is a small `structure Seen` (tree, environment, sources, calls) that both
  sides use, so no field is forgotten, and `keeps (before after : Seen) : Bool`. Then one test for each input: change it, ask again, and compare with an answer without the cache.
  `later` in the suite `Contract` is that test for a tracked file only.

### Text and JSON apart from deciding

`Walked`, `Led` and `Judged` are already the decisions, and `json` reads only them. Only the text of `ask` decides more: which are near, what is a gate, what is
direct (`Ask.lean:33-94`). Make that `Walked.view : … → View` (lists of rows and counts) and let `View.text` write lines. A YES, NO or COMPLETE cannot
change there, so its value is small. Do it after #1808. Do not split `Lead` or `Rules`: 60 lines each, and the text needs the same cases as the decision.

## 3. Target files

| File | Its one job | Lines | From |
|---|---|---|---|
| `Mitos/Group.lean` | who is in a group | 70 | `Group`, `spelling`, `lastPart`, `inFolder`, `inside` as a function of the group |
| `Mitos/Line.lean` | the lines of a reader, written and read | 130 | `Fact`, `Fact.ofJson`, `Part.lines` and `Region.fields` of `Extension`, `lines_read_back` |
| `Mitos/Facts.lean` | facts to parts, and that nothing is lost | 140 | `bucket`, `partsOf`, `groupsOf`, `part_true`, `keeps` |
| `Cli/Place.lean` | places and spans in a text | 35 | `Span`, `textHash`, `Place` |
| `Cli/Found.lean` | what one source said | 60 | `Found`, `fail`, `ofFacts`, `parse` |
| `Cli/Readers.lean` | the table of readers | 80 | `Reader`, `readers`, `named` |
| `Cli/Cache.lean` | what is kept on disk, and when it counts | 70 | `home`, `alone`, `ownName`, `kept`, `Seen` |
| `Cli/Read.lean` | build a reader and run it | 65 | `built`, `Reader.failed`, `Reader.read` |
| `Cli/Gather.lean` | all IO of a question | 40 | first part of `wired` |
| `Cli/Assemble.lean` | sources to one ledger | 120 | rest of `wired`, `slip`, `kindsAt` |
| `Cli/AssembleProofs.lean` | that nothing is lost there | 90 | new |
| `Cli/Names.lean` | what a name in a question stands for | 80 | `names`, `Wired.find`, `Wired.unlisted`, `unlisted_nil` |
| `Cli/Walked.lean` | one walk, for printing | 45 | `Hop`, `Walked`, `walk`, `givenOf`, `givenText` |
| `Cli/Options.lean` | the options of a command | 45 | `Options`, `options` of `Main` |
| `Cli/AskCommand.lean` | `mitos ask` and `mitos rules` | 90 | `nothing`, `which`, `askNamed`, `rules` |

Stay as they are: `Extension`, `Config`, `Code`, `Lead`, `Rules`, `Ask` (until #1808 is in).

Imports: `Mitos.Ledger ← Group ← Line ← Facts`, `Cli.Place, Mitos.Facts ← Found ← Readers, Read, Extension ← Gather ← Assemble ← Names, Walked ← Code ← Ask, Lead ← Rules ← AskCommand`.
`Cache` needs only `Repo`, and `Read` and `Extension` import it. No cycle. `Before.lean` needs `home` only (`Cli/Before.lean:3`), so it would import `Cache` and not all readers.

- The first three go to `Mitos/`, because that folder is the part that is proved, `Part.lines` is already there, and an author of an extension gets it with the package. They use no IO and no language.
- `private` that has to be public: `byHand`, `kindsAt`, `slip` (the proofs can also use `import all`), `alone`. The proof of `lines_read_back` needs `import all` of
  `Lean.Data.Json.Basic` and `Lean.Data.Json.FromToJson.Basic`. `lake build --wfail` takes that.
- I would not split `Fact.ofJson` by kind of line. The order of the cases is the decision.

## 4. Order of the PRs

| # | What | How to show that nothing changed | Conflicts |
|---|---|---|---|
| 1 | Fix B1 and B2 (the cache). The only ones with real code | new cases in `Contract`: an ignored file, a folder outside, an edit during a read | none |
| 2 | Move: `Readers`, `Cache`, `Read` | moved lines only (`git diff --color-moved`), suites `Reader`, `Contract` | #1797 if it adds a file to the table |
| 3 | `Line`, `Facts`, `Group`: prototype 1 in place of `Found.parse` | the compare program, once, in the PR text; suite `Reader` | low. #1797, #1749 only if they add a kind of line |
| 4 | Fix B3 to B7, each with a case in `Suite/Reader` | changes behaviour. The real readers stay the same | none |
| 5 | `Gather`, `Assemble`, `Names`, `Walked`: prototype 2, and 3 with `hs` | compare with the old `wired` as above; `Acme`, `Names`, `Grpc` | #1753 (`--direct --in`) touches `walk`. Agree on the order |
| 6 | `judge`, `lead`, `walk` without IO, and the theorem for a rule | suites `Written`, `Acme` | #1808 in `Lead` |
| 7 | Fix B8 | cases in `Suite/Config` | none |
| 8 | `Options`, `AskCommand` out of `Main`; `Walked.view` | suites of `ask` | after #1808 and #1753 |

3 changes `Mitos/`, which is not one of the owner's paths. The new theorems are about the trusted sentence, so a second look helps.

## 5. Bugs, each with a run

Scripts are in `/tmp/claude-0/s/454364024775/scratchpad/out/ask-repro/`. Run them from a folder where they can make projects. The paths in them are of my worktree and scratchpad.

**With real code**

- **B1. A wrong COMPLETE: Go code that Git ignores, a folder outside, and a submodule are not in the cache key.** `Reader.lean:156` has the Git tree and, for Go, only `go env` (`:42`). The one for TypeScript
  has the ignored files (`:61`), the one for Go does not. `bash ign.sh`: `main` calls `gen.Run`, and `gen/` is in `.gitignore`, as generated code often is. After `Run` calls `other`,
  `mitos ask main` still says `COMPLETE … reaches 1 code`. Without `.git/mitos-read` it says 2. The same for `replace lib => ../lib` (2 and not 3), and for a file that was edited in a
  submodule (`bash sub.sh`, 1 and not 2). `readers/README.md:159` says "for exactly the files that it read".
  **Outside of my slice, same cause:** `mitos run` says `PASSED on exactly these files` for a check that now fails, if the file that broke it is ignored (`Passed.lean:16`):
  `echo gen > .gitignore; echo ok > gen; echo 'grep -q ok gen' > t.sh`, commit, `mitos run 'sh t.sh'`, `echo bad > gen`, run again: exit 0, and `sh t.sh` alone exits 1.
- **B2. A wrong COMPLETE that stays: an edit while a reader runs.** The tree is taken before the reader starts (`Wired.lean:51`), and the output is kept for that tree. `bash race.sh`: a file changes during the read and
  is put back. The next answer lacks a link and is `COMPLETE`, until the cache is removed. The reader is a fake one that takes 2 s. A real one takes 6 s to 2 min 40 s.
  Fix: take the tree again after the read, and keep the output only if it is the same.

**When a reader or an extension prints something odd. No reader of today does it.** `bash fake.sh <name> grpc.toml <name>.txt ask p.main`

- **B3. A relation that a reader never reports counts as read.** `noserves.txt` has no `read` line for `serves`: COMPLETE. `readers/README.md:24` says that this opens the answer. Cause: `apart` (`Wired.lean:74-77`)
  gives each unit all relations of all readers that its reader did not report, also the reader's own. Fix: leave out `r.rels`.
- **B4. A line with two meanings loses one.** A `name` line with a `hole` (`namehole.txt`), and a `read` line with `from` and `to` (`readlink.txt`): COMPLETE, and the hole or the link is gone.
  `Found.lean:158-170` takes the first that fits. Fix: a field that a kind of line does not have is an error.
- **B5. A unit that has only names is not there.** `nameonly.txt` lists `q.main` in the unit `v` and never says `read` for it: COMPLETE, and no "nobody read". In the same way an output with no line at all is a good one:
  `./fake.sh empty hand.toml empty.txt ask p.main` is `COMPLETE, given mitos.toml`, and an extension that prints nothing is COMPLETE too (`ext-says-nothing` in `ext.sh`).
- **B6. A lost call can be lost itself** (`ext.sh`). If `to` is the whole name and not as the extension asked for it, or `hole` is not a text, or a call has no `to`: COMPLETE (`Found.lean:131-134`, `Wired.lean:92`, `Extension.lean:56`).
- **B7. A hole that is too narrow.** A name that is listed with two files belongs to the last one only (`Found.lean:160`), so a hole of the first file does not cover it: `twofiles.txt`, `ask p.f` is COMPLETE, and OPEN without the second line.
  In 5 real outputs no name has two files. Also: an extension with the name `go` has its groups looked up among those of the reader `go` (`Found.lean:127`, and `Wired.lean:120`), so its hole goes away: `group-of-ext-named-go` in `ext.sh`.

**`mitos.toml`** (`Config.lean:70-95`, `Lake.lean:50-57`; `Suite/Config` says that a slip is an error)

- **B8. A value of the wrong kind is dropped without a word.** `[link]` for `[[link]]`: the link is gone and the answer COMPLETE (`more.sh`). `back = "true"`: the wire goes the other way (`toml.sh`).
  `never = ["a", 5]`: the second is not checked, and the rule says `[holds]`. `[[link]]` next to a text in the same list: the text is gone. `tables`, `strs?` and `flag` skip what does not fit. They
  belong to `Lake.lean`, so `Config` needs strict ones of its own.

**Not a wrong line, but not said to the user**

- A repository with `.ts` files and without `tsconfig.json` or JavaScript is not read as TypeScript at all (`Reader.lean:52-53`, `:66`). `mitos ask` is COMPLETE and `mitos doctor` does not name it (`more.sh`). `readers/README.md` says when the reader runs, and not that this is silent.

**Suspicions, not run**

- The key for a proved extension lacks the version of `readers/proof/Check.lean` (`Extension.lean:51`), so a new `mitos` with a stricter check still takes the old "proved".
- The Go reader with the root `.` in place of a whole path prints `read` for each relation and almost nothing else (4 lines and not 23 for `examples/acme`; this I ran). `mitos` always gives the whole path.
