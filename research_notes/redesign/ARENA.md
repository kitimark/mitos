# How the design was chosen

The first draft was one design by one author, with its rivals as columns of a table. So three agents with fresh context each wrote a design and
a Lean sketch from the same brief and evidence. They did not see the draft or the criteria. The criteria were fixed first. A
fourth agent judged all four designs under shuffled labels. The author of the draft scored them before reading the judge.

| Design | Judge, of 30 | Draft's author, of 30 |
|---|---|---|
| Ledger of links and a walk | **25** | **29** |
| Account of evidence: rules as clauses, audited | 22 | 24 |
| Ledger of written names | 20 | 22 |
| First draft: build units and fixed chains | 17 | 22 |

Criteria: fits the evidence, guarantee, cost of growth, simple shape, helps the first use, path.

**Limits.** All agents and the author use models of one vendor, so they can share a blind spot. The draft's author also did the
grafting. All four designs agree that readers need no proof and that completeness has to be stated. They had the same
evidence, so this agreement is weaker than it looks.

## What the judge broke

| Design | Found by running it | Now |
|---|---|---|
| Winner | A check that no CI lane runs vanished, and the answer said "complete" | `mustLead` and `stuck` |
| Winner | Only the first report for a relation counted, so a second reader's hole was lost | One report for each, enforced at admission. `merge` keeps both sets of holes |
| Winner | "No hole is a false alarm" was too strong | Reworded |
| First draft | A chain of two imports gave no check, and nothing unread | Replaced by the walk, which repeats a step |
| First draft | A "none" answer named no reader | The answer names each reader that it leans on |
| Written names | A use through an alias was missed in a "complete" answer | `text_accounts` states that links have to be spelled |
| Account | Rows from old claims stayed after an edit, with no source named | The winner drops them |

## What was moved into the winner

- From the ledger of names and the account: the text check, and refuting a reader with one example.
- From the first draft: units from the build tool alone, readers and capabilities that stay, and the owner's decision before step 3.
- From the judge: a reader has to earn "I missed nothing" (`untested`), and `checks` says what has not run.
- New: the proof that every question gets an answer.

## What was left out

- Rules as clauses. They are the fallback if a walk cannot follow a real question.
- The list of every use of a name. In ten past changes it did not help agents.
- Deleting `GoEnv`, `GhaUses` and `DeployBinding`, as three designs proposed at least in part.
