---
name: mitos-setup
description: "Writes and repairs mitos.toml, the list of a project's checks. Use for /mitos-setup, after `mitos setup`, or when an answer is open because of mitos.toml."
disable-model-invocation: true
---

# Set up mitos.toml

```bash
mitos setup    # drafts mitos.toml from CI, and never replaces one
mitos doctor   # what opens every answer, and which Lean files no check builds
```

1. Compare each `[[check]]` of the draft with the CI files. Correct what is wrong.
2. Add what no tool can see:
   - `when`: when CI runs it, in words. `pr = false` if no pull request runs it.
   - `builds`: Lean files that a test compiles by itself, such as `tests/cases/**`.
   - `reads`: test data and other files that it reads.
   - `ignore`: commands of CI that check nothing.
   - `skip`: files that need no check, such as `docs/`.
3. Run `mitos doctor`. For each line, fix the table, or tell the user why it stays.
4. Ask the user to read the list. Delete `draft = true` only after that.

**Reply:** what you added that the draft did not have, and what `mitos doctor` still lists.
