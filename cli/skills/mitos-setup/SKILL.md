---
name: mitos-setup
description: "Writes and repairs mitos.toml, which says how a project is wired and lists its checks. Use for /mitos-setup, after `mitos setup`, or when an answer is open because of mitos.toml."
disable-model-invocation: true
---

# Set up mitos.toml

```bash
mitos setup    # drafts mitos.toml for the languages that are here, and never replaces one
mitos doctor   # which programs are missing, what cannot be read, and which Lean files no check builds
```

1. `use` says what `mitos ask` follows: `grpc` for Go, with or without gRPC, and `lean` for Lean.
2. A Lean project has a draft of its checks. Compare each `[[check]]` with the CI files, and correct what is wrong.
   Any other project has none, because `mitos checks` does not follow its build. Write rows only if the user wants them.
3. Add what no tool can see:
   - `when`: when CI runs it, in words. `pr = false` if no pull request runs it.
   - `builds`: Lean files that a test compiles by itself, such as `tests/cases/**`.
   - `reads`: test data and other files that it reads.
   - `ignore`: commands of CI that check nothing.
   - `skip`: files that need no check, such as `docs/`.
4. Where work is handed over as data, `mitos ask` stops. If the user asks about what happens after that, add one row for each place:

   ```toml
   [[link]]     # a put goes through the raft log, and is applied later
   rel = "uses"
   from = "server/etcdserver.EtcdServer.Put"
   to = "server/etcdserver/apply.applierV3.Put"
   at = "server/etcdserver/apply/uber_applier.go:136"
   ```

   Read the code on both sides first. An answer names `mitos.toml` as its source for it.
5. Run `mitos doctor`. For each line, fix it, or tell the user why it stays.
6. Ask the user to read the list of checks. Delete `draft = true` only after that, and never without a list.

**Reply:** what you added that the draft did not have, and what `mitos doctor` still lists.
