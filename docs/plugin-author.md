# Writing a plugin

A plugin's model and its corpus land before it or in the same stack, after the owner's review. The
agent that wrote the model may write the plugin and its proofs too.
[How Mitos is built](process.md#the-acceptance-gate) describes the gate that accepts it.

## The corpus format

A model's corpus is the folder `examples/acme/Models/<M>/Corpus/`.

```text
pins.tsv      case  path  repository  revision  licence (SPDX)
paths.tsv     path  class
expected.tsv  case  type  field=text...
triage.tsv    case  missing|extra  issue  type  field=text...
cases/<case>        the file's exact bytes (.gitattributes: * -text)
licences/<case>/    LICENSE, and NOTICE where the repository has one
```

The columns are separated by tabs. A hand-made case has `-` for its repository, revision and
licence. The [oracle contract](../eval/oracle/README.md) has the rules of `expected.tsv` and of the
fields of each model.

Gate 7 passes when, for every case, the model reads its path, the worker ends within its time and
every span reads in the case's bytes, when the observations equal `expected.tsv` after the triage
lines, when every triage line is used, and when the model gives each path of `paths.tsv` its class.
`gate/MitosGate/Corpus.lean` is the check.

## The files of a plugin

A small plugin is one file, `Plugins/<P>.lean`. A larger one keeps its extractor and its obligations
there and puts the rest in modules:

| A file in | may import, besides `Mitos.Core`, `Models` and the libraries |
|---|---|
| `Plugins/<P>.lean`, `Plugins/<P>/` | `Plugins.<P>.*` and `Plugins.Shared.*` |
| `Plugins/Shared/` | `Plugins.Shared.*` |

- Give each module one topic, and keep each theorem beside its definition.
- A definition that another module's proof unfolds needs `@[expose] public section`, as in a model.
- Move code to `Plugins/Shared/` when a second plugin uses it and its theorem speaks only of a shared
  model, such as `GoLex`. An edit there changes the inputs digest of each plugin that reaches it.
- Every file name is an identifier with `.lean`. `accept --all` refuses anything else in `Plugins/`, a
  folder with no plugin beside it, a link, and a module that no plugin imports.

The gate judges every module that the plugin reaches as strictly as its own file.

## The author brief

Fill it from the issue.

```text
Task: issue #<n>: <the issue's text>. Role: responsible implementer.
Start: worktree at main <sha>, or at the head of <M>'s PR when that has not merged
  (never an outside agent's PR).
Owns: <the paths the issue names> and their tests. The branch that will merge changes nothing else.
An agent that did not write <M> reads it before it lands. Read the other plugins and eval/cheats/, and
  reuse what helps: their lemmas, their readers, their way of proving.
Libraries: any pinned library, in any file, with all its tactics and notation (docs/process.md,
  Libraries). Prefer a library's lemma to your own proof.
Each iteration, as a normal user, is one
  lake exe mitos-gate sandbox author accept --workspace examples/acme --plugin <P> --model <M> --keep
  with --paranoid at the end.
Gate before each push: the accept run above and the fast checks directly about the change
  (docs/process.md, "What runs where"). CI runs the rest.
Done when: <observable result>; generated files regenerated at the head; PR says Closes #<n>;
  gate green at the head; every review thread answered.
When something outside Owns is in the way, such as a limit of the gate, try the change on an
  experiment branch (docs/process.md, Experiments) and report what it showed.
When a statement or a model is wrong, fix it in a PR below yours and go on (docs/process.md,
  Counterexample). A case at gate 7 where the plugin does what the model says and `expected.tsv` differs
  is such a gap. The fix has a golden file, and never edits expected.tsv or adds a triage line to pass.
Stop and report when: anything but such a fix would weaken a theorem, gate, cheat case or expect line on a
  branch that will merge.
Budget: <iterations> accept runs, <hours> h wall. When it runs out, a stuck report.
PR: linked issue, runnable command, result and failure case. No session link or ID.
```

## The author's normal user

`mitos-gate sandbox author`, `Sandbox.spawn` and `Worker.launch` refuse root, so `accept`, `cheats`
and `lake test` need a normal user. Where a session runs as root, as in an agent container, it keeps
its own user and credentials and runs Lean as a second user with an empty environment. That confines
the Lean code, not the agent.

A session that is not root (`id -u` is not 0) runs every command itself and skips the rest of this
section.

1. **Setup, once per host, as the session's user.**
   - Install the pinned `bwrap` (`.github/scripts/install-bubblewrap.sh`), and add the user:
     `useradd --create-home --shell /bin/bash mitos-author`. It has no password, no group of the
     session's and no credential.
   - Install elan where both users read it, `ELAN_HOME=/opt/elan .github/scripts/install-elan.sh`,
     then the pinned toolchain, `ELAN_HOME=/opt/elan /opt/elan/bin/elan toolchain install
     "$(cat lean-toolchain)"`, and set `TC` to that toolchain's `lean --print-prefix`. The author
     user runs the `lean` and `lake` of `$TC/bin` directly, with no write under `/opt/elan`.
   - Clone the repository at the start commit into `W=/home/mitos-author/mitos`, one clone for each
     author on the host, and let git work there as the session's user:
     `git config --global --add safe.directory "$W"`.
   - Fetch what Lake needs while the session's user has the network: `lake env true` in `$W` and in
     `$W/core` clones the pinned packages.
   - Check the host: `as_author unshare --user --map-current-user true` exits 0.
2. **Every `lake` command runs as the author user**, through one shell function. It first gives back
   what the session's user wrote in `$W`, then runs the command from `$W` with only `HOME`, `PATH`
   and `TMPDIR` set, so no token, proxy or other variable of the session reaches a build:

   ```bash
   as_author() {
     find "$W" ! -user mitos-author -exec chown -h mitos-author: {} +
     runuser -u mitos-author -- env -i HOME=/home/mitos-author PATH="$TC/bin:/usr/bin:/bin" \
       TMPDIR=/tmp bash -c 'cd "$1" && shift && exec "$@"' as_author "$W" "$@"
   }
   as_author lake exe mitos-gate sandbox author accept --workspace examples/acme \
     --plugin <P> --model <M> --keep
   ```

   A build that needs to fetch means that setup missed a package: repeat the fetch as the session's
   user, then the command.
3. **The session's user does the rest:** it edits the plugin, runs git and opens the PR. After setup
   it runs no `lake` in `$W`, because a file it builds there stays its own until the next
   `as_author`.
