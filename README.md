# Mitos

*Follow the thread across your codebase.*

`mitos` follows the links of a project and says when some may be missing. An answer of `checks` starts with `COMPLETE` or `OPEN`, and an
open one says why. One of `ask` and `uses` says [what can be missing and what can be wrong](cli/README.md#what-an-answer-says). It answers two questions:

| Question | Command | For |
|---|---|---|
| I changed this file. What do I have to build and test? | `mitos checks` | Lean projects |
| What does this function reach, and what reaches it? | `mitos ask` | gRPC between Go services, Lean declarations, and wiring that a project describes |

## Try it

```bash
curl -fsSL https://raw.githubusercontent.com/kitimark/mitos/main/cli/get.sh | bash   # a download, into ~/.local/bin
cd <your project>
mitos setup                                              # drafts mitos.toml, and installs small skills for agents
mitos checks                                             # what the changes since the main branch can break
mitos ask server/application.Server.Get --use grpc       # what a function reaches, through each service
```

[The guide](cli/README.md) has all commands, what is proved, and what `mitos` does not see. This is an experiment: names and
files can change without notice.

## What is in this repository

| Path | What it is |
|---|---|
| [`cli/`](cli/README.md) | The program `mitos`, its readers and its proofs |
| `examples/acme/` | Readers in an older form: plugins in Lean, each with a reviewed model and a proof that it reads files right |
| `core/` | What the plugins are stated and proved with, and the proved rules of the old `mitos` |
| `gate/`, `gate-test/` | `mitos-gate`, which accepts a plugin only with its proofs, and the checks of CI |
| `eval/` | Labels written by hand, independent readers, and the attacks that the gate must reject |
| `tools/` | Tools for work on Mitos |
| `run/` | The list of 13 pinned repositories that tests and reports use |
| `docs/`, `plan/`, `reports/`, `research_notes/` | How work is done, plans, and measurements |

[The architecture](docs/architecture.md) says how the parts fit. [How work is done](docs/process.md) has the checks and the
rules. The open work is in the [milestones](https://github.com/kitimark/mitos/milestones).

## The old `mitos`

Until December 2026 a program of the same name scanned pinned repositories and answered `trace`, `impact`, `path`, `providers`,
`consumers`, `explain` and `graph`. It is gone ([#1686](https://github.com/kitimark/mitos/issues/1686)), with its folder `run/`.
Nothing here answers which repository depends on which package, or where a deployment sends a call. The
[last version](https://github.com/kitimark/mitos/tree/ab4599a426faf61a95c8ead25517a8cfb4500dd0/run) is in the history.
