# Mitos

*Follow the thread across your codebase.*

`mitos` reads code by its names, follows who uses what, and says when a link may be missing. It knows Lean, Go, TypeScript, JavaScript, C and C++.

| Question | Command |
|---|---|
| What is the code of this function? | `mitos show` |
| Who uses it, and what do I have to edit with it? | `mitos uses` |
| What does it lead to, and what leads to it? | `mitos ask` |
| What does my change touch? | `mitos impact`, and for Lean `mitos checks` |

## Try it

```bash
curl -fsSL https://raw.githubusercontent.com/kitimark/mitos/main/cli/get.sh | bash   # a download, into ~/.local/bin
cd <your project>
mitos show Server.Get        # its code
mitos uses Server.Get        # who uses it
mitos impact                 # what a change that is not committed touches
```

[The guide](cli/README.md) has the commands, [what an answer says](cli/README.md#what-an-answer-says), how it works, what is proved and what is not. This is an experiment: names and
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
