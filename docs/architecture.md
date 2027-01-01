# Mitos architecture

Mitos has two parts. The program `mitos` in [`cli/`](../cli/README.md) answers questions about a project. The older part accepts
plugins that read files, with proofs that they read them right. The two share the pinned libraries and no code.

## The program

```text
source ─ readers ─ IR ─ solver ─ check ─ links + holes ─ walk ─ check ─ answer: names, what can be missing, what can be wrong
                    │                                     │
          rules: what a library does          question: a table of wires (mitos.toml)
```

| Part | What it does |
|---|---|
| A reader | Asks the compiler of one language, and translates what it says. It follows no value and knows no library |
| The IR | One small language in Lean for what runs, the same for each language |
| A rule | Says once what a function of a library or a protocol does, such as gRPC |
| The solver | Finds which value gets where. A check accepts what it found, or stops with an error |
| A hole | Says where a link can be missing, because something could not be read |
| A wire | Says which links a question follows, from one kind of thing to another |
| The walk | Follows the wires from a start. A check accepts what it found here too |

- **The joining is proved in parts, the reading is not.** If the readers tell the truth and the rules are right, an answer that met no hole lacks nothing. The answer names
  the readers. [What is proved](../cli/README.md#what-is-proved) lists the theorems, and what is missing between them.
- **Silence is a hole.** What nobody read, or what changed since, stands in the line `missing` of the answer.
- **A link that only fits is not one that the code writes.** The line `wrong` says how many names need one.
- **A project can add a reader** in Lean, with or without a proof.

`mitos checks` follows imports, Lake targets, the checks of `mitos.toml` and the scripts that they start. `mitos ask` follows the
wires. [Where each fact comes from](../cli/README.md#where-each-fact-comes-from) has the readers.

[The redesign](../research_notes/redesign/README.md) says why it is built like this, and what was compared.

## The plugins and their gate

A plugin of `examples/acme/Plugins/` reads one kind of file, such as `go.mod`. Its model in `examples/acme/Models/` says in Lean
which observations a file holds. A person reviews the model, and the plugin has a proof that it reports exactly those.

`mitos-gate` accepts a plugin only if the file is clean, the proofs are of the statements that Mitos generates, only the standard
axioms are used, and the plugin gives the expected rows on its corpus. [The acceptance gate](process.md#the-acceptance-gate) has
each step, and `eval/cheats/` the attacks that it must reject.

`core/Mitos/Core.lean` and the six modules that it loads are what a plugin is stated with. The other modules of `core/Mitos/` are
the rules of the old `mitos`, with their proofs. Only `mitos-score` in
`eval/score/` still runs some of them, to compare the plugins with labels.

## The labels

People wrote these answers by reading the source, before the code that they test. They do not depend on any program here.

| Folder | What it has |
|---|---|
| [`eval/oracle/trace/`](../eval/oracle/trace/README.md) | A gRPC call between small Go services, and one in Kubernetes |
| [`eval/oracle/leanimport/`](../eval/oracle/leanimport/README.md), [`leanimpact/`](../eval/oracle/leanimpact/README.md) | Which file a Lean import means, and what a changed file can affect |
| [`eval/oracle/leandecl/`](../eval/oracle/leandecl/README.md) | Which Lean declaration uses which |
| `eval/fixtures/` | Which repository depends on which, for `mitos-score` |
