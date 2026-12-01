# kitimark mode: the Provenance record

The root, and an agent that publishes the Provenance record, read this file (the table under the
opening of `SKILL.md`). A section named without a file is in this file or in `SKILL.md`.

- The root also publishes exactly one `mitos-provenance:v2` section in the Provenance record
  issue (#586), below its human lines, using `mitos-gate provenance render <owner/repo>
  <payload.json>` from main. That issue carries no human sections. It may still hold one empty
  `## In flight` table and a `## Record` heading under it. No tool reads them since #527, so
  the body reads the same with them and without them.
  The renderer validates the complete section through the shared decoder. It writes exact markers
  and a text fence that holds uppercase UTF-8 hex, wrapped at 64 characters with LF. Supply
  compact, sorted source-schema-v1 payload bytes from a JSON encoder (`jq -cS` for these ASCII
  fields). The renderer refuses noncanonical input rather than silently overwriting duplicate
  keys. Do not hand-format the section. Existing v1 JSON sections stay readable, with their exact
  legacy interpretation. New publication always uses v2. The physical payload cap remains 131072
  bytes, and the issue body cap remains 262144 bytes. Hex wrapping limits native rendering to
  64528 decoded bytes. The renderer refuses a larger valid legacy source, with empty stdout.
  Preserve every event and stop on refusal. The source schema and the archived record stay v1.
  Local round trips do not prove publication. After the owner merges, the root must read the
  current Provenance record issue, publish current real facts, read back the exact machine bytes
  and run the deployed shared decoder (#483).
  The decoded object has `version: 1`,
  `repository: "owner/repo"`, and `pulls: [...]`. Each pull has `number` and a `verdicts` list,
  which may be empty before any review completes. A PR that the `claude` app opened also has an
  `author` object whose `provider` is `claude`. Without one it holds as `author-unrecorded`, and
  with another provider as `record-not-claude`. A PR that an outside agent's app opened has no
  `author` key, and the root never writes one there. Its author is the app's claim (see `references/verdicts.md`,
  Outside authors), and an author in its entry holds it as `record-beside-claims`. So each publish drops
  an author that an earlier publish wrote for an open outside PR. A merged PR's entry keeps its
  author. `"author": null` is malformed, so leave the key out. The author fields are `head`
  (the full SHA), `provider`, `actor` (the stable real giver), `actualModel` (the reported exact
  ID, or null), and an optional `requestedModel` (only the requested text). Each verdict has the
  same identity and head fields, plus `effort` (`low`, `medium`, `high`, `xhigh`, `max` or null),
  `result` (`pass`, `fail`, `hold` or `wordingOnly`), a distinct positive `order`, and a public
  `https://github.com/owner/repo/pull/N#...` evidence link. The canonical Claude provider is
  `claude`. A model family never supplies the provider. Model IDs such as `claude-sonnet-5-5`
  share a family key with legacy `sonnet`, while the exact ID is kept. Requested aliases and
  unavailable runtime identities remain unknown, even when a configured role says Opus. When
  publishing an update, keep all adverse events with their real giver and order. A supplemental
  low-effort PASS does not veto sufficient independent evidence. The existing independent
  Claude/root wording-only classification is the only wording-only exception. It requires a known
  reported author model. An unknown author still needs the independent PASS in `references/verdicts.md`. The block is a
  manual trusted-root assertion, checked against actual launch and review evidence. It is not
  runtime authentication or proof of which shared-account writer edited the issue. Schema and
  evidence URLs do not prove those facts or detect an omitted adverse event (#327, #117).
  Missing, malformed, duplicate or unrecognized source data holds with no prose fallback. The hook
  also holds when its main-built decoder or local carry evidence is unavailable. It does not fetch
  or build within its 15-second budget. Raw snapshot reads keep effort, requested text and
  evidence. Canonical version 1 keeps truthful author and verdict facts. It uses source admission
  to gate eligibility without inventing a factual HOLD or owner speech.
