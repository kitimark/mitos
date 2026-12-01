import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createPublicKey } from "node:crypto";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { verifyReviewArchive } from "../../gate/dispatcher-evidence.mjs";

const root = fileURLToPath(new URL("../../", import.meta.url));
const archive = JSON.parse(readFileSync(join(root, "gate/review-fixtures/archive.json"), "utf8"));
const { repository, pr, head, events } = archive.manifest;
const subject = { repository, pr, head };
archive.manifest = JSON.stringify(archive.manifest);
const key = createPublicKey({ format: "der", type: "spki",
  key: Buffer.from("MCowBQYDK2VwAyEA11qYAYKxCrfVS/7TyWQHOg7hcvPapiMlrwIaaPcHURo=", "base64") });
const authority = { key, witnessId: 42,
  latestDigest: "6d99ac07e9c56c77d85f0b9ddf881dfedb33023d103474bd746a5d49d0b94f8f" };
const codex = "chatgpt-codex-connector";
const bot = { login: "mitos-pr-updater[bot]", id: 42 };
const owner = { login: "fixture", id: 17 };
const stamp = "2026-11-30T11:00:00Z";
const tmp = mkdtempSync(join(tmpdir(), "mitos-review-"));
const file = join(tmp, "input.json");
let commands = 0;

function command(args, value, ok = true, env = {}) {
  writeFileSync(file, JSON.stringify(value));
  const run = spawnSync(join(root, ".lake/build/bin/mitos-gate"), ["record", ...args, file],
    { encoding: "utf8", timeout: 30000, env });
  assert.equal(run.status, ok ? 0 : 1, String(run.error ?? run.stderr));
  commands++;
  return run.stdout.trim();
}

function event(app, body, comment) {
  return { action: "created", repository: { full_name: repository, owner }, issue: { number: pr, pull_request: {} },
    comment: { id: comment, user: owner, performed_via_github_app: app ? { slug: app } : null,
      created_at: stamp, updated_at: stamp, issue_url: `https://api.github.com/repos/${repository}/issues/${pr}`, body } };
}

function row(write, id) {
  const { sha, ...status } = write;
  return { ...status, id, url: `https://api.github.com/repos/${repository}/statuses/${sha}`, creator: bot };
}

function fields(e) {
  return { v: 2, kind: "verdict", task: pr, head: e.head, reviewer: e.reviewer, result: e.result, evidence: e.evidence };
}

function legacy(app, data, id) {
  const fence = command(["render", String(pr), app], data);
  return row(JSON.parse(command(["witness"], event(app, fence, id))), id);
}

try {
  const rows = events.map(e => {
    const wire = fields(e);
    const fence = command(["shadow-render", String(pr), e.app], wire);
    const created = event(e.app, fence, e.comment);
    command(["render", String(pr), e.app], wire, false);
    command(["witness"], created, false);
    const status = JSON.parse(command(["shadow-witness"], created));
    assert.equal(status.context, `mitos/review/${e.app}/${e.reviewer}`);
    assert.equal(status.state, { pass: "success", hold: "error", fail: "failure" }[e.result]);
    assert.equal(status.sha, e.head);
    assert.equal(command(["witness", "--sweep"], created), '"refused-record"');
    command(["check-write", repository, String(pr), String(e.comment)], status, false);
    assert.equal(status.target_url, `https://github.com/${repository}/pull/${pr}#issuecomment-${e.comment}`);
    return row(status, e.comment + 1000);
  });
  const legacyRows = [97, 99].map((id, i) => legacy("claude", { v: 1, task: pr, head, kind: "verdict",
    actor: "old-reviewer", model: "claude-opus-5-5", effort: "xhigh", result: ["fail", "hold"][i] }, id));
  legacyRows.push(legacy(codex, { v: 1, task: pr, head, kind: "author" }, 98));
  const pushes = join(tmp, "pushes");
  writeFileSync(pushes, ["2026-11-29T00:00:00Z", "push", "fixture", "0".repeat(40), head].join("\t") + "\n");
  for (const [word, id] of [["hold", 96], ["land", 100]]) {
    const write = JSON.parse(command(["witness"], event(null, "/" + word, id), true, { RECORD_PUSHES: pushes }));
    assert.equal(write.context, "mitos/word/" + word);
    legacyRows.push(row(write, id));
  }
  const fold = (mode, input, ok = true) => command([mode, String(pr), repository, "42"], input, ok);
  const old = JSON.parse(fold("fold", legacyRows));
  assert.deepEqual(old.verdicts.map(v => [v.order, v.provider, v.result]), [[97, "claude", "fail"], [99, "claude", "hold"]]);
  assert.equal(old.author.actualModel, null);
  assert.equal(old.author.provider, "openai");
  const input = [...legacyRows, ...rows, rows[0]].reverse();
  fold("fold", input, false);
  const otherPrRow = { ...rows[0], target_url: rows[0].target_url.replace("/pull/7#", "/pull/8#") };
  fold("fold", [otherPrRow], false);
  fold("shadow-fold", [rows[0], otherPrRow], false);
  assert.deepEqual(JSON.parse(fold("shadow-fold", input)).legacy, old);
  const rowsFile = join(tmp, "rows");
  writeFileSync(rowsFile, JSON.stringify(input));
  const check = (scope = subject, bundle = archive, trust = authority) =>
    verifyReviewArchive(scope, rowsFile, bundle, trust);
  const verified = check();
  assert.deepEqual(verified.legacy, old);
  const [earlier, first, unknown, second, changed] = verified.events;
  assert.notEqual(earlier.head, head);
  assert.equal(earlier.result, "fail");
  assert.equal(earlier.requestedModel, null);
  assert.equal(earlier.requestedEffort, null);
  const history = [...legacyRows].sort((a, b) => a.id - b.id).map(({ id, url, creator, ...write }) =>
    [id, { ...write, sha: head }]);
  assert.deepEqual(verified, { ...subject, legacy: old, legacyWitnesses: history,
    events: events.map(e => ({ ...e, publisherProvider: e.app === codex ? "openai" : "claude" })) });
  assert.equal(first.reportedModel, second.reportedModel);
  assert.notEqual(first.reviewer, second.reviewer);
  assert.equal(first.reviewer, changed.reviewer);
  assert.notEqual(first.reportedModel, changed.reportedModel);
  assert.equal(unknown.reportedModel, null);
  assert.equal(unknown.requestedEffort, "max");
  for (const scope of [{ ...subject, pr: 8 }, { ...subject, head: "d".repeat(40) },
      { ...subject, repository: "fixture/other" }]) assert.throws(() => check(scope), /subject mismatch/);
  assert.throws(() => check(subject, archive, null), /authority/);
  assert.throws(() => check(subject, archive, { ...authority, latestDigest: "0".repeat(64) }), /checkpoint/);
  assert.throws(() => check(subject, { ...archive, signature: "" }), /signature/);
  const otherKey = createPublicKey({ format: "jwk", key: { kty: "OKP", crv: "Ed25519",
    x: "PUAXw-hDiVqStwqnTRt-vJyYLM8uxJaMwM1V8Sr0Zgw" } });
  assert.throws(() => check(subject, archive, { ...authority, key: otherKey }), /signature/);
  assert.throws(() => check(subject, { ...archive, notes: {} }), /evidence unavailable/);
  assert.throws(() => check(subject, { ...archive, notes: { ...archive.notes, [first.evidence]: "other" } }), /evidence unavailable/);

  writeFileSync(rowsFile, JSON.stringify([...rows, ...legacyRows.slice(1)]));
  assert.throws(() => check(), /incomplete legacy/);
  for (const inputRows of [rows.slice(1), rows.map(r => ({ ...r, creator: { ...bot, id: 1 } }))]) {
    writeFileSync(rowsFile, JSON.stringify([...legacyRows, ...inputRows]));
    assert.throws(() => check(), /incomplete/);
  }
  const otherHead = "d".repeat(40);
  writeFileSync(rowsFile, JSON.stringify([...legacyRows, ...rows.map(r => ({ ...r, url: r.url.replace(head, otherHead) }))]));
  assert.throws(() => check(), /inconsistent/);
  const different = { ...rows[0], context: rows[0].context.replace(codex, "claude") };
  fold("shadow-fold", [...rows, different], false);
  writeFileSync(rowsFile, JSON.stringify([...legacyRows, different, ...rows.slice(1)]));
  assert.throws(() => check(), /inconsistent/);
  writeFileSync(rowsFile, JSON.stringify(input));
  const alternative = (change, signature, latestDigest, expected) => {
    const manifest = JSON.parse(archive.manifest);
    change(manifest);
    assert.throws(() => check(subject, { ...archive, manifest: JSON.stringify(manifest), signature },
      { ...authority, latestDigest }), expected);
  };
  alternative(m => { m.format = "unknown"; },
    "uP6gosI+VVuVDLdnDMlxAwD8tFs2K6SoBRzCuWuxNc5naPgeAHf3S5oskh7lqu91DtaHCQtWigAz8rO1TYzwBw==",
    "30de105174a2fc977829e5af9d54166b36ed8dabef10dbb59a50763bbf486794", /subject mismatch/);
  alternative(m => { m.events[0].reportedEffort = 4; },
    "itQ5sdms25JOUHofI18b+btbwqbUfBaUmYO1z9/XAF5k5VHiPX3tZsedDn/3qR+SkersgV5mVA5rhwad7e5/Ag==",
    "988b6d7c2cff05634c143f4a12d281130293259c907e174e87f5ea7aac06b0a7", /runtime metadata/);
  alternative(m => { m.caption = "fixture"; },
    "w8iyGidkscPHrLgA3IhAn9LwyI1tIjcXtzUSwc3xAmOLZfZ6FIhIfx38vbsG6piLBpNgvwCwKvt77aMA6oQSAA==",
    "58182c0bee3e5e31e4cd4ccb97c55c9ffdb2f59f3bc434b69036af755a303223", /subject mismatch/);
  alternative(m => { m.events[0].caption = "fixture"; },
    "wy74Z2j/b0xrOwKMQDdP8l2jNjuX8sFi2M93JWwf/8kM3zWhPL0dn9KSB1twfsb9rS3tTJ676Jj4wLYFso1fBQ==",
    "8cefd98e73cce3db957edff77c9dffcd540dd9ad5fe3aa873278f6fecaa79a18", /inconsistent witnessed publication/);
  const reused = { ...rows[0], context: rows[0].context.replace(earlier.reviewer, first.reviewer) };
  writeFileSync(rowsFile, JSON.stringify([...legacyRows, reused, ...rows.slice(1)]));
  alternative(m => { m.events[0].reviewer = first.reviewer; },
    "G5x4adTyvxpzXKBT2KAwDCFRc7cWR4Ta+rnvblE2heC1+hyCQnjkJm0cPZU42mqapFJcqkyStgp7ji/iSVbiAg==",
    "70e233388822e3403b61e7bd12301d4414c70f9ac46eb021bc998e87175f81b8", /conflicting heads/);
  rmSync(rowsFile);
  assert.throws(() => check());

  const wire = fields(events[0]);
  const fence = command(["shadow-render", String(pr), codex], wire);
  for (const app of ["cursor", "antigravity-for-github"]) {
    command(["shadow-render", String(pr), app], wire, false);
    command(["shadow-witness"], event(app, fence, 123), false);
  }
  assert.equal(command(["shadow-witness"], event(null, fence, 123)), "null");
  const otherAccount = event(codex, fence, 123);
  otherAccount.comment.user = { ...owner, id: 18 };
  command(["shadow-witness"], otherAccount, false);
  for (const changes of [{ task: 8 }, { head: "abc" }, { reviewer: "shared-login" }, { evidence: "" },
      { result: "wordingOnly" }, { actor: "fixture" }]) {
    command(["shadow-render", String(pr), codex], { ...wire, ...changes }, false);
  }
  console.log(`${commands} offline record commands passed. Verified ${events.length} ordered review events and legacy adverse history.`);
} finally {
  rmSync(tmp, { recursive: true, force: true });
}
