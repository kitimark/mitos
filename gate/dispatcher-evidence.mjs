import { execFileSync } from "node:child_process";
import { createHash, verify } from "node:crypto";
import { fileURLToPath } from "node:url";

const gate = fileURLToPath(new URL("../.lake/build/bin/mitos-gate", import.meta.url));
const format = "mitos/fresh-review-worker/v1";
const subjectFields = ["repository", "pr", "head"];
const eventFields = ["head", "comment", "app", "reviewer", "result", "evidence"];
const settingFields = ["reportedModel", "reportedEffort", "requestedModel", "requestedEffort"];

function requireEvidence(condition, reason) {
  if (!condition) throw new Error(reason);
}

function exactFields(value, fields) {
  return value !== null && typeof value === "object" && !Array.isArray(value) &&
    Object.keys(value).length === fields.length && fields.every(k => Object.hasOwn(value, k));
}

function digest(bytes) {
  return createHash("sha256").update(bytes).digest("hex");
}

export function verifyReviewArchive(subject, rowsFile, archive, authority) {
  requireEvidence(authority?.key?.type === "public" && authority.key.asymmetricKeyType === "ed25519" &&
    typeof authority.latestDigest === "string" && Number.isSafeInteger(authority.witnessId) &&
    authority.witnessId > 0, "dispatcher authority or current checkpoint unavailable");
  requireEvidence(typeof archive.manifest === "string" && Buffer.byteLength(archive.manifest) <= 16777216,
    "unread dispatcher manifest");
  const bytes = Buffer.from(archive.manifest, "utf8");
  requireEvidence(digest(bytes) === authority.latestDigest, "dispatcher checkpoint mismatch");
  requireEvidence(verify(null, bytes, authority.key, Buffer.from(archive.signature, "base64")),
    "dispatcher signature refused");
  const manifest = JSON.parse(archive.manifest);
  requireEvidence(JSON.stringify(manifest) === archive.manifest &&
    exactFields(manifest, ["format", ...subjectFields, "legacyDigest", "events"]) && manifest.format === format &&
    subjectFields.every(k => manifest[k] === subject[k]) &&
    Number.isSafeInteger(subject.pr) && subject.pr > 0 && /^[0-9a-f]{40}$/.test(subject.head),
    "dispatcher subject mismatch");
  const args = ["record", "shadow-fold", String(subject.pr), subject.repository, String(authority.witnessId), rowsFile];
  const folded = JSON.parse(execFileSync(gate, args, {
    encoding: "utf8", maxBuffer: 16777216, stdio: ["ignore", "pipe", "pipe"],
  }));
  const legacyHistory = folded.legacyWitnesses.map(([order, row]) =>
    [order, row.sha, row.context, row.description, row.state, row.target_url]);
  requireEvidence(digest(JSON.stringify(legacyHistory)) === manifest.legacyDigest,
    "incomplete legacy witness history");
  const publications = folded.publications;
  requireEvidence(Array.isArray(publications) && Array.isArray(manifest.events) &&
    manifest.events.length === publications.length, "incomplete publication history");
  const events = [];
  const workerHeads = new Map();
  let previous = 0;
  for (const [i, event] of manifest.events.entries()) {
    const row = publications[i];
    requireEvidence(exactFields(event, [...eventFields, ...settingFields]) &&
      row.repository === subject.repository && row.pr === subject.pr &&
      eventFields.every(k => row[k] === event[k]) && Number.isSafeInteger(event.comment) &&
      event.comment > previous, "inconsistent witnessed publication");
    requireEvidence(settingFields.every(k => event[k] === null ||
      (typeof event[k] === "string" && /^[A-Za-z0-9._-]{1,96}$/.test(event[k]))),
      "invalid runtime metadata");
    requireEvidence(!workerHeads.has(event.reviewer) || workerHeads.get(event.reviewer) === event.head,
      "worker assigned to conflicting heads");
    requireEvidence(Object.hasOwn(archive.notes, event.evidence) &&
      typeof archive.notes[event.evidence] === "string" &&
      digest(Buffer.from(archive.notes[event.evidence], "utf8")) === event.evidence, "review evidence unavailable");
    workerHeads.set(event.reviewer, event.head);
    previous = event.comment;
    events.push({ ...event, publisherProvider: row.publisherProvider });
  }
  return { repository: subject.repository, pr: subject.pr, head: subject.head,
    legacy: folded.legacy, legacyWitnesses: folded.legacyWitnesses, events };
}
