// How the answers of a sample change as kinds of owed ways become holes.
import { load, ask } from "./graph.mjs"; import fs from "node:fs";
const [, , file, extra, N = "60", inside = "", seed = "7"] = process.argv;
const files = [file, ...(extra ? extra.split(",").filter(Boolean) : [])];
let g = load(files);
if (process.env.NOPB) { // what protoc made runs only more of the same: a written assumption, and no hole
  const pb = (t) => /pb\.[^/]*$/.test(t); const n0 = g.names; const gr = g.groups;
  g = load(files, { drop: (h) => { if (!h.hole.startsWith("account")) return false; const to = h.to ? [h.to] : gr.get(h.among)?.names; return !!to && to.every(pb); } });
  for (const [k, d] of g.groups) if (d.names) d.names = d.names.filter((t) => !pb(t)); } const kindOf = (h) => /^account (\w+)/.exec(h.hole)?.[1];
let r = Number(seed); const rnd = () => (r = (r * 48271) % 2147483647) / 2147483647;
const re = new RegExp(inside || "."); const lib = (n) => g.names.has(n);
const pool = [...g.names.keys()].filter((n) => lib(n) && re.test((g.names.get(n) ?? "") + " " + n) && !/\.func(@|\d)|\(/.test(n) && !/(^|\/)(test|__mocks__|__fixtures__)|\.(spec|test)\./.test(g.names.get(n))).sort();
const sample = []; const p2 = [...pool]; while (sample.length < Number(N) && p2.length) sample.push(p2.splice(Math.floor(rnd() * p2.length), 1)[0]);
const go = process.env.GO; const cum = (l) => [["old", []], ...l.map((_, i) => ["+" + l[i].join(","), l.slice(0, i + 1).flat()])];
const kinds = go ? ["library", "init", "form", "reflect", "later", "any"] : ["mention", "put", "library", "list", "later", "member", "any", "form", "type"];
const steps = cum(go ? [["form"], ["init"], ["library"], ["reflect"], ["later"], ["any"]] : [["mention", "put", "type"], ["library"], ["member"], ["list"], ["later"], ["any"]]);
const res = {}; const per = [];
for (const back of [false, true]) {
  const a = sample.map((n) => { const x = ask(g, n, back); const ks = new Set(x.open.map((h) => kindOf(h) ?? "old")); return { n, size: x.seen.size, seen: x.seen, ks, open: x.open }; });
  per.push(a);
  for (const [k, on] of steps) { const o = a.filter((x) => x.ks.has("old") || on.some((y) => x.ks.has(y))).length; (res[k] ??= []).push(`${o}/${a.length}`); }
  for (const y of kinds) (res["only " + y] ??= []).push(`${a.filter((x) => x.ks.has("old") || x.ks.has(y)).length}/${a.length}`);
}
// NO for random pairs
const pairs = Array.from({ length: 300 }, () => [Math.floor(rnd() * sample.length), Math.floor(rnd() * sample.length)]).filter(([a, b]) => a !== b);
for (const [k, on] of [...steps, ...kinds.map((y) => ["only " + y, [y]])]) {
  const bad = (x) => x.ks.has("old") || on.some((y) => x.ks.has(y)); let no = 0, tot = 0, was = 0;
  for (const [a, b] of pairs) { const f = per[0][a]; if (f.seen.has(per[1][b].n)) continue; if (f.ks.has('old') && per[1][b].ks.has('old')) continue; tot++; if (!bad(f) || !bad(per[1][b])) no++; }
  (res[k] ??= []).push(`${no}/${tot}`);
}
console.log(`names ${pool.length}, sample ${sample.length}: OPEN forward, OPEN back, pairs that are NO today and stay NO`); for (const [k, v] of Object.entries(res)) console.log(k.padEnd(16), v.join("  "));
if (process.env.SHOW) for (const [i, d] of [[0, "fwd"], [1, "back"]]) for (const x of per[i]) if (!x.ks.has("old") && x.ks.size) { const h = x.open.find((h) => kindOf(h) === process.env.SHOW) ?? x.open[0]; console.log(d, x.n, "|", x.open.length, "|", h.from, "->", h.to ?? (g.groups.get(h.among)?.names ?? [h.among]).slice(0, 3).join(","), "|", h.hole); }
