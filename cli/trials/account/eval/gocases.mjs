import { load, ask } from "./graph.mjs"; import fs from "node:fs"; import { execFile } from "node:child_process"; import { promisify } from "node:util"; import path from "node:path";
const run = promisify(execFile); const [, , S, C, reader, vtacheck] = process.argv; // scratch folder, eval/coverage/cases/go, the built reader, the built VTA check
 const out = [];
const one = async (k) => {
  const t = fs.readFileSync(`${C}/${k}.txt`, "utf8"); const d = `${S}/gocases/${k}`; fs.rmSync(d, { recursive: true, force: true }); fs.mkdirSync(d, { recursive: true });
  const parts = t.split(/^== /m).slice(1).map((p) => [p.slice(0, p.indexOf("\n")).trim(), p.slice(p.indexOf("\n") + 1)]);
  const meta = parts.find((p) => p[0] === "case")[1]; for (const [f, b] of parts) if (f !== "case") { fs.mkdirSync(path.dirname(`${d}/${f}`), { recursive: true }); fs.writeFileSync(`${d}/${f}`, b); }
  if (!fs.existsSync(d + "/go.mod")) fs.writeFileSync(d + "/go.mod", "module x\n\ngo 1.26\n"); await run("git", ["init", "-q", d]);
  const start = /^start: (.*)$/m.exec(meta)?.[1] ?? "start", goal = /^target: (.*)$/m.exec(meta)?.[1] ?? "target", truth = /^true: (\w+)/m.exec(meta)[1];
  const r = {};
  for (const [v, exe, env] of [["old", reader, {}], ["new", reader, { ACCOUNT: "1" }]]) {
    try { const o = await run(exe, [d], { maxBuffer: 1e9, env: { ...process.env, ...env } }); fs.writeFileSync(`${d}/${v}.jsonl`, o.stdout);
    const g = load([`${d}/${v}.jsonl`]); const find = (x) => [...g.names.keys()].find((n) => n === "x." + x || n.endsWith("." + x)) ?? "x." + x; const s = find(start), e = find(goal);
    const f = ask(g, s, false), b = ask(g, e, true); const w = (x, t) => (x.seen.has(t) ? "reached" : x.open.length ? "open" : "NO"); r[v] = `${w(f, e)}/${w(b, s)}`; r[v + "y"] = f.open.concat(b.open).find((h) => h.hole.startsWith("account"))?.hole ?? ""; } catch (e) { r[v] = "err " + String(e).slice(0, 100); }
  }
  try { const o = await run(vtacheck, [d], { maxBuffer: 1e9 }); const E = o.stdout.split("\n").map((l) => l.split("\t")); const m = new Set(["x." + start]); for (const n of m) for (const [a, b] of E) if (a === n) m.add(b); r.vta = m.has("x." + goal) ? "reached" : "NO"; } catch (e) { r.vta = "err"; }
  out.push([k, truth, r.old, r.new, r.vta, r.newy ?? ""]);
};
const it = fs.readdirSync(C).map((f) => f.replace(".txt", ""))[Symbol.iterator](); await Promise.all(Array.from({ length: 3 }, async () => { for (const k of it) await one(k); }));
out.sort(); for (const r of out) console.log(r.join("\t"));
