// Runs each program to see whether `caller` gets to `target`, and asks both readers. Prints: name, truth, today, with the walk, why.
import { load, ask } from "./graph.mjs"; import fs from "node:fs"; import { execFile } from "node:child_process"; import { promisify } from "node:util";
const run = promisify(execFile); const [, , P, old, now] = process.argv; // folder of programs, main.js of the reader today, main.js with the walk
const jobs = fs.readdirSync(P).map((k) => ["", k]);
const one = async ([y, k]) => {
  const d = `${P}/${k}`; if (!fs.existsSync(d + "/.git")) await run("git", ["init", "-q", d]);
  const src = fs.readFileSync(d + "/a.ts", "utf8"); const start = /\/\/ask (\w+)/.exec(src)?.[1] ?? "caller";
  let hit = "?"; try { const body = src.replace(/^caller\(\)$/m, "console.log('--'); await caller()"); fs.writeFileSync(`${d}/run.mts`, body); const r = await run("node", ["--no-warnings", "--experimental-transform-types", `${d}/run.mts`]); hit = r.stdout.split("--")[1]?.includes("HIT") ? "yes" : "no"; } catch (e) { hit = (e.stdout ?? "").split("--")[1]?.includes("HIT") ? "yes" : "err"; } finally { fs.rmSync(`${d}/run.mts`, { force: true }); }
  const r = {};
  for (const [v, js] of [["old", old], ["new", now]]) {
    const o = await run("node", [js, d], { maxBuffer: 1e9 }); fs.writeFileSync(`${d}/${v}.jsonl`, o.stdout);
    const g = load([`${d}/${v}.jsonl`]); const f = ask(g, "a." + start, false), b = ask(g, "a.target", true);
    const w = (x, t) => (x.seen.has(t) ? "reached" : x.open.length ? "open" : "NO");
    r[v] = `${w(f, "a.target")}/${w(b, "a." + start)}`; if (v === "new") r.why = f.open.filter((h) => h.hole.startsWith("account"))[0]?.hole ?? "";
  }
  console.log([y, k, hit, r.old, r.new, r.why].join("\t"));
};
const it = jobs[Symbol.iterator](); await Promise.all(Array.from({ length: 5 }, async () => { for (const j of it) await one(j); }));

