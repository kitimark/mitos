// Answers questions from the lines of a reader as `mitos ask` does, for many names at once. Checked against mitos below.
import fs from "node:fs";
const last = (n) => n.split("/").at(-1).split(".").at(-1);
const loose = (s) => s.toLowerCase().replace(/[_$]/g, "");
export function load(files, { drop = () => false } = {}) {
  const g = { names: new Map(), out: new Map(), into: new Map(), groups: new Map(), holes: [], byWord: new Map(), byLoose: new Map() };
  const all = new Set(), pt = new Set();
  const add = (m, k, v) => { let l = m.get(k); if (!l) m.set(k, (l = [])); l.push(v); };
  const lines = [];
  for (const f of files) for (const t of fs.readFileSync(f, "utf8").split("\n")) if (t) lines.push(JSON.parse(t));
  for (const l of lines) {
    if (l.read || l.call || l.apart) continue;
    if (l.group) { g.groups.set(l.group, l); (l.names ?? []).forEach((n) => all.add(n)); continue; }
    if (l.hole !== undefined) { if (!drop(l)) g.holes.push(l); if (l.from) all.add(l.from); if (l.to) all.add(l.to); continue; }
    if (l.name) { g.names.set(l.name, l.in); all.add(l.name); continue; }
    add(g.out, l.from, l); add(g.into, l.to, l); all.add(l.from); all.add(l.to);
    if (l.rel === "sends" || l.rel === "serves") pt.add(l.to);
  }
  g.all = all; g.ops = pt;
  for (const n of all) { add(g.byWord, last(n), n); add(g.byLoose, loose(last(n)), n); }
  g.members = new Map();
  g.has = (name, group) => {
    let s = g.members.get(group);
    if (!s) {
      const d = g.groups.get(group); let c;
      if (d.words) c = d.words.flatMap((w) => (d.loosely ? g.byLoose.get(loose(w)) : g.byWord.get(w)) ?? []); else if (d.names) c = d.names; else c = [...all];
      if (d.under) { const u = new Set(d.under); c = c.filter((n) => { for (let i = 1; i <= n.length; i++) if ((n[i] === "." || n[i] === "/") && u.has(n.slice(0, i))) return true; return false; }); }
      if (d.in) { const u = new Set(d.in); c = c.filter((n) => !g.names.has(n) || u.has(g.names.get(n))); }
      if (d.of) c = c.filter((n) => g.has(n, d.of));
      g.members.set(group, (s = new Set(c)));
    }
    return s.has(name);
  };
  // index holes by end
  g.hf = { one: new Map(), group: new Map(), any: [] }; g.ht = { one: new Map(), group: new Map(), any: [] };
  for (const h of g.holes) {
    if (h.from !== undefined) add(g.hf.one, h.from, h); else if (h["from-among"]) add(g.hf.group, h["from-among"], h); else g.hf.any.push(h);
    if (h.to !== undefined) add(g.ht.one, h.to, h); else if (h.among) add(g.ht.group, h.among, h); else g.ht.any.push(h);
  }
  return g;
}
export function ask(g, start, back) {
  const seen = new Set([start]), first = start, atStart = new Set();
  for (const n of seen) for (const l of (back ? g.into : g.out).get(n) ?? []) {
    const isOp = g.ops.has(n);
    if (l.rel === "takes") { if (!back) { if (n === first) seen.add(l.to); } else atStart.add(l.from); continue; }
    if (l.rel === "serves" ? true : true) seen.add(back ? l.from : l.to);
  }
  if (!back) for (const n of [...seen]) if (g.ops.has(n)) { /* operation -> who serves it */
    for (const l of g.into.get(n) ?? []) if (l.rel === "serves") seen.add(l.from); }
  const idx = back ? g.ht : g.hf, open = [...idx.any];
  for (const n of seen) for (const h of idx.one.get(n) ?? []) open.push(h);
  for (const [k, hs] of idx.group) { let hit = false; for (const n of seen) if (g.has(n, k)) { hit = true; break; } if (hit) open.push(...hs); }
  for (const n of atStart) seen.add(n);
  return { seen, open };
}
