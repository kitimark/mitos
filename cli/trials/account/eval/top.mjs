import { load, ask } from "./graph.mjs"; const [, , f, kind] = process.argv; const g = load([f]); const c = new Map(); const ex = new Map();
for (const h of g.holes) { if (!h.hole.startsWith("account " + kind)) continue; const to = h.to ? [h.to] : g.groups.get(h.among)?.names ?? ["*"]; for (const t of to) { c.set(t, (c.get(t) ?? 0) + 1); ex.set(t, h.from + " " + h.hole); } }
for (const [t, n] of [...c].sort((a, b) => b[1] - a[1]).slice(0, 22)) console.log(n, t, "|", ex.get(t)); console.log(g.holes.filter((h) => h.hole.startsWith("account " + kind)).length, "holes", c.size, "targets");
