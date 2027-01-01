// The same steps with fewer places. Each expression has a place of its own while it is read, and most of them only hand on what is at another one.
import type { Name, Step, Val } from "./pen.ts"

const none: Name = { unit: "", word: "", text: "" }

/** `temp`: is this a place that only this file knows, and that nothing names but these steps? The text of a place says which one it is. */
export function less(steps: Step[], temp: (n: Name) => boolean): Step[] {
  const ids = new Map<string, number>(), temps: boolean[] = []
  const id = (n: Name): number => { let i = ids.get(n.text); if (i === undefined) { ids.set(n.text, i = ids.size); temps.push(temp(n)) } return i }
  const val = (v: Val): string => v.is === "any" ? "any" : v.is === "text" ? `t${v.text}` : v.is === "inst" ? `i${v.type}` : v.is === "mix" ? `m${v.pieces.join("\0")}` : v.is === "func" ? `f${id(v.func)}` : `o${id(v.at)} ${v.size}`
  /** What a step gives, without the place that gets it. */
  const said = (s: Step): string => {
    switch (s.is) {
      case "copy": return `=${id(s.s)}`
      case "load": return `.${id(s.p)} ${s.path}`
      case "store": return `s${id(s.s)} ${s.path}`
      case "join": return `+${id(s.a)} ${id(s.b)}`
      case "is": return val(s.v)
      case "dark": return "?" // why it is not known is said once
      case "call": return ""
    }
  }
  for (let round = 0; round < 3; round++) {
    // What gives a value to each of these places. A call that does is a source of its own.
    const from = new Map<number, Step | Step[]>(), called = new Set<number>()
    for (const s of steps) {
      if (s.is === "call") { for (const o of s.c.outs) called.add(id(o)); continue }
      if (s.is === "store") continue
      const d = id(s.d)
      if (!temps[d]) continue
      const l = from.get(d)
      if (!l) from.set(d, s); else if (Array.isArray(l)) l.push(s); else from.set(d, [l, s])
    }
    const same = new Map<number, Name>(), first = new Map<string, Name>(), value = new Map<number, Val>()
    for (const [d, l] of from) {
      if (called.has(d)) continue
      if (!Array.isArray(l)) {
        if (l.is === "copy") { if (id(l.s) !== d) same.set(d, l.s); continue }
        if (l.is === "is") value.set(d, l.v)
      }
      // Two places that get the same have the same.
      const what = Array.isArray(l) ? [...new Set(l.map(said))].sort().join("\0") : said(l), other = first.get(what)
      if (other) same.set(d, other); else first.set(what, (Array.isArray(l) ? l[0] as { d: Name } : l as { d: Name }).d)
    }
    const to = (n: Name): Name => {
      if (!n.text) return n
      for (let i = 0; i < 100; i++) { const x = same.get(id(n)); if (!x) break; n = x }
      const i = id(n)
      return temps[i] && !from.has(i) && !called.has(i) ? none : n // nothing ever gets there
    }
    const out: Step[] = [], used = new Set<number>(), use = (n: Name) => { if (n.text) used.add(id(n)) }
    let last = -1, seen = new Set<string>() // the same step twice stands close together most often
    for (const s of steps) {
      const t = put(s, to, n => same.has(id(n)), n => value.get(id(n)))
      if (!t) continue
      if (t.is === "call") { t.c.args.forEach(use); if (t.c.callee.is !== "known") use(t.c.callee.p) }
      else {
        const d = id(t.is === "store" ? t.p : t.d), k = said(t)
        if (d !== last) { last = d; seen = new Set() }
        if (seen.has(k)) continue
        seen.add(k)
        if (t.is === "copy") use(t.s); else if (t.is === "load") use(t.p); else if (t.is === "store") { use(t.p); use(t.s) } else if (t.is === "join") { use(t.a); use(t.b) }
      }
      out.push(t)
    }
    // A place that nobody asks is not needed.
    const rest = out.filter(s => s.is === "call" || s.is === "store" || !temps[id(s.d)] || used.has(id(s.d)))
    const done = rest.length === steps.length && !same.size
    steps = rest
    if (done) break
  }
  return steps
}

function put(s: Step, to: (n: Name) => Name, gone: (d: Name) => boolean, value: (n: Name) => Val | undefined): Step | undefined {
  if (s.is === "call") {
    const c = s.c.callee, p = c.is === "known" ? none : to(c.p)
    if (c.is !== "known" && !p.text) return
    return { is: "call", c: { ...s.c, callee: c.is === "known" ? c : { ...c, p }, args: s.c.args.map(to) } }
  }
  if (s.is === "store") { const p = to(s.p), x = to(s.s); return p.text && x.text ? { ...s, p, s: x } : undefined }
  if (gone(s.d)) return
  switch (s.is) {
    case "copy": { const x = to(s.s), v = value(x); return v ? { is: "is", d: s.d, v } : x.text && x.text !== s.d.text ? { ...s, s: x } : undefined }
    case "load": { const p = to(s.p); return p.text ? { ...s, p } : undefined }
    case "join": return { ...s, a: to(s.a), b: to(s.b) }
    default: return s
  }
}
