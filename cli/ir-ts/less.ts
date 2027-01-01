// The same steps with fewer places. Each expression has a place of its own while it is read, and most of them only hand on what is at another one.
import type { Name, Step } from "./pen.ts"

const key = (n: Name) => `${n.unit}\0${n.word}\0${n.text}`
const none: Name = { unit: "", word: "", text: "" }

/** `temp`: is this a place that only this file knows, and that no step names but these? */
export function less(steps: Step[], temp: (n: Name) => boolean): Step[] {
  for (let round = 0; round < 4; round++) {
    // What gives a value to each of these places. A call that does is a source of its own.
    const from = new Map<string, Step[]>(), called = new Set<string>()
    for (const s of steps) {
      if (s.is === "call") { for (const o of s.c.outs) called.add(key(o)) } else if (s.is !== "store" && temp(s.d)) { const k = key(s.d), l = from.get(k); if (l) l.push(s); else from.set(k, [s]) }
    }
    const same = new Map<string, Name>(), first = new Map<string, Name>(), value = new Map<string, Step & { is: "is" }>()
    for (const [k, ss] of from) {
      if (called.has(k)) continue
      const [s] = ss
      if (ss.length === 1 && s!.is === "copy") { if (key(s!.s) !== k) same.set(k, s!.s); continue }
      if (ss.length === 1 && s!.is === "is") value.set(k, s!)
      // Two places that get the same have the same.
      const what = [...new Set(ss.map(said))].sort().join("\x01"), other = first.get(what)
      if (other) same.set(k, other); else first.set(what, (s as { d: Name }).d)
    }
    const to = (n: Name): Name => {
      for (let i = 0; i < 100; i++) { const x = same.get(key(n)); if (!x) break; n = x }
      return n.text && temp(n) && !from.has(key(n)) && !called.has(key(n)) ? none : n // nothing ever gets there
    }
    const seen = new Set<string>(), out: Step[] = []
    for (const s of steps) {
      let t = put(s, to, n => same.has(key(n)))
      if (!t) continue
      if (t.is === "copy") { const v = value.get(key(t.s)); if (v) t = { ...v, d: t.d } }
      if (t.is !== "call") { const k = `${t.is === "store" ? key(t.p) : key(t.d)}\x02${said(t)}`; if (seen.has(k)) continue; seen.add(k) }
      out.push(t)
    }
    // A place that nobody asks.
    const used = new Set<string>(), use = (n: Name) => { if (n.text) used.add(key(n)) }
    for (const s of out) switch (s.is) {
      case "copy": use(s.s); break
      case "load": use(s.p); break
      case "store": use(s.p); use(s.s); break
      case "join": use(s.a); use(s.b); break
      case "call": s.c.args.forEach(use); if (s.c.callee.is !== "known") use(s.c.callee.p)
    }
    const less = out.filter(s => s.is === "call" || s.is === "store" || !temp(s.d) || used.has(key(s.d)))
    const done = less.length === steps.length && !same.size
    steps = less
    if (done) break
  }
  return steps
}

/** What a step gives, without the place that gets it. */
function said(s: Step): string {
  switch (s.is) {
    case "copy": return `= ${key(s.s)}`
    case "load": return `. ${key(s.p)}\0${s.path}`
    case "store": return `s ${s.path}\0${key(s.s)}`
    case "join": return `+ ${key(s.a)}\0${key(s.b)}`
    case "is": return `v ${JSON.stringify(s.v)}`
    case "dark": return "?" // why it is not known is said once
    case "call": return "call"
  }
}

function put(s: Step, to: (n: Name) => Name, gone: (d: Name) => boolean): Step | undefined {
  switch (s.is) {
    case "store": { const p = to(s.p), x = to(s.s); return p.text && x.text ? { ...s, p, s: x } : undefined }
    case "call": {
      const c = s.c.callee, callee = c.is === "known" ? c : { ...c, p: to(c.p) }
      if (callee.is !== "known" && !callee.p.text) return
      return { is: "call", c: { ...s.c, callee, args: s.c.args.map(to) } }
    }
  }
  if (gone(s.d)) return
  switch (s.is) {
    case "copy": { const x = to(s.s); return x.text && key(x) !== key(s.d) ? { ...s, s: x } : undefined }
    case "load": { const p = to(s.p); return p.text ? { ...s, p } : undefined }
    case "join": return { ...s, a: to(s.a), b: to(s.b) }
    default: return s
  }
}
