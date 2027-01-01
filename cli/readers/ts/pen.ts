// The form of the contract (cli/Ir/Basic.lean): numbers with seven bits in a byte, and each text once. Written by hand, as cli/ir-go/pen.go and schema.go are.
export type Name = { unit: string; word: string; text: string }
export type Val = { is: "any" } | { is: "text"; text: string } | { is: "func"; func: Name } | { is: "obj"; at: Name; size: number } | { is: "inst"; type: string } | { is: "mix"; pieces: string[] }
export type Callee = { is: "known"; f: Name } | { is: "value"; p: Name } | { is: "method"; p: Name; m: Name }
export type Call = { site: Name; callee: Callee; args: Name[]; outs: Name[] }
export type Step = { is: "copy"; d: Name; s: Name } | { is: "is"; d: Name; v: Val } | { is: "call"; c: Call } | { is: "load"; d: Name; p: Name; path: string } | { is: "join"; d: Name; a: Name; b: Name } | { is: "store"; p: Name; path: string; s: Name } | { is: "dark"; d: Name; why: string }
export type Fn = { name: Name; line: string; method: boolean; params: Name[]; outs: Name[] }
export type Impl = { type: string; word: string; fn: Name }
export type Decl = { name: Name; shown: string; file: string; first: number; last: number; kind: string; test: boolean; registered: boolean; note: string; outside?: boolean }
export type Ref = { src: Name; dst: Name; how: string; at: string }
export type Gap = { src: Name; dst: Name[]; why: string; at: string }
export type Question = { is: "file" | "there" | "beside" | "real" | "variable"; path: string } | { is: "folder"; path: string; ends: string[] } | { is: "command"; run: string[]; dir: string }
export type Unit = { name: string; fns: Fn[]; impls: Impl[]; steps: Step[]; decls: Decl[]; refs: Ref[]; gaps: Gap[]; asked: Question[]; symbols: { is: string; fn: Name }[]; needs: string[]; rests: string[]; imports: string[]; test: boolean; alone: boolean; sets: { is: string; names: Name[] }[] }
export type Ask = { is: "index" | "having" | "read"; list: string[] } | { is: "stop" }
export type Say = { is: "units"; units: string[]; asked: Question[] } | { is: "having"; rows: [string, string[]][] } | { is: "read"; units: Iterable<Unit> } | { is: "failed"; why: string }

class Bytes {
  private b = Buffer.allocUnsafe(1 << 12); private n = 0
  push(x: number) { if (this.n === this.b.length) { const c = Buffer.allocUnsafe(this.n * 2); this.b.copy(c); this.b = c } this.b[this.n++] = x }
  add(b: Buffer) { this.b = Buffer.concat([this.all(), b]); this.n = this.b.length }
  all() { return this.b.subarray(0, this.n) }
}
class Pen {
  out = new Bytes(); texts: string[] = []; ids = new Map<string, number>()
  nat(n: number) { while (n > 127) { this.out.push((n & 127) | 128); n = Math.floor(n / 128) } this.out.push(n) }
  text(s: string) { let i = this.ids.get(s); if (i === undefined) { i = this.texts.length; this.ids.set(s, i); this.texts.push(s) } this.nat(i) }
  list<A>(xs: A[], f: (x: A) => void) { this.nat(xs.length); for (const x of xs) f(x) }
  texts_(xs: string[]) { this.list(xs, x => this.text(x)) }
  /** case i of n: a 1 for each that it is not */
  which(i: number, n: number) { for (let k = 0; k < i; k++) this.out.push(1); if (i < n - 1) this.out.push(0) }
  add(b: Buffer) { this.out.add(b) }
  bool(b: boolean) { this.out.push(b ? 1 : 0) }
  name(x: Name) { this.text(x.unit); this.text(x.word); this.text(x.text) }
  names(xs: Name[]) { this.list(xs, x => this.name(x)) }
  val(v: Val) {
    this.which(["any", "text", "func", "obj", "inst", "mix"].indexOf(v.is), 6)
    switch (v.is) {
      case "any": break
      case "text": this.text(v.text); break
      case "func": this.name(v.func); break
      case "obj": this.name(v.at); this.nat(v.size); break
      case "inst": this.text(v.type); break
      case "mix": this.texts_(v.pieces)
    }
  }
  step(s: Step) {
    this.which(["copy", "is", "call", "load", "join", "store", "dark"].indexOf(s.is), 7)
    switch (s.is) {
      case "copy": this.name(s.d); this.name(s.s); break
      case "is": this.name(s.d); this.val(s.v); break
      case "load": this.name(s.d); this.name(s.p); this.text(s.path); break
      case "join": this.name(s.d); this.name(s.a); this.name(s.b); break
      case "store": this.name(s.p); this.text(s.path); this.name(s.s); break
      case "dark": this.name(s.d); this.text(s.why); break
      case "call": {
        const c = s.c.callee
        this.name(s.c.site); this.which(["known", "value", "method"].indexOf(c.is), 3)
        if (c.is === "known") this.name(c.f); else { this.name(c.p); if (c.is === "method") this.name(c.m) }
        this.names(s.c.args); this.names(s.c.outs)
      }
    }
  }
  unit(u: Unit) {
    this.text(u.name)
    this.list(u.fns, f => { this.name(f.name); this.text(f.line); this.out.push(f.method ? 1 : 0); this.names(f.params); this.names(f.outs) })
    this.list(u.impls, i => { this.text(i.type); this.text(i.word); this.name(i.fn) })
    this.list(u.steps, s => this.step(s))
    this.list(u.decls, d => { this.name(d.name); this.text(d.shown); this.text(d.file); this.nat(d.first); this.nat(d.last); this.text(d.kind); this.bool(d.test); this.bool(d.registered); this.text(d.note); this.bool(d.outside ?? false) })
    this.list(u.refs, r => { this.name(r.src); this.name(r.dst); this.text(r.how); this.text(r.at) })
    this.list(u.gaps, g => { this.name(g.src); this.names(g.dst); this.text(g.why); this.text(g.at) })
    this.questions(u.asked)
    this.list(u.symbols, s => { this.text(s.is); this.name(s.fn) })
    this.texts_(u.needs)
    this.texts_(u.rests)
    this.texts_(u.imports)
    this.bool(u.test); this.bool(u.alone)
    this.list(u.sets, s => { this.text(s.is); this.names(s.names) })
    this.nat(0); this.nat(0) // what code outside asks for is not said here, so it can call each method
  }
  questions(qs: Question[]) {
    this.list(qs, q => {
      this.which(["file", "there", "folder", "beside", "real", "variable", "command"].indexOf(q.is), 7)
      if (q.is === "command") { this.texts_(q.run); this.text(q.dir) } else { this.text(q.path); if (q.is === "folder") this.texts_(q.ends) }
    })
  }
}

const framed = (b: Buffer) => { const p = new Pen(); p.nat(b.length); return Buffer.concat([p.out.all(), b]) }

export function encode(x: Say): Buffer {
  let p = new Pen()
  try { say(p, x) } catch (e) { p = new Pen(); say(p, { is: "failed", why: String((e as Error).stack ?? e).slice(0, 2000) }) } // the units are made while they are written
  const h = new Pen(); h.nat(p.texts.length)
  const body = [h.out.all(), ...p.texts.map(t => framed(Buffer.from(t, "utf8"))), p.out.all()]
  const n = new Pen(); n.nat(body.reduce((n, b) => n + b.length, 0))
  return Buffer.concat([n.out.all(), ...body])
}
function say(p: Pen, x: Say) {
  p.which(["units", "having", "read", "failed"].indexOf(x.is), 4)
  switch (x.is) {
    case "units": p.texts_(x.units); p.questions(x.asked); break
    case "having": p.list(x.rows, ([u, ws]) => { p.text(u); p.texts_(ws) }); break
    case "read": { const q = new Pen(); q.ids = p.ids; q.texts = p.texts; let n = 0; for (const u of x.units) { q.unit(u); n++ } p.nat(n); p.add(q.out.all()); break }
    case "failed": p.text(x.why)
  }
}

/** A number, and where it ends, or nothing if the bytes are cut. */
export function natAt(b: Buffer, i: number): [number, number] | undefined {
  for (let n = 0, k = 1; i < b.length; k *= 128) { const x = b[i++]!; n += (x & 127) * k; if (x < 128) return [n, i] }
}

export function decode(b: Buffer): Ask {
  let i = 0
  const nat = () => { const r = natAt(b, i); if (!r) throw new Error("cut"); i = r[1]; return r[0] }
  const list = <A>(f: () => A): A[] => { const out: A[] = []; for (let n = nat(); n > 0; n--) out.push(f()); return out }
  const texts = list(() => { const n = nat(); i += n; return b.toString("utf8", i - n, i) })
  let c = 0
  while (c < 3 && b[i++] === 1) c++
  if (c === 3) return { is: "stop" }
  return { is: (["index", "having", "read"] as const)[c]!, list: list(() => texts[nat()]!) }
}
