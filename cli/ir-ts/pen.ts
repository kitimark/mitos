// The form of the contract (cli/Ir/Basic.lean): numbers with seven bits in a byte, and each text once. Written by hand, as cli/ir-go/pen.go and schema.go are.
export type Name = { unit: string; word: string; text: string }
export type Val = { is: "any" } | { is: "text"; text: string } | { is: "func"; func: Name } | { is: "obj"; at: Name; size: number } | { is: "inst"; type: string } | { is: "mix"; pieces: string[] }
export type Callee = { is: "known"; f: Name } | { is: "value"; p: Name } | { is: "method"; p: Name; m: Name }
export type Call = { site: Name; callee: Callee; args: Name[]; outs: Name[] }
export type Step = { is: "copy"; d: Name; s: Name } | { is: "is"; d: Name; v: Val } | { is: "call"; c: Call } | { is: "load"; d: Name; p: Name; path: string } | { is: "join"; d: Name; a: Name; b: Name }
export type Fn = { name: Name; line: string; method: boolean; params: Name[]; outs: Name[] }
export type Impl = { type: string; word: string; fn: Name }
export type Unit = { name: string; fns: Fn[]; impls: Impl[]; steps: Step[] }
export type Ask = { is: "index" | "having" | "read"; list: string[] } | { is: "stop" }
export type Say = { is: "units"; units: string[] } | { is: "having"; rows: [string, string[]][] } | { is: "read"; units: Unit[] } | { is: "failed"; why: string }

class Pen {
  out: number[] = []; texts: string[] = []; ids = new Map<string, number>()
  nat(n: number) { while (n > 127) { this.out.push((n & 127) | 128); n = Math.floor(n / 128) } this.out.push(n) }
  text(s: string) { let i = this.ids.get(s); if (i === undefined) { i = this.texts.length; this.ids.set(s, i); this.texts.push(s) } this.nat(i) }
  list<A>(xs: A[], f: (x: A) => void) { this.nat(xs.length); for (const x of xs) f(x) }
  texts_(xs: string[]) { this.list(xs, x => this.text(x)) }
  /** case i of n: a 1 for each that it is not */
  which(i: number, n: number) { for (let k = 0; k < i; k++) this.out.push(1); if (i < n - 1) this.out.push(0) }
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
    this.which(["copy", "is", "call", "load", "join"].indexOf(s.is), 5)
    switch (s.is) {
      case "copy": this.name(s.d); this.name(s.s); break
      case "is": this.name(s.d); this.val(s.v); break
      case "load": this.name(s.d); this.name(s.p); this.text(s.path); break
      case "join": this.name(s.d); this.name(s.a); this.name(s.b); break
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
  }
}

const framed = (b: Buffer) => { const p = new Pen(); p.nat(b.length); return Buffer.concat([Buffer.from(p.out), b]) }

export function encode(x: Say): Buffer {
  const p = new Pen()
  p.which(["units", "having", "read", "failed"].indexOf(x.is), 4)
  switch (x.is) {
    case "units": p.texts_(x.units); break
    case "having": p.list(x.rows, ([u, ws]) => { p.text(u); p.texts_(ws) }); break
    case "read": p.list(x.units, u => p.unit(u)); break
    case "failed": p.text(x.why)
  }
  const h = new Pen(); h.nat(p.texts.length)
  return framed(Buffer.concat([Buffer.from(h.out), ...p.texts.map(t => framed(Buffer.from(t, "utf8"))), Buffer.from(p.out)]))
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
