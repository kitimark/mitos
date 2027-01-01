// The reader for TypeScript and JavaScript. It answers what mitos asks, and knows no protocol and no library.
import { realpathSync } from "node:fs"
import { pathToFileURL } from "node:url"
import { type Ask, type Say, type Unit, decode, encode, natAt } from "./pen.ts"
import { Project } from "./project.ts"
import { write } from "./steps.ts"
import type { Conf } from "./files.ts"

export function reader(root: string) {
  let p: Project | undefined
  const project = () => p ??= new Project(realpathSync(root))
  return (q: Ask): Say => {
    try {
      switch (q.is) {
        case "index": { const us = project().files.own; return us.length ? { is: "units", units: us, asked: [] } : { is: "failed", why: `no file is in ${root}` } }
        case "having": return { is: "having", rows: project().files.own.flatMap(u => { const has = project().said.having(u, q.list); return has.length ? [[u, has] as [string, string[]]] : [] }) }
        case "read": return { is: "read", units: units(project(), q.list) }
        case "stop": return { is: "failed", why: "stopped" }
      }
    } catch (e) { return { is: "failed", why: String((e as Error).stack ?? e).slice(0, 2000) } }
  }
}

/** One after the other, so that none is held when the next one is made. */
function* units(p: Project, us: string[]): Iterable<Unit> {
  const by = new Map<Conf, string[]>()
  for (const u of us) { if (!p.files.has.has(u)) throw new Error(`no such file: ${u}`); const c = p.files.confOf(u), l = by.get(c); if (l) l.push(u); else by.set(c, [u]) }
  for (const [c, us] of by) for (const [i, u] of us.entries()) { p.open(c, i ? [u] : us); yield write(p, u) }
}

/** Speaks the contract on two pipes. */
export async function serve(root: string, input: AsyncIterable<Buffer>, out: (b: Buffer) => void) {
  const answer = reader(root)
  let b: Buffer = Buffer.alloc(0)
  for await (const c of input) {
    b = Buffer.concat([b, c])
    for (let n; (n = natAt(b, 0)) && b.length >= n[0] + n[1]; b = b.subarray(n[0] + n[1])) {
      const q = decode(b.subarray(n[1], n[0] + n[1]))
      if (q.is === "stop") return
      out(encode(answer(q)))
    }
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) await serve(process.argv[2] ?? ".", process.stdin, b => { process.stdout.write(b) })
