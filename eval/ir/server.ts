import { createServer } from "node:net"
import { appendFileSync, rmSync } from "node:fs"
const { reader } = await import(process.cwd() + "/cli/readers/ts/main.ts")
const { decode, encode, natAt } = await import(process.cwd() + "/cli/readers/ts/pen.ts")
const sock = process.argv[2]!
rmSync(sock, { force: true })
// Does what was read keep the promise of who writes to a place?
function promise(root: string, answer: any, read: any) {
  if (read.is !== "read") return
  const names = new Set<string>()
  for (const u of read.units) for (const s of u.steps) if (s.is !== "store") for (const n of s.is === "call" ? [...s.c.outs, ...(s.c.callee.is === "known" ? [s.c.callee.f] : [])] : [s.d, ...(s.is === "is" && s.v.is === "func" ? [s.v.func] : [])]) names.add(n.word)
  const h = answer({ is: "having", list: [...names] })
  const has = new Map<string, Set<string>>(h.rows.map(([u, ws]: any) => [u, new Set(ws)]))
  for (const u of read.units) {
    const may = (n: any, w: string) => { if (n.text && n.unit !== u.name && n.unit !== "library" && !(n.word && has.get(u.name)?.has(n.word))) appendFileSync(sock + ".promise", `${root.split("/").pop()}\t${u.name}\t${w}\t${n.word}\t${n.text}\n`) }
    if (u.steps.some((s: any) => s.is === "store") && !answer({ is: "having", list: ["a store"] }).rows.some(([n]: any) => n === u.name)) appendFileSync(sock + ".promise", `${root.split("/").pop()}\t${u.name}\ta store\n`)
    for (const s of u.steps) { if (s.is === "store") continue; if (s.is === "call") { s.c.outs.forEach((o: any) => may(o, "out")); if (s.c.callee.is === "known") may(s.c.callee.f, "known") } else { may(s.d, s.is); if (s.is === "is" && s.v.is === "func") may(s.v.func, "taken") } }
  }
}
createServer(c => {
  let b: any = Buffer.alloc(0), answer: any, root = ""
  c.on("error", () => {})
  c.on("data", d => {
    b = Buffer.concat([b, d])
    if (!answer) { const i = b.indexOf(10); if (i < 0) return; root = b.toString("utf8", 0, i); answer = reader(root); b = b.subarray(i + 1) }
    for (let n: any; (n = natAt(b, 0)) && b.length >= n[0] + n[1]; b = b.subarray(n[0] + n[1])) {
      const q = decode(b.subarray(n[1], n[0] + n[1]))
      if (q.is === "stop") { c.end(); return }
      const a = answer(q); if (a.is === "read") a.units = [...a.units] // more than one looks at them
      c.write(encode(a)); promise(root, answer, a)
    }
  })
}).listen(sock)
