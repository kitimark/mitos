// Starts the reader with the TypeScript of the project, if that has the functions that are needed here, or with its own.
//
//     node start.ts <root of the project>
import { existsSync, readFileSync, readdirSync } from "node:fs"
import module from "node:module"
import { join, resolve } from "node:path"

/** From 5.5 to 6. In version 7 the checker is another program, and each question to it is a message. */
function typescriptOf(root: string): string | undefined {
  const at = (dir: string): string | undefined => {
    const f = join(dir, "node_modules/typescript/package.json")
    if (!existsSync(f)) return
    const v = /"version"\s*:\s*"(\d+)\.(\d+)/.exec(readFileSync(f, "utf8"))
    return v && (v[1] === "6" || v[1] === "5" && +v[2]! >= 5) ? join(dir, "node_modules/typescript/lib/typescript.js") : undefined
  }
  return at(root) ?? ["packages", "apps", "."].flatMap(d => { const p = join(root, d); return existsSync(p) ? readdirSync(p, { withFileTypes: true }).filter(e => e.isDirectory() && !e.name.startsWith(".") && e.name !== "node_modules").map(e => join(p, e.name)) : [] }).map(at).find(x => !!x)
}

type Next = (at: string, context: unknown) => unknown
const { registerHooks } = module as unknown as { registerHooks?: (hooks: { resolve: (specifier: string, context: unknown, next: Next) => unknown; load?: (url: string, context: unknown, next: Next) => unknown }) => void } // from Node 22.15 on
const root = process.argv[2] ?? "."
const own = process.env["MITOS_TYPESCRIPT"] ?? typescriptOf(resolve(root))
const require = module.createRequire(import.meta.url)
type Compiler = { createProgram?: unknown; sys?: unknown }
/** A package can have this name and be a part of another one, or be broken. */
function works(at: string): Compiler | undefined {
  try { const t = require(at) as Compiler | undefined; return typeof t?.createProgram === "function" && t.sys ? t : undefined } catch { return }
}
if (registerHooks) {
  // `require` only runs the file. An `import` of it also looks through its 9 MB for the names that it exports, which takes longer than a small project needs for everything else.
  const shared = globalThis as unknown as { mitosTypescript?: Compiler }
  shared.mitosTypescript = own && works(own) || require("typescript") as Compiler
  const url = "mitos:typescript"
  registerHooks({
    resolve: (s, c, next) => s === "typescript" ? { url, shortCircuit: true } : next(s, c),
    load: (at, c, next) => at === url ? { format: "module", source: "export default globalThis.mitosTypescript", shortCircuit: true } : next(at, c),
  })
}
const { serve } = await import("./main.ts")
await serve(root, process.stdin, b => { process.stdout.write(b) })
