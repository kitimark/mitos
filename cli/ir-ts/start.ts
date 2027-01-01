// Starts the reader with the TypeScript of the project, if that has the functions that are needed here, or with its own.
//
//     node start.ts <root of the project>
import { existsSync, readFileSync, readdirSync } from "node:fs"
import module from "node:module"
import { join, resolve } from "node:path"
import { pathToFileURL } from "node:url"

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

type Resolve = (specifier: string, context: unknown, next: (specifier: string, context: unknown) => unknown) => unknown
const { registerHooks } = module as unknown as { registerHooks?: (hooks: { resolve: Resolve }) => void } // from Node 22.15 on
const root = process.argv[2] ?? "."
const own = process.env["MITOS_TYPESCRIPT"] ?? typescriptOf(resolve(root))
/** A package can have this name and be a part of another one, or be broken. */
async function works(at: string): Promise<boolean> {
  try { const { default: t } = await import(pathToFileURL(at).href) as { default?: { createProgram?: unknown; sys?: unknown } }; return typeof t?.createProgram === "function" && !!t.sys } catch { return false }
}
if (own && registerHooks && await works(own)) registerHooks({ resolve: (s, c, next) => next(s === "typescript" ? pathToFileURL(own).href : s, c) })
const { serve } = await import("./main.ts")
await serve(root, process.stdin, b => { process.stdout.write(b) })
