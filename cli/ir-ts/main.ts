// The TypeScript reader of the trial. It answers what mitos asks, and knows no protocol and no library.
import { readFileSync } from "node:fs"
import { dirname, join, relative, resolve } from "node:path"
import { pathToFileURL } from "node:url"
import ts from "typescript"
import { type Ask, type Say, decode, encode, natAt } from "./pen.ts"
import { Project, write } from "./steps.ts"

const parsed = new Map<string, ts.SourceFile | undefined>() // the files of the language itself, for more than one project

export function reader(root: string) {
  root = resolve(root)
  let p: Project | undefined
  const project = () => p ??= new Project(root, load(root))
  const words = new Map<string, Set<string>>()
  return (q: Ask): Say => {
    try {
      switch (q.is) {
        case "index": {
          const us = [...project().units.keys()].sort()
          return us.length ? { is: "units", units: us } : { is: "failed", why: `no file is in ${root}` }
        }
        case "having": return { is: "having", rows: [...project().units].flatMap(([u, f]) => {
          let ws = words.get(u)
          if (!ws) words.set(u, ws = project().wordsOf(f))
          const has = q.list.filter(w => ws.has(w))
          return has.length ? [[u, has] as [string, string[]]] : []
        }) }
        case "read": return { is: "read", units: q.list.map(u => write(project(), u)) }
        case "stop": return { is: "failed", why: "stopped" }
      }
    } catch (e) { return { is: "failed", why: String((e as Error).stack ?? e).slice(0, 2000) } }
  }
}

/** All source files below the root, with the options of its tsconfig.json. What cannot be found has the type any. */
function load(root: string): ts.Program {
  const at = join(root, "tsconfig.json")
  const has = ts.sys.fileExists(at) ? ts.readConfigFile(at, ts.sys.readFile).config ?? {} : {}
  const c = ts.parseJsonConfigFileContent(has, ts.sys, root)
  const options: ts.CompilerOptions = { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext, moduleResolution: ts.ModuleResolutionKind.Bundler, jsx: ts.JsxEmit.Preserve, ...c.options, allowJs: true, checkJs: false, noEmit: true, skipLibCheck: true, composite: false, incremental: false }
  const files = ts.sys.readDirectory(root, [".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs"], ["**/node_modules", "**/dist", "**/build"], undefined)
  const host = ts.createCompilerHost(options, true)
  const plain = host.getSourceFile
  const lib = dirname(ts.getDefaultLibFilePath(options))
  host.getSourceFile = (f, o, ...r) => {
    if (dirname(f) !== lib) return plain(f, o, ...r)
    const k = `${f} ${typeof o === "object" ? `${o.languageVersion} ${o.impliedNodeFormat}` : o}`
    if (!parsed.has(k)) parsed.set(k, plain(f, o, ...r))
    return parsed.get(k)
  }
  return ts.createProgram({ rootNames: [...new Set([...c.fileNames, ...files])], options, host })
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
