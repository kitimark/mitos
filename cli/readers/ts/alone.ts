// Which files of tests run alone. Vitest and Jest give each one its own modules and its own globals, so what one test puts into a list no other test finds there. If
// anything here is not sure, a file does not run alone, and an answer has more than happens.
import { existsSync, statSync } from "node:fs"
import { basename, dirname, join } from "node:path"
import ts from "typescript"
import { Said, ways } from "./facts.ts"
import { type Files, isJson, json } from "./files.ts"
import { stem } from "./names.ts"
import type { Question } from "./pen.ts"

/** As both runners name them, if nobody says something else. */
const isTest = (f: string) => /\.(test|spec)\.[cm]?[jt]sx?$/.test(f)
const isConfig = (f: string) => /(^|\/)(vite|vitest|jest)\.(config|workspace|projects)(\.\w+)*$/.test(f)
/** Packages that run tests in another way, so a project that has one can load two files into one program. */
const together = /^(@types\/)?(mocha|jasmine|jasmine-core|karma|cypress)$/
/** A command that runs tests in another way. The words after it can name what it runs. */
const command = /\b(?:bun(?: --\S+)* test|deno test|playwright test|(?:node|tsx)\b[^&|;]* --test|mocha|jasmine|karma|cypress|ava|tap|uvu)(?=$|[\s&|;])([^&|;]*)/g
/** A test that is written for such a runner. */
const other = /\bDeno\.test\b|["'](bun:test|node:test|@playwright\/test|mocha|jasmine|cypress|ava|tap|uvu)(\/[^"']*)?["']/
/** Options that let files share modules, or that give the work to a runner that nobody knows here. */
const shares = /\b(isolate|singleWorker|runner)["']?\s*(:(?!\s*true\b)|[,}])/
const under = (f: string, dir: string) => dir === "." || f === dir || f.startsWith(dir + "/")

export class Runners {
  private files: Files; private said: Said
  constructor(files: Files, said: Said) { this.files = files; this.said = said }
  private known?: { alone: string[]; not: string[]; asked: Question[] }

  /** Whether a file runs alone, and what that rests on. */
  alone(u: string): { yes: boolean; asked: Question[]; rests: string[] } {
    if (!isTest(u)) return { yes: false, asked: [], rests: [] }
    const by = this.known ??= this.read(), rests: string[] = [], said = this.said
    if (!by.alone.some(d => under(u, d)) || by.not.some(d => under(u, d)) || other.test(this.files.read(u))) return { yes: false, asked: by.asked, rests }
    // Another file can load this one if it has the name in quotes: for `import`, `vi.mock` or an option.
    let yes = true
    const name = basename(stem(u))
    rests.push(`names the test ${name}`)
    for (const f of this.named().get(name) ?? []) {
      rests.push(...Said.test(said.of(f), name))
      if (f !== u && said.of(f).tests.some(t => basename(t) === name && (!/^\.\.?\//.test(t) || join(dirname(f), t) === stem(u)))) yes = false
    }
    // What it loads can load something without saying what.
    const all = new Set([u])
    for (const f of all) { if (said.of(f).ways.has(ways.loads)) yes = false; for (const t of said.targets(f)) all.add(t) }
    return { yes, asked: by.asked, rests }
  }

  private names?: Map<string, Set<string>>
  /** The files that have the name of a test in quotes, by its last part. */
  private named() {
    if (!this.names) { this.names = new Map(); for (const f of this.files.own) for (const t of this.said.of(f).tests) { const b = basename(t), s = this.names.get(b); if (s) s.add(f); else this.names.set(b, new Set([f])) } }
    return this.names
  }

  /** The folders whose tests Vitest or Jest runs, and the files and folders that something else runs. There are none if files can share modules. */
  private read(): { alone: string[]; not: string[]; asked: Question[] } {
    const alone: string[] = [], not: string[] = [], own = new Set<string>(), root = this.files.root
    const packages = this.files.named(["package.json"], f => basename(f) === "package.json"), configs = this.files.named(["vite.", "vitest.", "jest."], isConfig)
    const asked = [...packages.asked, ...configs.asked, ...packages.files.map((path): Question => ({ is: "file", path }))]
    const none = { alone: [], not: [], asked }
    const there = (path: string) => { asked.push({ is: "there", path }); return existsSync(join(root, path)) }
    for (const f of packages.files) {
      const j = json(join(root, f)), dir = dirname(f)
      if (typeof j["name"] === "string") own.add(j["name"])
      const needs = ["dependencies", "devDependencies"].flatMap(k => isJson(j[k]) ? Object.keys(j[k]) : [])
      if (needs.some(p => p === "vitest" || p === "jest")) alone.push(dir)
      if (needs.some(p => together.test(p))) not.push(dir)
      for (const s of isJson(j["scripts"]) ? Object.values(j["scripts"]) : []) {
        if (typeof s !== "string") continue
        if (/isolate|singleWorker/i.test(s)) return none
        for (const m of s.matchAll(command)) {
          const words = m[1]!.trim().split(/\s+/)
          // A word after an option can be its value.
          const paths = words.filter((w, i) => w && !w.startsWith("-") && !words[i - 1]?.startsWith("-")).map(w => join(dir, w)).filter(there)
          not.push(...paths.length ? paths : [dir])
        }
        for (const m of s.matchAll(/\b(?:vitest|jest)\b[^&|;]*?\s(?:--config|-c)[ =](\S+)/g)) { const at = join(dir, m[1]!); if (!there(at)) return none; configs.files.push(at) }
      }
      if (isJson(j["jest"]) && shares.test(JSON.stringify(j["jest"]))) return none
    }
    if (!alone.length) return none
    // A config can take its options from another file of the project.
    const all = new Set(configs.files)
    for (const f of all) {
      asked.push({ is: "file", path: f })
      const text = this.files.read(f)
      if (shares.test(text)) return none
      const preset = /\bpreset["']?\s*:\s*["']([^"']+)["']/.exec(text)?.[1]
      for (const from of [...ts.preProcessFile(text, true, true).importedFiles.map(i => i.fileName), ...preset === undefined ? [] : [preset]]) {
        if ([...own].some(p => under(from, p))) return none
        if (!from.startsWith(".")) continue
        const at = join(dirname(f), from), to = [...["", ".ts", ".mts", ".js", ".mjs", ".cjs", ".json", "/index.ts", "/index.js"].map(e => stem(at) + e), at].find(x => there(x) && statSync(join(root, x)).isFile())
        if (to === undefined) return none
        all.add(to)
      }
    }
    return { alone, not, asked }
  }
}
