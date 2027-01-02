// What a reader promises, on small projects: node --test reader.test.ts
import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { dirname, join } from "node:path"
import { test } from "node:test"
import { reader } from "./main.ts"
import type { Name, Unit } from "./pen.ts"

type Files = Record<string, string>
const settings = { "tsconfig.json": `{ "compilerOptions": { "strict": true, "module": "esnext", "moduleResolution": "bundler", "types": [] } }` }

/** All units of a project. What a unit writes of another one it has to have the word of. */
function read(files: Files): Map<string, Unit> {
  const root = mkdtempSync(join(tmpdir(), "mitos-ts-"))
  try {
    for (const [f, text] of Object.entries(files)) { mkdirSync(dirname(join(root, f)), { recursive: true }); writeFileSync(join(root, f), text) }
    const answer = reader(root), index = answer({ is: "index", list: [] })
    assert(index.is === "units", JSON.stringify(index))
    const got = answer({ is: "read", list: index.units })
    assert(got.is === "read", JSON.stringify(got))
    const units = [...got.units], names = new Set<string>()
    const writes = (u: Unit): Name[] => [...u.steps.flatMap(s => s.is === "store" ? [] : s.is === "call" ? [...s.c.outs, ...s.c.callee.is === "known" ? [s.c.callee.f] : []] : [s.d, ...s.is === "is" && s.v.is === "func" ? [s.v.func] : []]),
      ...u.refs.filter(r => r.src.unit === u.name).map(r => r.dst)].filter(n => n.text && n.unit !== u.name && n.unit !== "library")
    for (const u of units) { for (const n of writes(u)) names.add(n.word); for (const w of u.rests) names.add(w) }
    const having = answer({ is: "having", list: [...names, "a store"] })
    assert(having.is === "having")
    const has = new Map(having.rows.map(([u, ws]) => [u, new Set(ws)]))
    for (const u of units) {
      for (const n of writes(u)) assert(has.get(u.name)?.has(n.word), `${u.name} names ${n.text}, and has no word ${n.word}`)
      if (u.steps.some(s => s.is === "store")) assert(has.get(u.name)?.has("a store"), `${u.name} has a store, and not its word`)
    }
    return new Map(units.map(u => [u.name, u]))
  } finally { rmSync(root, { recursive: true }) }
}
const shown = (u: Unit | undefined) => u!.decls.filter(d => d.kind !== "inner" && d.kind !== "module").map(d => d.shown)
/** Who uses what, by the names that a person types. */
function uses(units: Map<string, Unit>): string[] {
  const all = new Map([...units.values()].flatMap(u => u.decls.map(d => [d.name.text, d.shown] as const)))
  const name = (n: Name) => n.text ? all.get(n.text) ?? n.text : `?${n.word}`
  return [...new Set([...units.values()].flatMap(u => u.refs.map(r => `${name(r.src)} ${r.how} ${name(r.dst)}`)))]
}
/** Which functions a function calls by their name. */
const calls = (u: Unit | undefined, from: string) => u!.steps.flatMap(s => s.is === "call" && s.c.site.word.endsWith(from) && s.c.callee.is === "known" ? [s.c.callee.f.text] : [])

test("names", () => {
  const u = read({ ...settings, "web/orders.ts": `
export class OrderPage { #id = 1; static all() {} get size() { return 1 } submit = () => {}; constructor(private api: Api) {} [Symbol.iterator]() {} }
interface Api { get(): void; url: string }
type View = { show(): void }
export const orders = { get() {}, list: () => 1, limit: 10, deep: { no: 1 } }
export const { a, b: [c] } = { a: 1, b: [2] }
enum Kind { Small }
namespace N { export function f() {} }
export default () => { function inner() {} }
` })
  assert.deepEqual(shown(u.get("web/orders.ts")).map(x => x.replace("web/orders.", "")), ["OrderPage", "OrderPage.#id", "OrderPage.all", "OrderPage.size", "OrderPage.submit", "OrderPage.api", "OrderPage.@@iterator",
    "Api", "Api.get", "Api.url", "View", "View.show", "orders", "orders.get", "orders.list", "orders.limit", "orders.deep", "a", "c", "Kind", "Kind.Small", "N", "N.f", "default"])
  assert(u.get("web/orders.ts")!.decls.some(d => d.kind === "inner" && d.shown.startsWith("web/orders.default.inner@")))
})

test("names of JavaScript before modules", () => {
  const u = read({ "lib/orders.js": "exports.get = function () {}\nfunction X() {}\nX.prototype.run = function () {}\napp.use = () => {}\n", "lib/all.js": "module.exports = { get() {} }\n", "lib/one.js": "module.exports = function () {}\n" })
  assert.deepEqual(shown(u.get("lib/orders.js")), ["lib/orders.get", "lib/orders.X", "lib/orders.X.run", "lib/orders.app.use"])
  assert.deepEqual(shown(u.get("lib/all.js")), ["lib/all.default", "lib/all.get"])
  assert.deepEqual(shown(u.get("lib/one.js")), ["lib/one.default"])
})

test("two files that differ only in the ending keep it", () => {
  const u = read({ ...settings, "a.ts": "export function f() {}", "a.tsx": "export function f() {}" })
  assert.deepEqual([...u.values()].flatMap(shown).sort(), ["a.ts.f", "a.tsx.f"])
})

test("uses through other names", () => {
  const us = uses(read({ ...settings, "a.ts": "export function one() {}\nexport default function two() {}\nexport class C { go() {} }", "b.ts": "export { one as uno, default as dos } from './a'\nexport * as all from './a'",
    "c.ts": "import { uno, dos, all } from './b'\nimport two from './a'\nexport function f(x: any, c: InstanceType<typeof all.C>) { uno(); dos(); all.one(); two(); c.go(); x.go() }" }))
  for (const x of ["c.f uses a.one", "c.f uses a.two", "c.f uses a.C.go", "c.f uses ?go", "b uses a.one", "c uses a.two", "c uses b"]) assert(us.includes(x), `${x}\n${us.join("\n")}`)
})

test("a text that is a key names the member", () => {
  const us = uses(read({ ...settings, "a.ts": `export interface Api { go(): void; no: string }
function one<T extends keyof Api>(k: T) { return k }
function two<O, K extends keyof O>(o: O, k: K) { return o[k] }
export function f(a: Api) { one("go") }
export function g(a: Api) { two(a, "go") }
export function h(a: Api, k: string) { h(a, "go") }` }))
  for (const x of ["a.f uses a.Api.go", "a.g uses a.Api.go", "a.h uses ?go"]) assert(us.includes(x), `${x}\n${us.join("\n")}`)
  for (const x of ["a.f uses ?go", "a.g uses ?go", "a.h uses a.Api.go"]) assert(!us.includes(x), x)
})

test("a place that gets to parts without their names", () => {
  /** The lines of a.ts with such a place. */
  const places = (code: string, more: Files = {}) => read({ "tsconfig.json": `{ "compilerOptions": { "strict": true, "module": "esnext", "moduleResolution": "bundler", "types": [], "lib": ["esnext"] } }`, "a.ts": code, ...more }).get("a.ts")!.refs.filter(r => !r.dst.text && !r.dst.word).map(r => +r.at.split(":")[1]!)
  const c = "class C { target() {} }\ndeclare const k: string, n: number, o: C, x: any, l: C[], r: Record<string, number>\n"
  for (const s of ["x[k]()", "o[k as keyof C]()", "const { [k]: f } = x", "Object.values(o)", "Reflect.get(o, k)", "const { get } = Reflect; get(o, k)", "Object.getOwnPropertyDescriptors(o)"]) assert.deepEqual(places(c + s), [3], s)
  // A number in a list, a text, and a record of plain values have none.
  for (const s of ["l[n]", "k[n]", "r[k]", "new Map<string, C>().get(k)", "Object.keys(o)", "({ ...o })"]) assert.deepEqual(places(c + s), [], s)
  // Where the project has an accessor, a copy runs it.
  for (const s of ["r[k]", "({ ...o })", "Object.assign({}, o)"]) assert.deepEqual(places(c + s, { "b.ts": "export class D { get size() { return 1 } }" }), [3], s)
})

test("a member of an unknown value can have another name of its own", () => {
  const words = (files: Files) => read({ ...settings, ...files }).get("a.ts")!.refs.filter(r => !r.dst.text && r.dst.word).map(r => r.dst.word)
  assert(words({ "a.ts": "function target() {}\nconst x: any = { f: target }\nx.f()" }).includes("target"))
  assert(words({ "a.ts": "import * as d from './d'\nconst x: any = d\nx.last()", "d.ts": "export { other as last } from './c'", "c.ts": "import { target as t } from './b'\nexport { t as other }", "b.ts": "export function target() {}" }).includes("target"))
  // A parameter says nothing about a thing with its name.
  assert(!words({ "a.ts": "export const x: any = (target: string) => ({ f: target })\nx.f()", "b.ts": "export function target() {}" }).includes("target"))
})

test("a pattern that is assigned, and `new this`", () => {
  const u = read({ ...settings, "a.ts": "class C { target() {}\n static make() { return new this() } }\nlet f: () => void\nfor ({ target: f } of [new C()]) f()" })
  const all = uses(u).join("\n")
  assert.match(all, /a\.C\.make.*a\.C\b/); assert.match(all, /a\.C\.target/)
})

test("a member stands for the one of its interface", () => {
  const us = uses(read({ ...settings, "a.ts": "export interface I { f(): void }\nexport class S implements I { f() {} }\nexport const o: I = { f() {} }" }))
  for (const x of ["a.I.f can-be a.S.f", "a.I.f can-be a.o.f", "a.o.f uses a.I.f"]) assert(us.includes(x), `${x}\n${us.join("\n")}`)
})

test("a package of the project that is not built is its source", () => {
  const u = read({ ...settings, "kit/package.json": `{ "name": "@shop/kit", "exports": { "./v2": { "types": "./dist/v2.d.ts" } } }`, "kit/src/v2.ts": "export function shout() {}", "web/page.ts": "import { shout } from '@shop/kit/v2'\nexport function open() { shout() }" })
  assert.deepEqual(calls(u.get("web/page.ts"), "open"), ["kit/src/v2.ts.shout"])
  assert.deepEqual(u.get("web/page.ts")!.imports, ["kit/src/v2.ts"])
  assert.deepEqual(u.get("web/page.ts")!.gaps, [])
})

test("each file has the settings of its tsconfig.json", () => {
  const conf = (x: string) => `{ "compilerOptions": { "module": "esnext", "moduleResolution": "bundler", "types": [], "paths": { "@/*": ["./${x}/*"] } } }`
  const u = read({ "one/tsconfig.json": conf("a"), "two/tsconfig.json": conf("b"), "one/a/x.ts": "export function f() {}", "two/b/x.ts": "export function f() {}", "one/m.ts": "import { f } from '@/x'\nexport function go() { f() }", "two/m.ts": "import { f } from '@/x'\nexport function go() { f() }" })
  assert.deepEqual([calls(u.get("one/m.ts"), "go"), calls(u.get("two/m.ts"), "go")], [["one/a/x.ts.f"], ["two/b/x.ts.f"]])
})

test("the script of a page is read, and its markup names what it has a word of", () => {
  for (const [f, text] of [["P.vue", "<template>\n<button @click=\"submit\"/>\n<my-list/>\n</template>\n<script setup lang=\"ts\">\nimport MyList from './MyList.vue'\nimport { send, other } from './api'\nfunction submit() { send() }\nfunction hidden() { other() }\n</script>"],
    ["P.svelte", "<script lang=\"ts\">\nimport MyList from './MyList.vue'\nimport { send, other } from './api'\nfunction submit() { send() }\nfunction hidden() { other() }\n</script>\n\n\n<button on:click={submit}/><MyList/>"]] as const) {
    const u = read({ ...settings, [f]: text, "MyList.vue": "<script>\nexport default { mounted() {} }\n</script>", "api.ts": "export function send() {}\nexport function other() {}" }), p = u.get(f)!
    assert.deepEqual(calls(p, "submit"), ["api.ts.send"])
    const given = p.steps.flatMap(s => s.is === "call" && s.c.callee.is === "known" && s.c.callee.f.text === "library markup" ? s.c.args.map(a => a.text) : [])
    const func = new Set(p.steps.flatMap(s => s.is === "is" && s.v.is === "func" && given.includes(s.d.text) ? [s.v.func.text] : []))
    assert.deepEqual([...func], [`${f}.submit`])
    assert.equal(given.length, 3) // nobody, `submit` and the other page
    assert.equal(p.fns.find(x => x.name.text === `${f}.submit`)!.line, `${f}:${f === "P.vue" ? 8 : 4}`)
    assert(p.refs.some(r => r.dst.word === "submit" && !r.dst.text))
  }
})

test("a tag with a name of a member that only a type describes", () => {
  const u = read({ ...settings, "gen.ts": `type Client<T> = { [K in keyof T]: () => void }
export declare const service: { client: Client<{
  /**
   * @generated from rpc shop.v1.Orders.Get
   */
  get: { kind: "unary" }
  /** @deprecated since long ago */
  old: { kind: "unary" }
}> }`, "a.ts": "import { service } from './gen'\nexport function f() { service.client.get(); service.client.old() }\nexport function g() { const { get } = service.client; get() }\nexport const server: typeof service.client = { get() {}, old() {} }" })
  const docs = u.get("a.ts")!.steps.flatMap(s => s.is === "call" && s.c.callee.is === "known" && s.c.callee.f.text.startsWith("library doc") ? [[s.c.callee.f.text, s.c.site.text]] : [])
  assert.deepEqual(docs.sort(), [["library doc @generated from rpc", "a.ts:2"], ["library doc @generated from rpc", "a.ts:3"], ["library doc given @generated from rpc", "a.ts:4"]])
  assert(u.get("a.ts")!.steps.some(s => s.is === "is" && s.v.is === "text" && s.v.text === "shop.v1.Orders.Get"))
})

test("what is missing", () => {
  const u = read({ ...settings, "a.ts": "import { x } from './gone'\nimport y from 'far-away'\nimport './a.css'\nexport const z = [x, y]\neval('1')\nexport const l = (n: string) => import(n)", "b.ts": "export function f( {" })
  const why = (f: string) => u.get(f)!.gaps.map(g => `${g.at} ${g.why.split(".  ")[0]} -> ${g.dst.map(d => d.text)}`)
  assert.equal(why("a.ts").length, 4)
  assert.match(why("a.ts")[0]!, /^a.ts:1 imports .\/gone, which is not found -> $/)
  assert.match(why("a.ts")[1]!, /^a.ts:2 imports far-away, which is not found.* -> library far-away$/)
  assert.match(why("a.ts")[2]!, /^a.ts:5 runs a text with eval/)
  assert.match(why("a.ts")[3]!, /^a.ts:6 loads a module by a name that is not known/)
  assert.equal(why("b.ts").length, 1)
})

test("what was asked", () => {
  const u = read({ ...settings, "a.ts": "import { f } from './b'\nexport async function go(x: any) { await x; f() }", "b.ts": "export function f() {}", "a.test.ts": "import './a'" })
  const a = u.get("a.ts")!
  assert(a.asked.some(q => q.is === "file" && q.path === "a.ts") && a.asked.some(q => q.is === "file" && q.path === "tsconfig.json"))
  assert(a.rests.includes("makes then"))
  const root = mkdtempSync(join(tmpdir(), "mitos-ts-"))
  writeFileSync(join(root, "base.json"), "{}"); writeFileSync(join(root, "tsconfig.json"), `{ "extends": "./base.json" }`); writeFileSync(join(root, "a.ts"), "")
  const index = reader(root)({ is: "index", list: [] })
  rmSync(root, { recursive: true })
  assert(index.is === "units")
  assert.deepEqual(index.asked.flatMap(q => q.is === "file" ? [q.path] : []).sort(), ["base.json", "tsconfig.json"])
  assert(index.asked.some(q => q.is === "folder" && q.path === "."))
  assert.deepEqual([a.test, u.get("a.test.ts")!.test], [false, true])
})

test("a file that Git knows and that is gone changes an answer", () => {
  const root = mkdtempSync(join(tmpdir(), "mitos-ts-")), git = (...args: string[]) => execFileSync("git", ["-C", root, ...args], { encoding: "utf8" })
  try {
    writeFileSync(join(root, "a.ts"), ""); writeFileSync(join(root, "b.ts"), "")
    git("init", "-q"); git("add", "-A")
    const ask = () => { const x = reader(root)({ is: "index", list: [] }); assert(x.is === "units"); return { units: x.units, said: x.asked.flatMap(q => q.is === "command" ? [git(...q.run.slice(1))] : []) } }
    const before = ask()
    rmSync(join(root, "b.ts"))
    const after = ask()
    assert.deepEqual([before.units, after.units], [["a.ts", "b.ts"], ["a.ts"]])
    assert.notDeepEqual(before.said, after.said)
  } finally { rmSync(root, { recursive: true }) }
})

test("what code outside can name", () => {
  const f = "(f: () => void) { f() }"
  const outside = (files: Files) => [...read({ ...settings, ...files })].flatMap(([, u]) => u.decls.filter(d => d.outside).map(d => d.shown)).sort()
  const library = `{ "name": "lib", "exports": { ".": "./index.ts", "./sub": "./sub.ts" } }`
  // By `export *`, by another name, as a default, and through a subpath.
  assert.deepEqual(outside({ "package.json": library, "index.ts": "export * from './all'\nexport { one as two } from './one'\nfunction own() {}\nexport { own as other }\nfunction inner() {}", "all.ts": `export function all${f}`, "one.ts": `export function one${f}\nfunction hidden${f}`, "sub.ts": `export default function${f}` }), ["all.all", "index.own", "one.one", "sub.default"])
  // The public methods of a class.
  assert.deepEqual(outside({ "package.json": library, "index.ts": `export class Box { open${f} static make${f} field = ${f.replace(")", ") =>")}; private shut${f} #own${f} }\nclass Apart { m${f} }` }), ["index.Box", "index.Box.field", "index.Box.make", "index.Box.open"])
  // What an object has in it, also by a variable, and what a function gives back.
  const object = outside({ "package.json": library, "index.ts": `function local${f}\nfunction late${f}\nfunction called() { return 1 }\nconst table = { late }\nexport const api = { get${f}, local, table, n: called() }\nexport function make() { return { run${f} } }\nexport default { go${f} }` })
  for (const x of ["index.api.get", "index.local", "index.late", "index.make", "index.default.go"]) assert(object.includes(x), `${x} is not in ${object}`)
  assert(object.some(x => x.startsWith("index.make.run@")) && !object.includes("index.called"), `${object}`)
  // JavaScript before modules.
  assert.deepEqual(outside({ "package.json": `{ "name": "lib", "main": "index.js" }`, "index.js": `exports.get = function ${f.replace(": () => void", "")}\nfunction inner() {}` }), ["index.get"])
  assert.deepEqual(outside({ "package.json": `{ "name": "lib", "main": "index.js" }`, "index.js": "module.exports = { get(f) { f() }, put }\nfunction put() {}\nfunction inner() {}" }), ["index.default", "index.get", "index.put", "index.put"])
  assert.deepEqual(outside({ "package.json": `{ "name": "lib", "main": "index.js" }`, "index.js": "function put() {}\nmodule.exports = put" }), ["index.put"])
  // A library hands on what a private package has. Nobody outside can install the private one itself.
  const two = { "a/package.json": `{ "name": "a", "private": true, "exports": "./index.ts" }`, "a/index.ts": `export function shared${f}`, "b/index.ts": "export { shared } from 'a'" }
  assert.deepEqual(outside({ ...two, "b/package.json": `{ "name": "b", "main": "index.js" }` }), ["a/index.shared"])
  assert.deepEqual(outside({ ...two, "b/package.json": `{ "name": "b", "private": true, "main": "index.js" }` }), [])
  // A package needs no `main` if it has an index, and a package.json without a name belongs to the folder above.
  assert.deepEqual(outside({ "package.json": `{ "name": "lib" }`, "index.ts": "", "src/package.json": `{ "type": "module" }`, "src/a.ts": "export function a() {}" }), ["src/a.a"])
  assert.deepEqual(outside({ "package.json": `{ "name": "app" }`, "src/a.ts": "export function a() {}" }), [])
  assert.deepEqual(outside({ "a.ts": "export function a() {}" }), [])
  // A test gives nothing on.
  assert.deepEqual(outside({ ...two, "b/package.json": `{ "name": "b", "main": "index.js" }`, "b/index.ts": "", "b/b.test.ts": "import { shared } from 'a'\nexport function t() { shared(t) }" }), [])
})

test("what makes a file one that others can import is asked of the disk", () => {
  const u = read({ ...settings, "package.json": `{ "name": "lib" }`, "src/a.ts": "export function a() {}", "src/b.ts": "import { a } from './a'\na()" }).get("src/a.ts")!
  for (const path of ["package.json", "src/package.json"]) assert(u.asked.some(q => q.is === "file" && q.path === path), path)
  assert(u.asked.some(q => q.is === "there" && q.path === "index.ts"))
  assert(u.rests.includes("outside src/a.ts"))
})

test("a file of tests that runs alone", () => {
  const list = { "list.ts": "export const all: unknown[] = []" }, t = "import { all } from './list'\nall.push(1)"
  const alone = (files: Files) => [...read({ ...settings, ...list, "p.test.ts": t, "q.test.ts": t, ...files })].filter(([, u]) => u.alone).map(([f]) => f).sort()
  const vitest = `{ "devDependencies": { "vitest": "5" } }`
  assert.deepEqual(alone({ "package.json": vitest }), ["p.test.ts", "q.test.ts"])
  assert.deepEqual(alone({ "package.json": `{ "devDependencies": { "jest": "30" } }` }), ["p.test.ts", "q.test.ts"])
  assert.deepEqual(alone({}), [])
  // Another runner, no isolation in a script or a config, or a config that is not found.
  assert.deepEqual(alone({ "package.json": `{ "devDependencies": { "vitest": "5", "mocha": "11" } }` }), [])
  assert.deepEqual(alone({ "package.json": `{ "devDependencies": { "vitest": "5" }, "scripts": { "test": "vitest run --no-isolate" } }` }), [])
  assert.deepEqual(alone({ "package.json": vitest, "vitest.config.ts": "import { test } from './shared'\nexport default { test }", "shared.ts": "export const test = { isolate: false }" }), [])
  assert.deepEqual(alone({ "package.json": vitest, "vitest.config.ts": "import { test } from './nowhere'\nexport default { test }" }), [])
  assert.deepEqual(alone({ "package.json": vitest, "jest.config.json": `{ "runner": "x" }` }), [])
  // A test that another one loads, and one that can load any.
  assert.deepEqual(alone({ "package.json": vitest, "p.test.ts": "import './q.test'", "r.test.ts": t }), ["p.test.ts", "r.test.ts"])
  assert.deepEqual(alone({ "package.json": vitest, "p.test.ts": "import { load } from './load'\nload('./q' + '.test')", "load.ts": "export const load = (name: string) => import(name)" }), ["q.test.ts"])
})

test("a package that is not there is asked for in each folder above", () => {
  const a = read({ ...settings, "web/src/a.ts": "import { f } from '@x/gone/sub'\nf()" }).get("web/src/a.ts")!
  for (const path of ["web/src/node_modules/@x/gone", "web/node_modules/@x/gone", "web/node_modules", "node_modules/@x/gone"]) assert(a.asked.some(q => q.is === "there" && q.path === path), path)
})

test("a library has one name in each project", () => {
  const u = read({ "package.json": "{}", "node_modules/kit/package.json": `{ "name": "kit", "version": "1.0.0", "types": "index.d.ts" }`, "node_modules/kit/index.d.ts": "export declare function run(f: () => void): void\nexport declare class K { go(): void }",
    "node_modules/bare/package.json": `{ "name": "bare", "version": "1.0.0" }`, "node_modules/bare/index.js": "exports.go = () => {}", "a.js": "import { run, K } from 'kit'\nimport bare from 'bare'\nexport function f() { run(() => {}); new K().go(); bare.go(); [1].map(String); fetch('/') }" })
  assert.deepEqual(calls(u.get("a.js"), "a.js.f"), ["library kit.run", "library kit.K", "library kit.K.go", "library bare.default.go", "library js.Array.map", "library js.fetch"])
})

test("a file is read again if what is behind its imports is another thing", () => {
  const pkg = { "node_modules/kit/package.json": `{ "name": "kit", "version": "1.0.0", "types": "index.d.ts" }`, "node_modules/kit/index.d.ts": "export * from './more'", "node_modules/kit/more.d.ts": "export declare const n: number" }
  const start = { ...settings, ...pkg, "a.ts": "import { b } from './b'\nexport const a = b()", "b.ts": "import { c } from './c'\nexport const b = () => c(1)", "c.ts": "import { n } from 'kit'\nexport function c(x: number): number { return x + n }\nexport const d = [() => 1]", "apart.ts": "export const x = 1" }
  const word = (files: Files, u: string) => read(files).get(u)!.rests.filter(w => w.startsWith("rests on ")).join()
  const others = (to: Files): string[] => ["a.ts", "b.ts", "c.ts", "apart.ts"].filter(u => word(start, u) !== word({ ...start, ...to }, u))
  assert.deepEqual(others({}), [])
  // The source says what `c` gives, so nobody sees how it is made. What stands after it has the same names.
  const inside = { "c.ts": "import { n } from 'kit'\nexport function c(x: number): number { const y = x * 2; return y + n }\nexport const d = [() => 1]" }
  assert.deepEqual(others(inside), [])
  const names = (files: Files) => read(files).get("c.ts")!.fns.map(f => f.name.text)
  assert.deepEqual(names(start), names({ ...start, ...inside }))
  assert.deepEqual(others({ "c.ts": "import { n } from 'kit'\nexport function c(x: string): string { return x + n }\nexport const d = [() => 1]" }), ["a.ts", "b.ts"])
  // `b` does not say it, so its body counts.
  assert.deepEqual(others({ "b.ts": "import { c } from './c'\nexport const b = () => String(c(1))" }), ["a.ts"])
  assert.deepEqual(others({ "node_modules/kit/more.d.ts": "export declare const n: string" }), ["a.ts", "b.ts", "c.ts"])
  assert.deepEqual(others({ "c/index.ts": "export const c = 1" }), [])
  assert.deepEqual(others({ "c.ts": "import { n } from 'kit'" }), ["a.ts", "b.ts"])
  // Each file sees these.
  assert.deepEqual(others({ "global.d.ts": "declare function late(): void" }), ["a.ts", "b.ts", "c.ts", "apart.ts"])
  assert.deepEqual(others({ "tsconfig.json": settings["tsconfig.json"].replace("true", "false") }), ["a.ts", "b.ts", "c.ts", "apart.ts"])
})

test("a file that exports all others, and the word `exports` in a module, lead to no name that is not meant", () => {
  const n = 40, files: Files = { ...settings, "all.ts": Array.from({ length: n }, (_, i) => `export * from "./f${i}"`).join("\n") }
  for (let i = 0; i < n; i++) files[`f${i}.ts`] = `import { ${Array.from({ length: n }, (_, j) => `g${j}`).join(", ")} } from "./all"\nexport function g${i}(s: { exports: number }) { s.exports = ${i}; return g${(i + 1) % n}(s) }\nexport const o${i} = { m: g${(i + 2) % n} }`
  const words = read(files).get("f0.ts")!.rests.filter(w => w.startsWith("also m ="))
  assert.deepEqual(words.sort(), Array.from({ length: n }, (_, i) => `also m = g${i}`).filter(w => words.includes(w)).sort())
  // In CommonJS a name can be all that the file gives.
  const u = read({ "package.json": "{}", "a.js": "exports.run = function f() {}", "b.js": "const { run } = require('./a')\nmodule.exports = { go: run }\nfunction t(x) { x.go() }" }).get("b.js")!
  assert(u.refs.some(r => r.dst.text.includes("run") || r.dst.word === "run"))
})
