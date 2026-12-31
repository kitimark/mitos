module

public import CliTest.Kit
public import Coverage.Ran
import all Coverage.Ran

public section

/-! `mitos-coverage ran`: each function writes down who called it, and no call is written down that did not happen. -/

namespace CliTest.Suite

/-- With each form that the program rewrites in its own way: `await`, a generator, a default value, a field, a getter, and a constructor. -/
private def code := "export function leaf() { return 1 }
export function sync() { leaf(); [1].map(() => leaf()) }
export async function slow() { await null; leaf(); return 2 }
export async function wait() { const x = slow(); other(); await x; late() }
export function other() {}
export function late() {}
export function* gen() { leaf(); yield 1; late() }
export function loop() { for (const _ of gen()) other() }
export class A { constructor() { leaf() } m() { late() } get g() { return other() } }
export class B extends A { constructor() { super(); this.m() } }
export function make() { new B().g }
export async function fails() { try { await slow2() } catch { late() } }
export async function slow2() { await null; throw 1 }
export async function* ag() { leaf(); yield 1; late() }
export async function al() { for await (const _ of ag()) other(); late() }
export class C { f = leaf(); static s = other(); g = () => late() }
export function field() { const c = new C(); c.g() }
export function dflt(x = leaf(), { y = other() } = {}, z = () => late()) { return z() }
export function strict() { \"use strict\"; if ((function (this: unknown) { return this }).call(undefined) === undefined) late() }
export function useDflt() { dflt() }
export async function many() { outer: for await (const _ of ag()) { if (_) continue outer }; return [await slow(), -(await slow())] }
"

/-- What really calls what, by hand. Who runs in the loop of `al` and `many` is not known, and `C.g` is a field that is called from `field`. -/
private def truth : List (String × List String) := [("sync", ["leaf", "sync.func1"]), ("sync.func1", ["leaf"]), ("slow", ["leaf"]), ("wait", ["slow", "other", "late"]),
  ("gen", ["leaf", "late"]), ("loop", ["gen", "other"]), ("A", ["leaf"]), ("A.m", ["late"]), ("A.g", ["other"]), ("B", ["A", "A.m"]), ("make", ["B", "A.g"]),
  ("fails", ["slow2", "late"]), ("ag", ["leaf", "late"]), ("al", ["late"]), ("C", ["leaf", "other"]), ("C.g", ["late"]), ("field", ["C", "C.g"]),
  ("dflt", ["leaf", "other", "dflt.func1"]), ("dflt.func1", ["late"]), ("strict", ["strict.func1", "late"]), ("useDflt", ["dflt"]), ("many", ["slow"])]

private def tests := "import * as a from \"./a.ts\"
a.sync(); await a.wait(); a.loop(); a.make(); await a.fails(); await a.al(); a.field(); a.useDflt(); a.strict(); await a.many()
"

/-- A getter that the reader does not find, as in `ts/define-getter-key` of the coverage. -/
private def missed := "export function target() { return 1 }
export interface I { size: number }
export function lazy(o: object, key: string, get: () => number) { Object.defineProperty(o, key, { get() { return get() } }) }
export function start(x: I) { return x.size }
export function main() { const o = {} as I; lazy(o, \"size\", () => target()); start(o) }
"

def ran : Suite where
  name := "Ran"
  run c := do
    let settings := [("tsconfig.json", "{\"compilerOptions\": {\"module\": \"esnext\", \"target\": \"esnext\", \"strict\": true, \"noEmit\": true, \"allowImportingTsExtensions\": true, \"moduleResolution\": \"bundler\"}}\n"),
      ("package.json", "{\"type\": \"module\"}\n")]
    let node := "node --experimental-strip-types --no-warnings t.ts"
    let p ← c.project "ran" (settings ++ [("src/a.ts", code), ("t.ts", tests.replace "./a.ts" "./src/a.ts")])
    group "every form" do
      let got ← Coverage.Ran.calls p.dir.toString ["src"] node
      let short (f : Coverage.Ran.Function) := ((f.names.headD "").splitOn "src/a.").getLast!
      let sort (cs : List (String × String)) := cs.mergeSort fun a b => a.1 < b.1 || a.1 == b.1 && a.2 ≤ b.2
      expectEq "what ran" (sort (got.2.map fun (a, b) => (short a, short b))) (sort (truth.flatMap fun (a, bs) => bs.map (a, ·)))
      expectEq "the program goes on as before" got.1.exitCode 0
      expect "the checkout is as it was" ((← p.read "src/a.ts") == code)
      expectEq "no call is lacking" (← Coverage.Ran.compare p.dir.toString ["src"] node) 0
    group "a folder that is not asked for" do
      let r ← (Coverage.Ran.compare p.dir.toString ["other"] node).toBaseIO
      expect "is an error" (r matches .error _)
    let q ← c.project "ran-missed" (settings ++ [("src/b.ts", missed), ("t.ts", "import { main } from \"./src/b.ts\"\nmain()\n")])
    group "a getter that the reader lacks" do
      expectEq "is found" (← Coverage.Ran.compare q.dir.toString ["src"] node) 1

end CliTest.Suite
