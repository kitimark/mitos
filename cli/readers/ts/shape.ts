// What other files can see of a source file, and names of places that stay when only the inside of a function changes.
import ts from "typescript"

/** The bodies that no type of another file depends on, since the source says what the function gives: `start`, `end`, and how many letters went before. */
type Bodies = { start: number; end: number; gone: number }[]
const known = new WeakMap<ts.SourceFile, Bodies>()

function bodies(f: ts.SourceFile): Bodies {
  let out = known.get(f)
  if (out) return out
  known.set(f, out = [])
  // In JavaScript `this.x = …` in a method is a declaration, and a constructor can give a field its type in TypeScript too.
  if (f.flags & ts.NodeFlags.JavaScriptFile) return out
  let gone = 0
  const go = (n: ts.Node): void => {
    const b = (ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n) || ts.isFunctionExpression(n) || ts.isArrowFunction(n) || ts.isGetAccessor(n)) && n.type && n.body && ts.isBlock(n.body) ? n.body : ts.isSetAccessor(n) ? n.body : undefined
    if (!b) { ts.forEachChild(n, go); return }
    ts.forEachChild(n, c => { if (c !== b) go(c) })
    const start = b.getStart(f) + 1, end = b.end - 1
    if (end <= start) return
    out!.push({ start, end, gone }); gone += end - start
  }
  go(f)
  return out
}

/** The text without these bodies. Of a body only counts whether it asks for `arguments`, since a call then hands over more. */
export function shape(f: ts.SourceFile): string {
  let out = "", i = 0
  for (const b of bodies(f)) { out += f.text.slice(i, b.start); if (/\barguments\b/.test(f.text.slice(b.start, b.end))) out += "arguments"; i = b.end }
  return out + f.text.slice(i)
}

/** A place of a file for a name that other files write too: where it stands in the text without the bodies, and then where in its body. So as long as the shape is the same,
 * each thing that another file can mean has the same name. */
export function spot(f: ts.SourceFile, n: ts.Node): string {
  const at = n.getStart(f), all = bodies(f)
  let a = 0, b = all.length
  while (a < b) { const m = (a + b) >> 1; if (all[m]!.start <= at) a = m + 1; else b = m }
  const x = all[a - 1]
  return !x ? `${at}` : at < x.end ? `${x.start - x.gone}:${at - x.start + 1}` : `${at - x.gone - (x.end - x.start)}`
}

/** The names that the file takes a part of or makes an object with: `F.x`, `new F`, `a.F.prototype`. */
export function objects(f: ts.SourceFile): Set<string> {
  let out = made.get(f)
  if (out) return out
  made.set(f, out = new Set())
  const put = (e: ts.Node): void => { while (ts.isParenthesizedExpression(e) || ts.isAsExpression(e) || ts.isNonNullExpression(e)) e = e.expression; if (ts.isIdentifier(e)) out!.add(e.text); else if (ts.isPropertyAccessExpression(e)) out!.add(e.name.text); else if (ts.isElementAccessExpression(e) && ts.isStringLiteralLike(e.argumentExpression)) out!.add(e.argumentExpression.text) }
  const go = (n: ts.Node): void => {
    if (ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n) || ts.isNewExpression(n)) put(n.expression)
    // `Object.assign(F, x)` and `defineProperty(F, …)` give it parts too.
    if (ts.isCallExpression(n) && n.arguments[0] && /^(assign|define\w+|set\w*Of)$/.test(ts.isPropertyAccessExpression(n.expression) ? n.expression.name.text : "")) put(n.arguments[0])
    ts.forEachChild(n, go)
  }
  go(f)
  return out
}
const made = new WeakMap<ts.SourceFile, Set<string>>()
