// Rewrites the TypeScript of a project, so that each function writes down who called it. `mitos-coverage ran` runs this on a copy.
//
//   node ran.mjs <folder of the built reader> <project> <folder>...
//
// Only functions in one of the folders get a name, and none of a test does. `.ran/functions` has a line for each: whether it has a name of its own, its place, and the names that
// the reader gives it. While the project runs, `.ran/calls.*` gets a line for each new pair of a caller and what it called, as numbers of these lines.
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import { createRequire } from "node:module";
import path from "node:path";

const [app, project, ...folders] = process.argv.slice(2);
const root = fs.realpathSync(project);
const ts = createRequire(app + "/main.ts")("typescript");
// The names have to be the ones of the reader. Nothing else here is shared with it.
const { Project } = await import(app + "/project.ts");
const project_ = new Project(root);

const out = path.join(root, ".ran");
fs.mkdirSync(out);

// `cur` is the function that runs now, or nothing if that is not known. A frame has its function `i`, who called it, and whether it goes on after an `await`,
// where the one that called it does not wait for it any more.
const recorder = `;(globalThis as any).__ran ??= (() => {
  const node = (n: string) => (process as any).getBuiltinModule(n);
  const file = ${JSON.stringify(path.join(out, "calls"))} + "." + process.pid + "." + node("worker_threads").threadId;
  const seen = new Set<string>();
  let cur: any = null;
  const write = (from: any, to: number) => {
    const pair = from && from.i && to ? from.i + " " + to : "";
    if (pair && !seen.has(pair)) { seen.add(pair); node("fs").appendFileSync(file, pair + "\\n"); }
  };
  const enter = (i: number) => { write(cur, i); return cur = { i, by: cur, later: false }; };
  const leave = (k: any) => { cur = k.later ? null : k.by; };
  return {
    enter, leave,
    // A value that is made before the body runs, such as the default of a parameter.
    early(i: number, make: () => any) { const k = enter(i); try { return make(); } finally { leave(k); } },
    // The function waits, and its caller goes on. \`back\` is where it runs again.
    wait(k: any, v: any) { leave(k); return v; },
    back(k: any, v: any) { k.later = true; cur = k; return v; },
    // A generator runs again because somebody asked it for the next value, so that one calls it.
    asked(k: any, v: any) { write(cur, k.i); k.by = cur; k.later = false; cur = k; return v; },
    unknown() { cur = null; },
  };
})();`.replace(/\n\s*(\/\/[^\n]*)?/g, " ");

const files = execFileSync("git", ["-C", root, "ls-files", "-co", "--exclude-standard"], { encoding: "utf8" }).split("\n")
  .filter((f) => /\.[cm]?tsx?$/.test(f) && !/\.d\.[cm]?ts$/.test(f));
/** The names of a function or a class at this place, its own one first, and whether it has one that a person types. */
function namesOf(file, start) {
  if (!project_.files.has.has(file)) return undefined;
  project_.open(project_.files.confOf(file), [file]);
  const sf = project_.sourceOf(file), all = project_.namesOf(sf);
  const find = (n) => ((ts.isFunctionLike(n) || ts.isClassLike(n)) && n.getStart(sf) === start && all.at(n) ? n : ts.forEachChild(n, (c) => (c.pos <= start && start < c.end ? find(c) : undefined)));
  const n = find(sf), own = n && all.at(n);
  if (!own) return undefined;
  let up = n;
  while (up && (!all.at(up) || all.at(up).kind === "inner")) up = up.parent;
  return { named: own.kind !== "inner", names: [...new Set([own.shown, all.at(up ?? sf).shown])] };
}

const functions = [];
const isAsync = (n) => n.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) ?? false;
const isFunction = (e) => ts.isArrowFunction(e) || ts.isFunctionExpression(e) || ts.isClassExpression(e);

function rewrite(file) {
  const text = fs.readFileSync(path.join(root, file), "utf8");
  const sf = ts.createSourceFile(path.join(root, file), text, ts.ScriptTarget.Latest, true, file.endsWith("x") ? ts.ScriptKind.TSX : ts.ScriptKind.TS);
  const mine = folders.some((f) => f === "." || file.startsWith(f + "/")) && !/(^|\/)(__tests__|tests?)\/|[.-](test|spec)\.[cm]?tsx?$/.test(file);
  // What is put before a thing at one place: the outer one first. What is put behind: the inner one first, and all of it before what starts there.
  const edits = [];
  let depth = 0;
  const before = (at, s, more = 0) => edits.push([at, 1, depth + more, s]);
  const behind = (at, s, more = 0) => edits.push([at, 0, -(depth + more), s]);
  const around = (n, a, b, more = 0) => { before(n.getStart(sf), a, more); behind(n.end, b, more); };

  const numbers = new Map();
  // A constructor is its class, as for the reader.
  const number = (n) => {
    const c = ts.isConstructorDeclaration(n) ? n.parent : n;
    if (!mine) return 0;
    if (!numbers.has(c)) {
      const line = sf.getLineAndCharacterOfPosition(c.getStart(sf)).line + 1;
      const own = namesOf(file, c.getStart(sf));
      functions.push([own?.named ? "named" : "inner", `${file}:${line}`, ...(own?.names ?? [])].join("\t"));
      numbers.set(c, functions.length);
    }
    return numbers.get(c);
  };
  const early = (e, i) => { if (!isFunction(e)) around(e, `__ran.early(${i},()=>(`, "))", 0.5); };

  // `fn` is the function that the code at `n` runs in, and `i` the one that a default value belongs to.
  const visit = (n, fn, i) => {
    depth++;
    walk(n, fn, i);
    depth--;
  };
  const walk = (n, fn, i) => {
    if (ts.isFunctionLike(n) && n.body) {
      const own = number(n);
      const k = "$k" + n.pos;
      const inner = { k, async: isAsync(n), generator: n.asteriskToken !== undefined };
      if (ts.isBlock(n.body)) {
        // A directive such as "use strict" has to stay in front.
        const first = n.body.statements.find((s) => !(ts.isExpressionStatement(s) && ts.isStringLiteral(s.expression)));
        const open = `;const ${k}=__ran.enter(${own});try{`;
        if (first) before(first.getStart(sf), open, -0.5);
        behind(n.body.end - 1, first ? `\n}finally{__ran.leave(${k})}` : `${open}}finally{__ran.leave(${k})}`);
      } else around(n.body, `{const ${k}=__ran.enter(${own});try{return (`, `)}finally{__ran.leave(${k})}}`);
      ts.forEachChild(n, (c) => visit(c, c === n.body ? inner : undefined, c === n.body ? 0 : own));
      return;
    }
    if ((ts.isParameter(n) || ts.isBindingElement(n)) && n.initializer && i) early(n.initializer, i);
    if (ts.isPropertyDeclaration(n) && n.initializer) {
      early(n.initializer, number(n.parent));
      ts.forEachChild(n, (c) => visit(c, undefined, 0));
      return;
    }
    if (fn && ts.isAwaitExpression(n)) {
      around(n, `__ran.back(${fn.k},`, ")");
      around(n.expression, `__ran.wait(${fn.k},`, ")", 0.5);
    }
    if (fn && ts.isYieldExpression(n)) {
      // Who asks a generator that waits, or one behind \`yield*\`, is not known.
      if (fn.async || n.asteriskToken) around(n, `(__ran.unknown(),__ran.back(${fn.k},`, "))");
      else if (n.expression) {
        around(n, `__ran.asked(${fn.k},`, ")");
        around(n.expression, `__ran.wait(${fn.k},`, ")", 0.5);
      } else around(n, `__ran.asked(${fn.k},`, ` __ran.wait(${fn.k},undefined))`);
    }
    // An `await` that throws does not come back to its own place.
    if (fn?.async && ts.isCatchClause(n)) before(n.block.getStart(sf) + 1, `__ran.back(${fn.k});`);
    if (fn?.async && ts.isTryStatement(n) && n.finallyBlock) before(n.finallyBlock.getStart(sf) + 1, `__ran.back(${fn.k});`);
    if (fn && ts.isForOfStatement(n) && n.awaitModifier) {
      let whole = n;
      while (ts.isLabeledStatement(whole.parent)) whole = whole.parent;
      around(whole, "{__ran.unknown();", `__ran.back(${fn.k})}`, whole === n ? 0 : -0.5);
    }
    ts.forEachChild(n, (c) => visit(c, fn, i));
  };
  visit(sf, undefined, 0);
  if (edits.length === 0) return;
  edits.sort((a, b) => a[0] - b[0] || a[1] - b[1] || a[2] - b[2]);
  const bang = /^#!.*\n/.exec(text)?.[0] ?? "";
  let made = "";
  let last = bang.length;
  for (const [at, , , s] of edits) {
    made += text.slice(last, at) + s;
    last = at;
  }
  fs.writeFileSync(path.join(root, file), bang + "declare const __ran: any;" + recorder + made + text.slice(last));
}

for (const f of files) rewrite(f);
fs.writeFileSync(path.join(out, "functions"), functions.map((l) => l + "\n").join(""));
