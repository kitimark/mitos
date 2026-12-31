// Runs the pages of a folder in Node against a server that writes down each request: `node run.ts <folder>`. It prints `k3 GET /k3/a` for each.
import fs from "node:fs";
import http from "node:http";
import path from "node:path";
import { createRequire } from "node:module";
import { pathToFileURL } from "node:url";

const folder = path.resolve(process.argv[2]!);
const seen = new Set<string>();
let now = "";
const server = http.createServer((q, a) => {
  const at = (q.url ?? "/").split("?")[0]!;
  seen.add(`${now} ${q.method} ${at.split("/").map((p) => { const plain = decodeURIComponent(p); return plain.includes("/") ? "{}" : plain; }).join("/")}`);
  a.end("{}");
});
await new Promise<void>((go) => server.listen(0, "127.0.0.1", go));
const root = `http://127.0.0.1:${(server.address() as { port: number }).port}`;
/** A page has the server as its own host. Another host is this server too, so that its path is seen. */
const home = (u: string): string => { const x = new URL(u, root); return root + x.pathname + x.search; };

const real = globalThis.fetch;
const NodeRequest = globalThis.Request;
globalThis.Request = class extends NodeRequest { constructor(u: RequestInfo | URL, o?: RequestInit) { super(u instanceof NodeRequest ? u : home(String(u)), o); } } as typeof Request;
globalThis.fetch = (u, o) => real(u instanceof NodeRequest ? u : home(String(u)), o);

const load = createRequire(folder + "/package.json");
const axios = (await import(pathToFileURL(load.resolve("axios").replace(/dist\/node\/axios\.cjs$/, "index.js")).href)).default;
axios.defaults.adapter = async (c: { method?: string }) => { const r = await real(home(axios.getUri(c)), { method: c.method?.toUpperCase() ?? "GET" }); return { data: await r.text(), status: 200, statusText: "OK", headers: {}, config: c }; };
const agent = load("superagent");
const { end } = agent.Request.prototype;
agent.Request.prototype.end = function (this: { url: string }, f: unknown) { this.url = home(this.url); return end.call(this, f); };

for (const f of fs.readdirSync(folder + "/src").filter((x) => /^k\d+\.ts$/.test(x))) {
  now = path.basename(f, ".ts");
  const { page } = await import(pathToFileURL(`${folder}/src/${f}`).href);
  for (const on of [true, false]) try { await page(on); } catch (e) { console.error(`${now}: ${e}`); }
}
console.log([...seen].sort().join("\n"));
server.close();
process.exit(0);
