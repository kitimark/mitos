// Compares `readers/ts/route.ts` with the parser of addresses that Node has. An address is put together by chance from pieces, and some are not known. If `route` names an
// operation, then each text that can stand for such a piece has to give a path that the operation fits. `node route.ts <seed> <how many>` prints the wrong ones, and then the numbers.
import { based, here, route, slash, type Piece } from "../../readers/ts/route.ts";

let state = Number(process.argv[2] ?? 1);
const next = (n: number): number => { state = (Math.imul(state, 1103515245) + 12345) & 0x7fffffff; return (state >> 8) % n; };
const pick = <T>(xs: readonly T[]): T => xs[next(xs.length)]!;

const texts = ["/", "/", "/", "/", "a", "users", "v", "7", "/api", "/api/v1", "/x/", "?q=1", "#top", "..", ".", "/../", "/./", "//", "http://h.x", "https://h.x:80/", "http://", "ws://h.x/", "data:a/b", "/{id}", "/*", " ", "\\", "é", slash];
/** What can stand for a value that has no `/` in it, and for one at the start, which can be a host or a path. */
const parts = ["x", "7", "a-b", "%2F", "true"];
const starts = ["", "/", "/p", "/p/q", "p", "../", "x/y/", "http://h.y", "http://h.y/p", "http://h.y/", "//h.y"];

/** Whether all that stands before a piece is a host at most. */
const isStart = (before: string): boolean => /^(([a-z]+:)?\/\/[^/?#]*)?$/i.test(before.includes(slash) ? "/" : before);

function address(pieces: readonly Piece[]): string {
  let out = "";
  let known = 0;
  for (const p of pieces) {
    // A base address that ends with `/` gives `//users` with the text after it. Nobody means that, and `route` does not count on it.
    if (typeof p === "string" && p.startsWith("/") && /[^/:]\/$|^\/$/.test(out) && known === 0) out = out.slice(0, -1);
    if (typeof p === "string" && p !== "") known++;
    out += typeof p === "string" ? p : p.unknown === "part" || !isStart(out) ? pick(parts) : out === "" ? pick(starts) : pick(["h.y", "h.y:80", "h.y/p"]);
  }
  return out.replace(new RegExp(`/*${slash}[/${slash}]*`, "g"), "/");
}

/** `/{prefix}/users/{}` as an expression. */
const fits = (path: string): RegExp => new RegExp("^" + path.split("/").slice(1).map((p) => (p === "{prefix}" ? "(/[^/]+)*" : p === "{}" ? "/[^/]+" : p === "" ? "/" : "/" + p.replace(/[.*+?^${}()|[\]\\]/g, "\\$&"))).join("") + "$");

/** A part as the operation has it: decoded, except where the text would then not be one part. */
function plain(part: string): string {
  const text = decodeURIComponent(part);
  return /[/{}*?#\s\\]/.test(text) ? part : text;
}

let named = 0, holes = 0, wrong = 0;
const count = Number(process.argv[3] ?? 20000);
for (let i = 0; i < count; i++) {
  const pieces = Array.from({ length: 1 + next(6) }, (): Piece => (next(4) === 0 ? { unknown: pick(["part", "any"] as const) } : pick(texts)));
  const r = route(pieces);
  if (!r) continue;
  if ("hole" in r) { holes++; continue; }
  named++;
  for (let k = 0; k < 6; k++) {
    const text = address(pieces);
    let url: URL;
    try { url = new URL(text, "http://page.z/dir/below/page"); } catch { continue; }
    const path = url.pathname.split("/").map(plain).join("/");
    if (fits(r.path).test(path)) continue;
    wrong++;
    console.log(JSON.stringify({ pieces, route: r.path, text, path }));
    break;
  }
}

const same = (got: unknown, want: unknown): void => { if (JSON.stringify(got) !== JSON.stringify(want)) { wrong++; console.log(JSON.stringify({ got, want })); } };
const any: Piece = { unknown: "any" };
const part: Piece = { unknown: "part" };
same(route([any, "/api/v1/rules?type=", any]), { path: "/{prefix}/api/v1/rules" });
same(route(["/users/", any, "/orders/"]), { path: "/users/{}/orders/" });
same(route(["/users/a%3Ab/c%20d/%2F"]), { path: "/users/a:b/{}/{}" });
same(route(["/v", part, "/a"]), { path: "/{}/a" });
same(route(["/v", any, "/a"]), { hole: "a part of its path is only partly known" });
same(route([any, "users"]), { hole: "no part of its path is known" });
same(route([any, "users/a"]), { path: "/{prefix}/a" });
same(route(["https://h.x"]), { hole: "no part of its path is known" });
same(route(["https://h.x/users/", any]), { path: "/{prefix}/users/{}" });
same(route(["http://", here, "/users"]), { path: "/users" });
same(route(["ws://", here, ":80/users"]), { path: "/users" });
same(route(["mailto:a@b.c"]), undefined);
same(route(based(["/api/"], ["/users"])), { path: "/api/users" });
same(route(based(["http://h.x/api"], ["users/", part])), { path: "/{prefix}/api/users/{}" });
same(route(based(["/api"], ["https://h.y/users"])), { path: "/{prefix}/users" });
same(route(based([any], ["/users"])), { path: "/{prefix}/users" });
console.log(`named ${named}, holes ${holes}, wrong ${wrong}`);
process.exit(wrong ? 1 : 0);
