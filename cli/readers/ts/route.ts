// The name of an HTTP operation, from what is known of the address. `../README.md` says what the names mean. This file needs nothing of TypeScript or of
// the program, so `CliTest/testdata/route.ts` can compare it with the parser of addresses that Node has.

/** A text that is known, or one that is not: `part` has no `/`, `?` or `#` in it and is not empty, and `any` can be everything. */
export type Piece = string | { unknown: "part" | "any" };

/** `path` is the path of the operation. `hole` says why it is not known. Neither: this address is not asked over HTTP. */
export type Route = { path: string } | { hole: string } | undefined;

/** One `/`, also if the texts on both sides bring one. So `path.join` puts them together, and axios. */
export const slash = "\u0004";
/** The text without this mark. */
export const joined = (text: string): string => text.replace(/\/*\u0004[/\u0004]*/g, "/");

/** The host that the page itself is from, as `location.host` gives it. */
export const here = "\u0005";

/** What stands for a piece while the text is taken apart. No address has these characters. */
const part = "\u0001";
const any = "\u0002";

/** The path, or why it is not known. */
export function route(pieces: readonly Piece[]): Route {
  let text = pieces.map((p) => (typeof p === "string" ? p.replace(/[\u0001\u0002]/g, "\u0003") : p.unknown === "part" ? part : any)).join("");
  text = joined(text.trim());
  const end = text.search(/[?#]/);
  if (end >= 0) text = text.slice(0, end);
  if (/[{}*\s\\\u0003]/.test(text)) return { hole: "its path has a sign that no address has" };
  // Only an address with a scheme or with `//` has a host. An unknown text in a host can end it and begin the path.
  let open = false;
  const scheme = /^([a-zA-Z][\w+.-]*):/.exec(text)?.[1]?.toLowerCase();
  if (scheme !== undefined && !/^(https?|wss?)$/.test(scheme)) return undefined;
  const host = scheme !== undefined ? /^[^:]*:\/\/[^/]+/.exec(text) : /^(?:[\u0001\u0002]:)?\/\/[^/]+/.exec(text);
  if (scheme !== undefined && !host) return { hole: "its address has a scheme and no host" };
  if (host) {
    // `"/" + "/users"` is an address of the host `users`, which nobody means.
    if (scheme === undefined && host[0].startsWith("//") && !/[.:\u0001\u0002\u0005]|^\/\/localhost$/.test(host[0])) return { hole: "its path starts with two /" };
    // Any other host can be a server of somebody else, so nothing says that the path begins at the root of ours.
    open = !/\/\/\u0005(:\d*)?$/.test(host[0]);
    text = text.slice(host[0].length) || "/";
  } else if (!text.startsWith("/")) {
    if (/^[^/]*:/.test(text)) return { hole: "its scheme is only partly known" };
    // The folder of the page comes first, or what is not known.
    open = true;
    if (text.startsWith(any)) {
      // What is glued to it, as in `base + "users"`, can be the end of a host, so the prefix has that too.
      const slash = text.indexOf("/");
      text = slash < 0 ? "" : text.slice(slash);
    } else text = "/" + text;
  }
  const out: string[] = [];
  const parts = text.split("/").slice(1);
  // A `/` at the end is kept, since a server can tell the two apart. `.` and `..` at the end leave one too.
  const isFolder = parts.length > 0 && /^(\.|%2e){0,2}$/i.test(parts.at(-1)!);
  if (parts.at(-1) === "") parts.pop();
  for (const p of parts) {
    if (p === "") return { hole: "its path has two / in a row" };
    if (/^(\.|%2e)$/i.test(p)) continue;
    if (/^(\.|%2e){2}$/i.test(p)) {
      if (!out.pop() && !open) return { hole: "its path goes above the root" };
      continue;
    }
    if (p !== any && p.includes(any)) return { hole: "a part of its path is only partly known" };
    if (p === any || p.includes(part)) { out.push("{}"); continue; }
    let plain: string;
    try { plain = decodeURIComponent(p); } catch { return { hole: "its path has a sign that no address has" }; }
    // The name has each part as a server reads it. A sign that a name cannot have makes it a part that is not known.
    out.push(/[/{}*?#\s\\\u0000-\u001f]/.test(plain) ? "{}" : plain);
  }
  if (out.length && !out.some((p) => p !== "{}")) return { hole: "no part of its path is known" };
  if (open && !out.length) return { hole: "no part of its path is known" };
  return { path: "/" + (open ? ["{prefix}", ...out] : out).join("/") + (isFolder && (open || out.length) ? "/" : "") };
}

/** The address that a client with a base address asks for, as axios puts the two together. */
export function based(base: readonly Piece[], url: readonly Piece[]): Piece[] {
  const [first] = url;
  if (!base.length || (typeof first === "string" && /^([a-z][a-z\d+.-]*:)?\/\//i.test(first))) return [...url];
  if (!url.length || first === "") return [...base];
  // It can have a host of its own.
  if (typeof first === "object" && first.unknown === "any") return [...url];
  return [...base, slash, ...url];
}
