export class C { get() { return 1; } set() { return 2; } }
export function f(x: any) { return x["get or set"](); }
export function g(y: any, k: "get" | "set") { return y[k](); }
