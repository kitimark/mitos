// Each router and each client with its forms. It prints which handler a request comes to. `web.py` asks the rows for the same.
import axios from "axios"
import express, { Router, type NextFunction, type Request as Asked, type Response as Answer } from "express"
import fastify from "fastify"
import { Hono, type Context, type Next } from "hono"
import { createMiddleware } from "hono/factory"
import { createServer, type Server } from "node:http"
import type { AddressInfo } from "node:net"

let ran: string[] = []
function exA(_q: Asked, r: Answer) { ran.push("exA"); r.end() }
function exB(_q: Asked, r: Answer) { ran.push("exB"); r.end() }
function exC(_q: Asked, r: Answer) { ran.push("exC"); r.end() }
function exD(_q: Asked, r: Answer) { ran.push("exD"); r.end() }
function exE(_q: Asked, r: Answer) { ran.push("exE"); r.end() }
function exAround(_q: Asked, _r: Answer, next: NextFunction) { ran.push("exAround"); next() }
function faA() { ran.push("faA"); return "" }
function faB() { ran.push("faB"); return "" }
function faC() { ran.push("faC"); return "" }

function hoA(c: Context) { ran.push("hoA"); return c.text("") }
function hoB(c: Context) { ran.push("hoB"); return c.text("") }
function hoC(c: Context) { ran.push("hoC"); return c.text("") }
function hoD(c: Context) { ran.push("hoD"); return c.text("") }
function hoE(c: Context) { ran.push("hoE"); return c.text("") }
function hoF(c: Context) { ran.push("hoF"); return c.text("") }
function hoG(c: Context) { ran.push("hoG"); return c.text("") }
function hoH(c: Context) { ran.push("hoH"); return c.text("") }
function hoI(c: Context) { ran.push("hoI"); return c.text("") }
function hoJ(c: Context) { ran.push("hoJ"); return c.text("") }
function hoK() { ran.push("hoK"); return new Response("") }
function hoL(c: Context) { ran.push("hoL"); return c.text("") }
function hoNone(c: Context) { ran.push("hoNone"); return c.text("", 404) }
function hoFails(_e: Error, c: Context) { ran.push("hoFails"); return c.text("", 500) }
async function hoAround(_c: Context, next: Next) { ran.push("hoAround"); await next() }
async function hoOne(_c: Context, next: Next) { ran.push("hoOne"); await next() }

function hono() {
  const app = new Hono()
  app.use(hoAround)
  app.get("/ho/a/:id", createMiddleware(hoOne), hoA).post(hoB)
  const sub = new Hono()
  sub.get("/", hoC).get("/x", (c) => hoD(c))
  app.route("/ho/sub", sub)
  // Based, based again, and below another path.
  const based = new Hono().basePath("/v1")
  based.get("/e", hoE)
  based.basePath("/in").get("/f", hoF)
  app.route("/ho/api", based)
  app.on(["PUT", "DELETE"], ["/ho/m1", "/ho/m2"], hoG)
  app.all("/ho/any/*", hoH)
  app.get("/ho/num/:n{[0-9]+}/:more?", hoI)
  app.get("/ho/*/mid", hoJ)
  app.mount("/ho/mounted", hoK)
  // It answers by itself, and there is no route.
  app.use("/ho/only/*", hoL)
  app.get("/ho/fails", () => { throw new Error("no") })
  app.notFound(hoNone).onError(hoFails)
  return app
}
function app() {
  const app = express()
  app.use(exAround)
  app.get("/ex/a/:id", exA)
  const sub = Router()
  sub.post("/b", exB)
  app.use("/ex/sub", sub)
  app.route("/ex/c").put(exC)
  app.all("/ex/d", exD)
  const one = Router()
  one.get("/ex/e", exE)
  app.use(one)
  return app
}
function fast() {
  const f = fastify()
  f.get("/fa/a/:id", faA)
  f.route({ method: "POST", url: "/fa/b", handler: faB })
  f.register(async (g) => { g.delete("/c", faC) }, { prefix: "/fa/g" })
  return f
}

// Who sends. Each one is asked for the route that it comes to.
let base = ""
async function sendFetch() { await fetch(base + "/ex/a/7") }
async function sendFetchPost() { await fetch(`${base}/ex/sub/b`, { method: "POST" }) }
async function sendRequest() { await fetch(new Request(new URL("/ex/c", base), { method: "PUT" })) }
async function sendAxios() { await axios.create({ baseURL: base }).get("/ex/e") }
async function sendAxiosConfig() { await axios({ url: base + "/ex/sub/b", method: "post" }) }
async function sendHref() { const u = new URL(base); u.href = base + "/ex/a/7"; u.search = "?a"; await fetch(u.href) }
// Which path that is, nobody follows. So this one is open.
async function sendPathname() { const u = new URL(base); u.pathname = "/ex/e"; await fetch(u) }

const at = (s: Server) => `http://127.0.0.1:${(s.address() as AddressInfo).port}`
async function ask(base: string, all: string) {
  for (const a of all.split(",")) {
    const [method, path] = a.split(" ")
    ran = []
    await fetch(base + path, { method })
    console.log(`${a}\t${ran.join(" ")}`)
  }
}
async function main() {
  const s = createServer(app()).listen(0)
  await new Promise((done) => s.once("listening", done))
  await ask(at(s), "GET /ex/a/7,POST /ex/sub/b,PUT /ex/c,PATCH /ex/d,GET /ex/e")
  base = at(s)
  for (const [n, f] of Object.entries({ sendFetch, sendFetchPost, sendRequest, sendAxios, sendAxiosConfig, sendHref, sendPathname })) { ran = []; await f(); console.log(`${n}\t${ran.join(" ")}`) }
  s.close(); s.closeAllConnections()
  const f = fast()
  await f.listen({ port: 0 })
  await ask(at(f.server), "GET /fa/a/7,POST /fa/b,DELETE /fa/g/c")
  await f.close()
  const h = hono()
  for (const a of ["GET /ho/a/7", "POST /ho/a/7", "GET /ho/sub", "GET /ho/sub/x", "GET /ho/api/v1/e", "GET /ho/api/v1/in/f", "PUT /ho/m1", "DELETE /ho/m2", "PATCH /ho/any", "GET /ho/any/a/b", "GET /ho/num/3",
    "GET /ho/num/3/x", "GET /ho/q/mid", "GET /ho/mounted/z", "GET /ho/only/z", "GET /ho/fails"]) {
    const [method, path] = a.split(" ")
    ran = []
    await h.fetch(new Request("http://x" + path, { method }))
    console.log(`${a}\t${ran.join(" ")}`)
  }
}
await main()
