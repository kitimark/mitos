// Each router and each client with its forms. It prints which handler a request comes to. `web.py` asks the rows for the same.
import axios from "axios"
import express, { Router, type NextFunction, type Request as Asked, type Response as Answer } from "express"
import fastify from "fastify"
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
}
await main()
