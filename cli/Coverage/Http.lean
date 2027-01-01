module

public import Cli.Case.Text

public section

/-!
# What each case in `http/` gets

A case has a server in Go and a page in `web/page.ts`, which calls `start`. The server really runs, and what it prints decides which handler the request came to.
-/

namespace Coverage
open Cli.Case (File)

/-- `serve` listens on a free port of this machine, and prints the address. -/
def httpFiles : List File := [⟨"serve.go", ["package main", "", "import (", "\t\"fmt\"", "\t\"net\"", "\t\"net/http\"", ")", "",
  "func serve(h http.Handler) {", "\tl, _ := net.Listen(\"tcp\", \"127.0.0.1:0\")", "\tfmt.Println(\"http://\" + l.Addr().String())", "\thttp.Serve(l, h)", "}"]⟩]

end Coverage
