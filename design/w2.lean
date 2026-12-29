module
meta import Cli.Found
open Cli
/-! W2: a line with a key of another kind. It was read as one kind and the rest was lost. It is an error now. -/
meta def r (line : String) := match Found.parse "go" ["uses"] ("{\"unit\":\"u\",\"rel\":\"uses\",\"read\":true}\n" ++ line) with
  | .ok f => s!"ok: {f.names.length} names, {f.links.length} links, {f.holes.length} holes" | .error e => s!"error: {e}"
#eval r "{\"unit\":\"u\",\"rel\":\"uses\",\"name\":\"a\",\"hole\":\"why\"}"
#eval r "{\"unit\":\"u\",\"rel\":\"uses\",\"read\":true,\"from\":\"a\",\"to\":\"b\"}"
#eval r "{\"unit\":\"u\",\"rel\":\"uses\",\"from\":\"a\",\"to\":\"b\",\"at\":\"x:1\"}"
