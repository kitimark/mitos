module

public import Cli.Unread
import all Cli.Assemble
import all Cli.Routes
meta import Cli.Unread

public section

/-!
# Clients of HTTP in files that no reader reads

A script in Python or a page in HTML can call no function of Go, but it can send a request to one. So who asks what sends `GET /api/rules` gets each such file as a place where a
client can be missing. An answer about the calls alone does not depend on them.
-/

namespace Cli
open Mitos Std

/-- One of these in a text says that it sends a request or leads a browser to one. -/
def asking : List String := ["http", "curl", "wget", "fetch", "axios", "ajax", "requests", "urllib", "XMLHttpRequest", "href", "action"]

private def ends (c : Char) : Bool := c.isWhitespace || "/\"'`?&#<>(){}[],;=\\$|".contains c

/-- What stands after each of these signs, up to the next sign that ends a part of a path. -/
def standsAfter (sign : Char → Bool) (text : String) : HashSet String :=
  -- With the new line nothing stands at the start, where no sign is.
  (("\n" ++ text).split sign).fold (init := ∅) fun s (part : String.Slice) => let w := part.takeWhile (!ends ·); if w.isEmpty then s else s.insert w.copy

/-- What a text can ask for: whether it has one of `asking`, and each word that stands where a path is written, after a `/`, or after a quote if it has one of these. In prose a word
says nothing. A text can have 17 MB and a project a thousand operations, so it is looked through once. -/
structure Client where
  asks : Bool
  words : HashSet String

def Client.of (text : String) : Client :=
  let asks := asking.any fun w => text.contains w
  { asks, words := standsAfter (fun c => c == '/' || asks && "\"'`}".contains c) text }

/-- Whether it can be a client of an operation with this word, the last part of the path that is written. An operation can be without one, such as `GET /{**}`. -/
def Client.can (c : Client) (word : String) : Bool := if word == "" then c.asks else c.words.contains word

/-- For each file with its text, and why nobody read it: the operations that it can ask for. -/
def strays (ops : List Name) (files : List (String × String × String)) : List Hole :=
  -- The files do not depend on each other, so they are looked through side by side.
  (files.map fun (f, why, text) => (f, why, Task.spawn fun _ => Client.of text)).flatMap fun (f, why, c) =>
    (ops.filter (c.get.can <| word ·)).map fun op =>
      let why := if word op == "" then s!"{f} can send an HTTP request, and no reader says anything of it: {why}" else wordText (word op) f why
      { rel := "sends", src := .name f, dst := .name op, why }

/-- **Each file that can ask for the operation is a hole at it.** -/
theorem strays_all {ops : List Name} {files : List (String × String × String)} {op : Name} {f why text : String} (ho : op ∈ ops) (hf : (f, why, text) ∈ files)
    (h : (Client.of text).can (word op) = true) : ∃ o ∈ strays ops files, o.rel = "sends" ∧ o.src = .name f ∧ o.dst = .name op :=
  ⟨_, List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨_, hf, rfl⟩, List.mem_map.2 ⟨op, List.mem_filter.2 ⟨ho, h⟩, rfl⟩⟩, rfl, rfl, rfl⟩

/-- The same facts, and more that is not known over HTTP. -/
def Wired.astray (w : Wired) (holes : List Hole) : Wired :=
  if holes.isEmpty then w else
    { w with graph := w.graph.more { unit := "files that no reader reads", holes } rfl, still := some (w.still.getD w.graph), openWire := holes ++ w.openWire }

/-- **An answer without HTTP does not depend on these files.** -/
theorem astray_butHttp {w : Wired} {holes : List Hole} : (w.astray holes).butHttp.graph = w.butHttp.graph := by
  unfold Wired.astray Wired.butHttp
  cases h : w.still <;> by_cases e : holes.isEmpty = true <;> simp [h, e]

/-- The operations of HTTP that somebody names. -/
def Wired.httpNames (w : Wired) : List Name := unique ((w.spots.filter (overHttp ·.2)).map (·.2))

#guard let ask (op text : String) := (Client.of text).can (word op)
  ask "GET /api/rules" "requests.get(base + \"rules\")" && ask "GET /api/rules/{}" "api.get(f'/api/rules/{x}')" && ask "GET /a/web-app" "curl localhost/a/web-app" &&
  !ask "GET /api/rules" "rules = load()" && !ask "GET /api/rules" "see https://x.dev for the rules" && !ask "GET /api/rules" "curl localhost/status" && ask "GET /{**}" "<a href=\"/x\">" && !ask "GET /{**}" "print(1)"

end Cli
