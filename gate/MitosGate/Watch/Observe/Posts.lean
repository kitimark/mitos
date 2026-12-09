module

public import Lean.Data.Json
public import MitosGate.Base.Text
public import MitosGate.Watch.Voice

@[expose] public section

namespace MitosGate.Watch

open Lean (Json)
open Land (Pr)

inductive Author
  | own
  | outside
  deriving DecidableEq, Repr

def Author.of (owner : String) (login : Option String) : Author :=
  if login = some owner then .own else .outside

structure ClosedPull where
  number : Pr
  author : Author
  merged : Bool
  closedAt : Epoch
  deriving DecidableEq, Repr

inductive ItemKind
  | post (place : Place)
  | close
  | openPull
  deriving DecidableEq, Repr

structure Refused where
  kind : ItemKind
  id : Nat
  thread : Option Pr
  why : Excerpt
  deriving DecidableEq

structure Reading (α : Type) where
  items : List α
  refused : List Refused

inductive Item (α : Type)
  | read (a : α)
  | skipped
  | refused (r : Refused)
  | refusesAnswer (why : String)

inductive Posted
  | post (p : Said)
  | draft

namespace Field

def get (k : String) (j : Json) : Except String Json :=
  match j.getObjVal? k with
  | .ok v => .ok v
  | .error _ => .error s!".{k}: missing"

def str (k : String) (j : Json) : Except String String := do
  match (← get k j).getStr? with
  | .ok s => return s
  | .error _ => throw s!".{k}: expected a string"

def nat (k : String) (j : Json) : Except String Nat := do
  match (← get k j).getNat? with
  | .ok n => return n
  | .error _ => throw s!".{k}: expected a natural number"

def text (k : String) (j : Json) : Except String String := do
  match ← get k j with
  | .null => return ""
  | .str s => return s
  | _ => throw s!".{k}: expected a string or null"

def time (k : String) (j : Json) : Except String Epoch := do
  match ofIso? (← str k j) with
  | some t => return t
  | none => throw s!".{k}: expected YYYY-MM-DDTHH:MM:SSZ"

def login (j : Json) : Except String (Option String) := do
  match ← get "user" j with
  | .null => return none
  | u => some <$> (str "login" u).mapError (".user" ++ ·)

def thread (k : String) (j : Json) : Except String Pr := do
  match ((← str k j).toList.splitOn '/').getLast? >>= Base.Text.parseNat with
  | some n => return n
  | none => throw s!".{k}: expected a URL that ends with a number"

def merged (j : Json) : Except String Bool := do
  match ← get "merged_at" j with
  | .null => return false
  | .str s =>
    if (ofIso? s).isSome then return true
    else throw ".merged_at: expected YYYY-MM-DDTHH:MM:SSZ"
  | _ => throw ".merged_at: expected a time or null"

end Field

def located (j : Json) : Except String (List (String × Json)) := do
  let pages ← match j.getArr? with
    | .ok a => pure a
    | .error _ => throw "expected a list of pages"
  if pages.isEmpty then throw "expected at least one page"
  let mut out := #[]
  for p in [0:pages.size] do
    match pages[p]!.getArr? with
    | .error _ => throw s!"[{p}]: expected a page, a list of items"
    | .ok items =>
      for i in [0:items.size] do
        out := out.push (s!"[{p}][{i}]", items[i]!)
  return out.toList

def collect {α : Type} (one : String → Json → Item α) (j : Json) : Except String (Reading α) := do
  let mut items := #[]
  let mut refused := #[]
  for (path, c) in ← located j do
    match one path c with
    | .read a => items := items.push a
    | .skipped => pure ()
    | .refused r => refused := refused.push r
    | .refusesAnswer why => throw why
  return ⟨items.toList, refused.toList⟩

def ownerPost (place : Place) (owner : String) (threadKey : String)
    (fields : Nat → Pr → Json → Except String Posted) (path : String) (c : Json) : Item Said :=
  match Field.login c with
  | .error e => .refusesAnswer (path ++ e)
  | .ok who =>
    if who != some owner then .skipped
    else match Field.nat "id" c with
      | .error e => .refusesAnswer (path ++ e)
      | .ok id =>
        match Field.thread threadKey c with
        | .error e => .refused ⟨.post place, id, none, Excerpt.of (path ++ e)⟩
        | .ok thread =>
          match fields id thread c with
          | .error e => .refused ⟨.post place, id, some thread, Excerpt.of (path ++ e)⟩
          | .ok .draft => .skipped
          | .ok (.post p) => .read p

def issueComments (owner : String) (j : Json) : Except String (Reading Said) :=
  collect (ownerPost .issueComment owner "issue_url" fun id thread c => do
    let via ← match ← Field.get "performed_via_github_app" c with
      | .null => pure Via.null
      | a => Via.app <$> (Field.str "slug" a).mapError (".performed_via_github_app" ++ ·)
    return .post ⟨.issueComment, id, thread, owner, via, ← Field.time "created_at" c,
      ← Field.time "updated_at" c, none, ← Field.text "body" c⟩) j

def reviewComments (owner : String) (j : Json) : Except String (Reading Said) :=
  collect (ownerPost .reviewComment owner "pull_request_url" fun id thread c =>
    return .post ⟨.reviewComment, id, thread, owner, .noKey, ← Field.time "created_at" c,
      ← Field.time "updated_at" c, none, ← Field.text "body" c⟩) j

/-- A pending review is the owner's draft: not posted yet, and it has no time. -/
def reviews (owner : String) (j : Json) : Except String (Reading Said) :=
  collect (ownerPost .review owner "pull_request_url" fun id thread c => do
    let state ← Field.str "state" c
    if state == "PENDING" then return .draft
    let submitted ← Field.time "submitted_at" c
    return .post ⟨.review, id, thread, owner, .noKey, submitted, submitted, some state,
      ← Field.text "body" c⟩) j

def closedPull (owner : String) (path : String) (c : Json) : Item ClosedPull :=
  match c.getObj? with
  | .error _ => .refusesAnswer (path ++ ": expected an object")
  | .ok _ =>
    match c.getObjVal? "pull_request" with
    | .error _ => .skipped
    | .ok pull =>
      match Field.nat "number" c with
      | .error e => .refusesAnswer (path ++ e)
      | .ok number =>
        let fields : Except String ClosedPull := do
          let who ← Field.login c
          let merged ← (Field.merged pull).mapError (".pull_request" ++ ·)
          return ⟨number, Author.of owner who, merged, ← Field.time "closed_at" c⟩
        match fields with
        | .error e => .refused ⟨.close, number, some number, Excerpt.of (path ++ e)⟩
        | .ok p => .read p

def closedPulls (owner : String) (j : Json) : Except String (Reading ClosedPull) :=
  collect (closedPull owner) j

def readJsonFile (path : System.FilePath) : IO (Except String Json) := do
  match String.fromUTF8? (← IO.FS.readBinFile path) with
  | none => return .error s!"{path}: not valid UTF-8"
  | some s => return (Json.parse s).mapError fun e => s!"{path}: {e}"

end MitosGate.Watch
