module
public import Flow
public section
open Flow

structure In where
  holds : List (Nat × Nat) := []
  copies : List (Nat × Nat) := []
  fns : Array Fn
  calls : Array Call := #[]
  sets : Array (List Nat)
  names : Array String

def num (s : String) : IO Nat := match s.toNat? with | some n => pure n | none => throw (.userError s!"not a number: {s}")
/-- `-` is nothing, `7` is place 7, `7*` is place 7 and shared. -/
def slot (s : String) : IO (Option (Nat × Bool)) :=
  if s == "-" then pure none else if s.endsWith "*" then return some (← num (s.dropEnd 1).toString, true) else return some (← num s, false)

/-- A line that is not understood is an error. -/
def line (i : In) (l : String) : IO In := do
  let bar (ws : List String) := (ws.takeWhile (· != "|"), (ws.dropWhile (· != "|")).drop 1)
  match l.splitOn " " with
  | ["N", n] => let n ← num n; return { i with fns := .replicate n {}, sets := .replicate n [], names := .replicate n "" }
  | "L" :: p :: name => return { i with names := i.names.set! (← num p) (" ".intercalate name) }
  | ["H", p, f] => return { i with holds := (← num p, ← num f) :: i.holds }
  | ["C", d, s] => return { i with copies := (← num d, ← num s) :: i.copies }
  | ["U", f] => let f ← num f; return { i with fns := i.fns.modify f ({ · with unknown := true }) }
  | "F" :: f :: ws => let (a, b) := bar ws; let f ← num f; let a ← a.mapM slot; let b ← b.mapM slot
                      return { i with fns := i.fns.modify f ({ · with params := a, results := b }) }
  | "K" :: p :: ws => let (a, b) := bar ws; let g s := return (← slot s).map (·.1)
                      return { i with calls := i.calls.push { fn := ← num p, args := ← a.mapM g, results := ← b.mapM g } }
  | "S" :: p :: fs => let fs ← fs.mapM num; return { i with sets := i.sets.set! (← num p) fs }
  | _ => throw (.userError s!"not understood: {l}")

def main (args : List String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let i ← (← IO.FS.lines args.head!).foldlM line { fns := #[], sets := #[], names := #[] }
  let F : Facts := { holds := i.holds, copies := i.copies, fns := i.fns, calls := i.calls }
  let S : Sol := { sets := i.sets }
  let t1 ← IO.monoMsNow
  let size := i.sets.foldl (· + ·.length) 0
  IO.println s!"places {i.fns.size}, copies {i.copies.length}, calls {i.calls.size}, entries of the solution {size}, read in {t1 - t0} ms"
  let R := uses (s!"call {·}") (fun _ => "") (i.names[·]!) (i.fns[·]!.unknown)
  match R.part "m" "checker" F S with
  | none =>
    IO.println s!"REFUSED in {(← IO.monoMsNow) - t1} ms"
    for (d, s) in i.copies do if !S.sub d s then IO.println s!"  copy {d} ({i.names[d]!}) lacks something of {s} ({i.names[s]!})"
    for h : c in [0:i.calls.size] do
      let k := i.calls[c]
      for f in S.at k.fn do
        for (d, s) in binds k F.fns[f]! do if !S.sub d s then IO.println s!"  call {c} of {i.names[f]!}: {d} ({i.names[d]!}) lacks something of {s} ({i.names[s]!})"
        if F.fns[f]!.unknown then for r in k.results do if let some r := r then if !S.has r f then IO.println s!"  call {c} of the unknown {i.names[f]!}: result {r} does not say so"
    return 1
  | some p => IO.println s!"CHECKED: {p.links.length} links, {p.holes.length} holes in {(← IO.monoMsNow) - t1} ms"; return 0
