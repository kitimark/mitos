import Files
/-!
A differential check of `bare`, `wordsOf` and `commandsOf` against Lean itself. Lean's index (`.ilean`) says where a source writes
a name. Each such word has to be left in `bare` in the same line (`line`), and in `wordsIn` of the file (`file`).
Usage: <program> <folder with the sources> <folder with the .ilean files> <list of modules, as paths>
-/
open Lean

def wordsAt (s : String) : List String := (s.split fun c => !isIdRest c).toList.map (·.copy) |>.map (fun w => (w.dropWhile fun c => !isIdFirst c && !c.isDigit).copy) |>.filter (· != "")

def main (args : List String) : IO Unit := do
  let [src, lib, list] := args | throw (.userError "usage")
  let mut (files, uses, lines, lost, verso) := (0, 0, 0, 0, 0)
  for m in (← IO.FS.readFile list).splitOn "\n" do
    if m == "" then continue
    let .ok text ← (IO.FS.readFile s!"{src}/{m}.lean").toBaseIO | continue
    let .ok index ← (Server.Ilean.load s!"{lib}/{m}.ilean").toBaseIO | continue
    files := files + 1
    let raw := (text.splitOn "\n").toArray
    let left := ((bare text).splitOn "\n").toArray
    if raw.size != left.size then IO.println s!"SIZE {m} {raw.size} {left.size}"
    let words := Std.HashSet.ofList (wordsIn text)
    let mut said := (0, 0)
    for (i, info) in index.references do
      if let .const _ _ := i then
        for u in info.usages do
          if u.startPosLine != u.endPosLine then continue
          let l := raw.getD u.startPosLine ""
          let written := (l.toList.drop u.startPosCharacter).take (u.endPosCharacter - u.startPosCharacter) |> String.ofList
          if written.contains '«' || l.toList.any (fun c => c.toNat > 0xffff) then continue
          let some w := (wordsAt written).getLast? | continue
          -- Lean reads `{name}`x`` in a comment too, if `doc.verso` is on.
          if (l.splitOn "`").length > 1 then verso := verso + 1; continue
          uses := uses + 1
          unless (wordsAt (left.getD u.startPosLine "")).contains w do
            lines := lines + 1
            if said.1 < 6 then
              said := (said.1 + 1, said.2)
              IO.println s!"line {m}:{u.startPosLine + 1} {w} :: {(l.take 150).copy}"
          unless words.contains w || w.all Char.isDigit do
            lost := lost + 1
            if said.2 < 6 then
              said := (said.1, said.2 + 1)
              IO.println s!"file {m}:{u.startPosLine + 1} {w} :: {(l.take 150).copy}"
  IO.println s!"{files} files, {uses} names, {lines} not left in their line, {lost} not left in their file, and {verso} in a line with a backquote were not looked at"
