module

import Diff.Go
import Diff.Pins

open Diff

def usage : String := "usage: mitos-diff --refresh <corpus>
       mitos-diff pins <dir> <corpus> [--online]   (mitos-diff pins alone prints its usage)
  --refresh rewrites <corpus>/expected.tsv, where <corpus> is .../Models/GoMod/Corpus, from
  `go mod edit -json` of each case that its pins.tsv lists, with the Go release that
  eval/diff/.go-version names. It prints one line, GoMod: <n> cases, <m> rows,
  written|unchanged (go<version>), and exits 0. It exits 2, having written nothing, on bad input,
  a case that Go rejects or another Go. Gate 7 compares the corpus with the plugin; this command
  only writes what Go says."

def refreshMain (corpus : String) : IO UInt32 := do
  try
    -- The binary is eval/diff/.lake/build/bin/mitos-diff, so its fourth parent is eval/diff.
    let some here := [1, 2, 3, 4].foldlM (fun p _ => p.parent) (← IO.appPath)
      | throw <| IO.userError "cannot find eval/diff from the binary's path"
    let goVersion := "go" ++ (← IO.FS.readFile (here / ".go-version")).trimAscii.toString
    match ← (refresh corpus goVersion).run with
    | .ok line => IO.println line; return 0
    | .error e => IO.eprintln e; return 2
  catch e =>
    IO.eprintln e
    return 2

public def main (args : List String) : IO UInt32 := do
  match args with
  | "pins" :: rest => pinsMain rest
  | ["--refresh", corpus] =>
    if corpus.startsWith "-" then do IO.eprintln usage; return 2
    else refreshMain corpus
  | _ => do IO.eprintln usage; return 2
