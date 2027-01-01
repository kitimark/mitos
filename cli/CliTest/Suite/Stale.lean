module

public import CliTest.Kit
public import Coverage.StaleWorlds

public section

/-!
# An old answer after an edit

A few steps for each language. `mitos-coverage stale` does many, with other seeds (`eval/coverage/README.md`).
-/

namespace CliTest.Suite
open Coverage.Stale

/-- `mitos` with a reader for Go that forgets what it asked (`Speak.forgets`). -/
private def forgetful (c : Context) (mitos : String) : CheckM String := do
  let bin := c.tmp / "forgets"
  IO.FS.createDirAll bin
  let real := (← must c.tmp "sh" #["-c", "command -v go"]).trimAscii
  IO.FS.writeFile (bin / "go") ("\n".intercalate ["#!/bin/sh", s!"[ \"$1\" = build ] || exec '{real}' \"$@\"", s!"'{real}' build -o '{bin}/real' . || exit 1",
    s!"printf '#!/bin/sh\\nexec \"%s\" --reader forgets \"%s\" \"$@\"\\n' '{← IO.appPath}' '{bin}/real' > reader", "chmod +x reader", ""])
  IO.FS.writeFile (bin / "mitos") s!"#!/bin/sh\nexport GOCACHE=\"$('{real}' env GOCACHE)\"\nPATH='{bin}':\"$PATH\" XDG_CACHE_HOME='{bin}/cache' exec '{mitos}' \"$@\"\n"
  for f in ["go", "mitos"] do discard <| must bin "chmod" #["+x", f]
  return (bin / "mitos").toString

def stale : Suite where
  name := "Stale"
  run ctx := do
    let mitos := (ctx.cli / ".lake" / "build" / "bin" / "mitos").toString
    -- A workspace needs pnpm or yarn, and not each machine has them.
    for w in (← worlds ctx.cli).filter fun w => w.name == w.language do
      group w.name do
        let hs ← tryAll mitos w 1 3 4 (smaller := false)
        expect "most steps change an answer" ((hs.map (·.mattered)).sum * 3 > (hs.map (·.steps)).sum) (report w.name hs)
        expect "no old answer stays" (hs.all fun h => h.found.isEmpty && h.unsteady.isEmpty) (report w.name hs)
    for w in [go, c] do
      group s!"{w.name}, an edit while it reads" do
        let hs ← tryAll mitos w 1 2 5 (during := true)
        expect "the answer is of one state, or says that files changed" (hs.all (·.found.isEmpty)) (report w.name hs)
    group "a reader that forgets its questions" do
      let honest := (← tryAll mitos go 1 2 6 (smaller := false)).flatMap (·.found)
      let hs ← tryAll (← forgetful ctx mitos) go 1 2 6
      let found := hs.flatMap (·.found)
      expect "has more old answers than the real one" (found.length > honest.length) (report "go" hs)
      expect "with the edit that shows it" (found.any fun d => d.small && !(d.edit.contains ';')) (report "go" hs)

end CliTest.Suite
