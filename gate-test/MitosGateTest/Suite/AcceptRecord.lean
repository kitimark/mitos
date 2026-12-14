module

public import MitosGate.Accept
public import MitosGateTest.Suite
meta import MitosGateTest.Suite

@[expose] public section

/-!
How `mitos-gate accept` writes a record: `Accept.writeByRename` neither changes nor follows a path
at its temp name that this run did not create, and removes the temp file it created when the
rename fails.
-/

namespace MitosGateTest.Suite.AcceptRecord

open MitosGate

def recordWrite : IO (List String) := do
  let dir ← IO.FS.createTempDir
  let errs ← try
    let tmp := dir / ".P.json.1.tmp"
    let file := dir / "P.json"
    let mut errs : Array String := #[]
    IO.FS.writeFile tmp "planted"
    try
      Accept.writeByRename tmp file "new"
      errs := errs.push "writeNew succeeded on a path that already existed"
    catch _ =>
      try
        unless (← IO.FS.readFile tmp) == "planted" do
          errs := errs.push "a path this run did not create was changed"
      catch _ =>
        errs := errs.push "a path this run did not create was removed"
      if ← file.pathExists then
        errs := errs.push "a failed open renamed the planted file over the record"
    let other := dir / "other"
    IO.FS.writeFile other "target"
    IO.FS.removeFile tmp
    let linked ← IO.Process.output { cmd := "ln", args := #["-s", other.toString, tmp.toString] }
    if linked.exitCode != 0 then
      errs := errs.push s!"could not plant a symlink: {linked.stderr}"
    else
      try
        Accept.writeByRename tmp file "new"
        errs := errs.push "writeNew followed or replaced a symlink planted at the temp path"
      catch _ =>
        try
          unless (← tmp.symlinkMetadata).type == .symlink do
            errs := errs.push "a symlink this run did not create was removed"
        catch _ =>
          errs := errs.push "a symlink this run did not create was removed"
        unless (← IO.FS.readFile other) == "target" do
          errs := errs.push "a planted symlink was followed"
    IO.FS.removeFile tmp
    IO.FS.writeFile file "old record"
    Accept.writeByRename tmp file "record"
    unless (← IO.FS.readFile file) == "record" do
      errs := errs.push "the renamed file is not what this run wrote"
    if ← tmp.pathExists then
      errs := errs.push "the temp path is still there after the rename"
    IO.FS.removeFile file
    IO.FS.createDir file
    try
      Accept.writeByRename tmp file "again"
      errs := errs.push "renaming onto a directory succeeded"
    catch _ =>
      if ← tmp.pathExists then
        errs := errs.push "a temp file this run created was left after a failed rename"
    pure errs
  catch e =>
    pure #[s!"could not run: {e}"]
  finally
    IO.FS.removeDirAll dir
  return errs.toList

def run (_ : Context) : CheckM Unit := do
  let rw ← recordWrite
  expect "record temp: a path this run did not create stays, and one it created is removed when the rename fails"
    rw.isEmpty ("; ".intercalate rw)

@[mitos_suite] def suite : Suite := { module := this_module%, run }

end MitosGateTest.Suite.AcceptRecord
