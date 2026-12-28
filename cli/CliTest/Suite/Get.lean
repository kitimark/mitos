module

public import CliTest.Kit

public section

/-! `pack.sh` makes a download and `get.sh` installs it. The release is a folder here, so nothing is fetched. -/

namespace CliTest.Suite

def get : Suite where
  name := "Get"
  run c := do
    let releases := c.tmp / "releases"
    let newest := releases / "latest" / "download"
    let home := c.tmp / "home"
    IO.FS.createDirAll home
    let sh (script : String) (args : List String) (env : List String := []) := exec c.tmp "env"
      ((s!"HOME={home}" :: s!"MITOS_URL=file://{releases}" :: s!"MITOS_LIST=file://{releases}/list.json" :: env) ++ ["bash", (c.cli / script).toString] ++ args).toArray
    let system := (← must c.tmp "uname" #["-sm"]).trimAscii.copy
    let some (_, target) := [("Linux x86_64", "linux-x64"), ("Linux aarch64", "linux-arm64"), ("Darwin arm64", "macos-arm64")].find? (·.1 == system)
      | throw (.userError s!"no download for {system}")
    let file := s!"mitos-{target}.tar.gz"
    let sums (dir : System.FilePath) (hash : String) := IO.FS.writeFile (dir / s!"{file}.sha256") s!"{hash}  {file}\n"
    let to := home / "bin" / "mitos"
    group "pack" do
      let r ← sh "pack.sh" [(c.cli / ".lake/build/bin/mitos").toString, target, newest.toString]
      r.code? 0; r.says [s!"packed: {newest / file}"]
      let r ← sh "pack.sh" ["/bin/true", "other", (c.tmp / "bad").toString]
      r.code? 1 "a program that is not mitos"
    let hash := ((← must newest "sha256sum" #[file]).splitOn " ").headD ""
    group "a wrong hash" do
      sums newest (hash.replace "0" "1" ++ "0")
      let r ← sh "get.sh" [(home / "bin").toString]
      r.code? 1; r.says [s!"is not the one in {file}.sha256. Nothing was installed"]
      IO.FS.writeFile (newest / s!"{file}.sha256") s!"{hash}  another.tar.gz\n"
      (← sh "get.sh" [(home / "bin").toString]).code? 1 "a file without a hash"
      expect "nothing is there" (!(← to.pathExists))
    group "install" do
      sums newest hash
      let r ← sh "get.sh" [(home / "bin").toString]
      r.code? 0; r.says [s!"installed: {to}", "is not on PATH"]
      (← exec c.tmp to.toString #["--help"]).says ["mitos checks"]
    group "one release by name" do
      let r ← sh "get.sh" [] ["MITOS_VERSION=cli-0"]
      r.code? 1 "it is not there"; r.says ["cannot download", s!"download/cli-0/{file}.sha256"]
      IO.FS.createDirAll (releases / "download")
      IO.FS.rename newest (releases / "download" / "cli-0")
      (← sh "get.sh" [] ["MITOS_VERSION=cli-0"]).code? 0
      expect "the usual folder" (← (home / ".local/bin/mitos").pathExists)
    group "the newest release has no file for this system yet" do
      let r ← sh "get.sh" []
      r.code? 1 "no list"; r.says [s!"no release has {file}"]
      -- As GitHub lists them: not by date, and with the files of the other systems.
      let release (tag at_ : String) (files : List String) :=
        let urls := files.map fun f => s!"      \{\n        \"browser_download_url\": \"file://{releases}/download/{tag}/{f}\"\n      }"
        s!"  \{\n    \"tag_name\": \"{tag}\",\n    \"published_at\": \"{at_}\",\n    \"assets\": [\n{",\n".intercalate urls}\n    ]\n  }"
      let both := [file, s!"{file}.sha256"]
      IO.FS.writeFile (releases / "list.json") ("[\n" ++ ",\n".intercalate
        [release "cli-9" "2026-01-01T00:00:00Z" both, release "cli-5" "2026-01-04T00:00:00Z" ["mitos-other.tar.gz.sha256"],
         release "cli-0" "2026-01-03T00:00:00Z" both, release "cli-4" "2026-01-02T00:00:00Z" both] ++ "\n]\n")
      let r ← sh "get.sh" []
      r.code? 0; r.says [s!"the newest release has no {file} yet. This is from cli-0", "installed: "]

end CliTest.Suite
