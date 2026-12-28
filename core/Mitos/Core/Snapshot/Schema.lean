module

public import Mitos.Core.Snapshot.Record
public import Mitos.Core.Query.Schema

@[expose] public section

/-!
# The file of a snapshot, version 6

Versions 1 to 4 are those of `graph.json`, and version 5 holds no releases. The file is lines of JSON:
the manifest, one line for each build context, and one for each file record, in the order of the snapshot.
`lines` is the schema and `encoding` the only bytes that a reader takes.

An object has its fields in the order below. A field with no value is left out, and nothing is `null`.
A value with cases is an object whose first field is `kind`, or a string when no case carries data. A
file record tells its cases by `end`. Offsets and lengths count UTF-8 bytes.

The counts in the manifest let a reader refuse a file that was cut at the end of a line. `version` and
`rules` come first, so a reader can name another version without reading the rest.

The names belong to this file alone. Only the helpers for lists and absent fields are shared with the
response, so a change to a name there changes nothing here.
-/

namespace Mitos.Snapshot

open Query (J jStrs opt)

def version : Nat := 6

/-! ## What an extractor declares -/

def jScope : Scope → J
  | .runtime => .str "runtime" | .dev => .str "dev" | .test => .str "test" | .build => .str "build"

def jPart : Part → J
  | .lit t => .obj [("kind", .str "text"), ("text", .str t)]
  | .field n => .obj [("kind", .str "field"), ("name", .str n)]

def jKeyRule (k : KeyRule) : J := .obj [("kind", .str k.kind), ("parts", .arr (k.parts.map jPart))]

def jShape (s : Shape) : J := .obj (("fields", jStrs s.fields) :: opt "key" jKeyRule s.key)

def jType (t : ObsType) : J :=
  .obj [("name", .str t.name), ("scope", jScope t.scope), ("site", .str t.site),
    ("unsupported", .bool t.gap), ("shapes", .arr (t.shapes.map jShape))]

def jExtractor (x : Extractor) : J :=
  .obj [("name", .str x.name), ("inputs", .str x.inputs), ("types", .arr (x.types.map jType))]

def jRelease (r : Release) : J := .obj [("path", .str r.path), ("version", .str r.version)]

def jOutside (o : Outside) : J :=
  .obj [("path", .str o.path), ("target", .str o.target), ("repo", .str o.repo), ("mod", .str o.mod)]

def jRepo (r : Repo) : J :=
  .obj [("name", .str r.name), ("url", .str r.url), ("commit", .str r.commit),
    ("licence", .str r.licence), ("unnamed", .num r.unnamed),
    ("releases", .arr (r.releases.map jRelease)), ("outside", .arr (r.outside.map jOutside))]

/-! ## The manifest -/

def jManifest (s : Snapshot) : J :=
  .obj [("version", .num version), ("rules", .num s.rules), ("builds", .num s.builds.length),
    ("files", .num s.files.length), ("entries", .num s.entries.length),
    ("repos", .arr (s.repos.map jRepo)), ("extractors", .arr (s.extractors.map jExtractor))]

/-! ## A build context -/

def jLoc (l : LeanProvider.Loc) : J := .obj [("repo", .str l.repo), ("path", jStrs l.path)]

def jGlob : LeanProvider.Glob → J
  | .one m => .obj [("kind", .str "one"), ("module", jStrs m)]
  | .submodules m => .obj [("kind", .str "submodules"), ("module", jStrs m)]
  | .andSubmodules m => .obj [("kind", .str "and_submodules"), ("module", jStrs m)]

def jTargetShape : LeanProvider.Shape → J
  | .lib rs gs => .obj [("kind", .str "lib"), ("roots", .arr (rs.map jStrs)),
      ("globs", .arr (gs.map jGlob))]
  | .exe r => .obj [("kind", .str "exe"), ("root", jStrs r)]

def jTarget (t : LeanProvider.Target) : J :=
  .obj [("package", .str t.package), ("name", .str t.name), ("dir", jLoc t.dir),
    ("shape", jTargetShape t.shape)]

def jMapping : LeanProvider.Mapping → J
  | .toml => .str "toml" | .code => .str "code" | .unexamined => .str "unexamined"

def jPackage (p : LeanProvider.Package) : J :=
  .obj [("name", .str p.name), ("mapping", jMapping p.mapping),
    ("targets", .arr (p.targets.map jTarget)), ("requires", jStrs p.requires)]

def jInput (i : Input) : J :=
  .obj [("repo", .str i.repo), ("path", .str i.path), ("blob", .str i.blob)]

def jBuild (b : Build) : J :=
  .obj [("kind", .str "build"), ("name", .str b.context.name), ("toolchain", .str b.toolchain),
    ("inputs", .arr (b.inputs.map jInput)), ("complete", .bool b.context.complete),
    ("packages", .arr (b.context.packages.map jPackage)),
    ("files", .arr (b.context.files.map jLoc))]

/-! ## A file record -/

def jRole : Role → J
  | .source => .str "source" | .test => .str "test" | .example => .str "example"
  | .generated => .str "generated" | .vendored => .str "vendored" | .fixture => .str "fixture"

def jField (f : Field) : J :=
  .obj [("name", .str f.name), ("start", .num f.span.start), ("len", .num f.span.len),
    ("text", .str f.text)]

def jEntry (e : Entry) : J :=
  .obj [("id", .num e.id), ("type", .str e.obs.type), ("fields", .arr (e.obs.fields.map jField))]

def jProblem : Problem → J
  | .tooMany n => .obj [("kind", .str "too_many"), ("count", .num n)]
  | .undeclared t fs => .obj [("kind", .str "undeclared"), ("type", .str t), ("fields", jStrs fs)]
  | .repeated => .obj [("kind", .str "repeated")]
  | .outOfOrder => .obj [("kind", .str "out_of_order")]
  | .unread n => .obj [("kind", .str "unread"), ("mark", .num n)]

def jSkip : Skip → J
  | .unaskable => .str "unaskable" | .link => .str "link" | .submodule => .str "submodule"
  | .notUtf8 => .str "not_utf8" | .tooLarge => .str "too_large"

def jExclusion : Exclusion → J
  | .vendored => .str "vendored" | .testdata => .str "testdata" | .ignored => .str "ignored"

def outcomeFields : Outcome → List (String × J)
  | .read r b es => [("role", jRole r), ("blob", .str b), ("end", .str "read"),
      ("found", .arr (es.map jEntry))]
  | .failed r b s => [("role", jRole r), ("blob", .str b), ("end", .str "failed"),
      ("status", .str s)]
  | .refused r b p => [("role", jRole r), ("blob", .str b), ("end", .str "refused"),
      ("why", jProblem p)]
  | .skipped w r => opt "role" jRole r ++ [("end", .str "skipped"), ("why", jSkip w)]
  | .excluded w => [("end", .str "excluded"), ("why", jExclusion w)]

def jFile (f : File) : J :=
  .obj ([("kind", .str "file")] ++ opt "extractor" .str f.extractor ++
    [("repo", .str f.repo), ("path", .str f.path)] ++ outcomeFields f.outcome)

/-! ## The file -/

def lines (s : Snapshot) : List J := jManifest s :: (s.builds.map jBuild ++ s.files.map jFile)

/-- Each value in its one encoding, which ends with a line break and holds no other. -/
def joined (vs : List J) : ByteArray := (vs.map JsonText.encoding).foldr (· ++ ·) .empty

/-- Every byte of the file. -/
def encoding (s : Snapshot) : ByteArray := joined s.lines

end Mitos.Snapshot
