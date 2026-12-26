module

public import Mitos.Core.Spec.Rules.Grpc.Theorems

@[expose] public section

/-!
# Examples of the gRPC trace

A shop calls `Status.Check`. The generated code is in the repository `api`, and `srv` holds two servers.
All names are invented. Each case changes one thing in `base`, and says what the four questions answer
then. The numbers in an answer are the ids of its observations.
-/

namespace Mitos.Rules.Grpc.Examples

open Run (Placed)
open LeanImport (segments)

/-- An observation whose fields stand twenty bytes apart from byte `at'` on. -/
def seen (id : Nat) (repo path type : String) (fields : List (String × String))
    (ident : Option Identity := none) (role : Role := .source) (gap : Bool := false)
    (at' : Nat := 0) : Placed :=
  { id, repo, rev := "a", path, origin := .extractor "x", role, scope := .runtime, gap, ident
    site := ⟨at', 1⟩
    obs := ⟨type, fields.zipIdx.map fun ((n, t), i) => ⟨n, ⟨at' + 20 * i, t.utf8ByteSize⟩, t⟩⟩ }

def modId (m : String) : Option Identity := some ⟨"go-module", m⟩

def module_ (id : Nat) (repo path name : String) : Placed :=
  seen id repo path "go.module" [("module", name)] (modId name)

def require (id : Nat) (repo path name version : String) : Placed :=
  seen id repo path "go.requirement" [("module", name), ("version", version)] (modId name)

def import_ (id : Nat) (repo path pkg : String) (as : Option String := none) : Placed :=
  seen id repo path "go.import" ((as.map (("alias", ·))).toList ++ [("package", pkg)])

def replace_ (id : Nat) (repo path name target : String) (version : String := "") : Placed :=
  { seen id repo path "go.replace" [] with
    obs := ⟨"go.replace", [⟨"module", ⟨9, name.utf8ByteSize⟩, name⟩,
      ⟨"target", ⟨9 + name.utf8ByteSize + version.utf8ByteSize + 4, target.utf8ByteSize⟩, target⟩]⟩ }

def call (id : Nat) (repo path : String) (method : String := "Check") : Placed :=
  seen id repo path "grpc.client-call"
    [("package", "pb"), ("constructor", "NewStatusClient"), ("method", method)]

def op : String := "/s.v1.Status/Check"

/-- The operation of another copy of the generated code. -/
def forked : String := "/fork.Status/Check"

def stub (id : Nat) (repo path : String) (operation : String := op) : Placed :=
  seen id repo path "grpc.stub-method"
    [("package", "statuspb"), ("constructor", "NewStatusClient"), ("client", "statusClient"),
      ("method", "Check"), ("operation", operation)] (some ⟨"grpc-method", operation⟩) .generated

def service (id : Nat) (repo path : String) (name : String := "s.v1.Status") : Placed :=
  seen id repo path "grpc.stub-service"
    [("package", "statuspb"), ("register", "RegisterStatusServer"), ("descriptor", "d"),
      ("service", name)] none .generated

def rpc (id : Nat) (repo path : String) : Placed :=
  seen id repo path "proto.rpc" [("package", "s.v1"), ("service", "Status"), ("method", "Check")]
    (some ⟨"grpc-method", op⟩)

def register (id : Nat) (repo path : String) (pkg : Option String) (at' : Nat := 0) : Placed :=
  { seen id repo path "grpc.registration" [] none with
    obs := ⟨"grpc.registration", (pkg.map fun q => ⟨"package", ⟨at' + 1, 1⟩, q⟩).toList ++
      [⟨"register", ⟨at', 20⟩, "RegisterStatusServer"⟩]⟩ }

def handler (id : Nat) (repo path : String) (pkg : Option String) (type : String) (at' : Nat := 0) :
    Placed :=
  { seen id repo path "grpc.handler" [] none with
    obs := ⟨"grpc.handler", ⟨"register", ⟨at', 20⟩, "RegisterStatusServer"⟩ ::
      (pkg.map fun q => ⟨"package", ⟨at' + 30, 1⟩, q⟩).toList ++ [⟨"type", ⟨at' + 40, 1⟩, type⟩]⟩ }

def method (id : Nat) (repo path pkg type : String) (name : String := "Check") : Placed :=
  seen id repo path "go.method" [("package", pkg), ("type", type), ("method", name)]

/-- The client. It imports the generated code under another name, and requires a release of it. -/
def shop : List Placed :=
  [call 0 "shop" "cmd/main.go", import_ 1 "shop" "cmd/main.go" "x.test/api/status" (some "pb"),
    require 2 "shop" "go.mod" "x.test/api" "v1.2.0"]

/-- The generated code, whose package clause is not the name of its folder, and the `.proto` file. -/
def api : List Placed :=
  [module_ 3 "api" "go.mod" "x.test/api", stub 4 "api" "status/status.pb.go",
    service 5 "api" "status/status.pb.go", rpc 6 "api" "status/status.proto"]

/-- A server with its handler in another package of its module. -/
def north : List Placed :=
  [module_ 10 "srv" "go.mod" "x.test/srv", require 11 "srv" "go.mod" "x.test/api" "v1.2.0",
    register 12 "srv" "north/main.go" (some "statuspb"),
    import_ 13 "srv" "north/main.go" "x.test/api/status",
    handler 14 "srv" "north/main.go" (some "handler") "North",
    import_ 15 "srv" "north/main.go" "x.test/srv/handler",
    method 16 "srv" "handler/north.go" "handler" "North"]

/-- Another one, with its handler in its own package. -/
def south : List Placed :=
  [register 20 "srv" "south/main.go" (some "pb"),
    import_ 21 "srv" "south/main.go" "x.test/api/status" (some "pb"),
    handler 22 "srv" "south/main.go" none "South", method 23 "srv" "south/check.go" "main" "South"]

def base : List Placed := shop ++ api ++ north ++ south

/-- `api` stands for its release v1.2.0. -/
def inputs : Inputs where
  mods := [⟨"shop", "go.mod"⟩, ⟨"api", "go.mod"⟩, ⟨"srv", "go.mod"⟩]
  release m := if m = ⟨"api", "go.mod"⟩ then some "v1.2.0" else none

/-- The call that every case asks about. -/
def s : Placed := call 0 "shop" "cmd/main.go"

def without (is : List Nat) (ps : List Placed := base) : List Placed := ps.filter fun p => !is.contains p.id

def scan (ps : List Placed) (skipped : List Skip := []) : Scan := { placed := ps, skipped }

def answers (I : Inputs) (ps : List Placed) (q : Question) (s : Placed := s) : List (List Nat × Value) :=
  (derivations (table I) ps q s).map fun d => (d.key.support, d.value)

def values (I : Inputs) (ps : List Placed) (q : Question) (s : Placed := s) : List Value :=
  (answers I ps q s).map (·.2)

def openItems (I : Inputs) (ps : List Placed) (q : Question) : List (List Nat) :=
  (unlinkedAt (table I) ps q s).map (·.support)

/-- The question has an answer that is confirmed when no AI is behind it. -/
def Sure (I : Inputs) (S : Scan) (q : Question) : Prop :=
  Supported (table I) S q s ∧ derivations (table I) S.placed q s ≠ []

instance (I : Inputs) (S : Scan) (q : Question) : Decidable (Sure I S q) := by unfold Sure; infer_instance

/-! ## The whole trace -/

theorem base_wellFormed : (scan base).WellFormed := by decide +kernel

theorem base_answers :
    answers inputs base .operation = [([0, 1, 2, 3, 4], .operation op)] ∧
      answers inputs base .contract = [([0, 1, 2, 3, 4, 6], .operation op)] ∧
      answers inputs base .registrations =
        [([0, 1, 2, 3, 4, 12, 13, 11, 3, 5, 4], .registration 12 none),
          ([0, 1, 2, 3, 4, 20, 21, 11, 3, 5, 4], .registration 20 none)] ∧
      answers inputs base .definitions =
        [([0, 1, 2, 3, 4, 20, 21, 11, 3, 5, 4, 22, 23], .definition "srv/south.South.Check"),
          ([0, 1, 2, 3, 4, 12, 13, 11, 3, 5, 4, 14, 15, 10, 10, 16],
            .definition "srv/handler.North.Check")] := by
  decide +kernel

/-- The operation is sure. Two servers are two answers, so neither is the one. -/
theorem base_status :
    Sure inputs (scan base) .operation ∧ Sure inputs (scan base) .contract ∧
      ¬ Sure inputs (scan base) .registrations ∧ ¬ Sure inputs (scan base) .definitions ∧
      ∀ q ∈ [.registrations, .definitions], openItems inputs base q = [] ∧
        gapsAt (table inputs) (scan base) q s = [] := by
  decide +kernel

/-- With one server, all four are sure. -/
def one : List Placed := shop ++ api ++ north

theorem one_server :
    ∀ q ∈ [.operation, .contract, .registrations, .definitions], Sure inputs (scan one) q := by
  decide +kernel

/-- Two calls of one method in one file keep their own answers. -/
theorem two_calls :
    let t := { call 40 "shop" "cmd/main.go" with site := ⟨90, 5⟩ }
    answers inputs (base ++ [t]) .operation t = [([40, 1, 2, 3, 4], .operation op)] ∧
      answers inputs (base ++ [t]) .operation = [([0, 1, 2, 3, 4], .operation op)] := by
  decide +kernel

/-- A call that names its operation by hand has no answer here, and is not left out. -/
theorem raw_call :
    let t := seen 40 "shop" "cmd/main.go" "grpc.raw-call" [("receiver", "conn"), ("call", "Invoke")]
    (table inputs).asks .operation t = true ∧ answers inputs (base ++ [t]) .operation t = [] := by
  decide +kernel

/-! ## From the call to the operation -/

/-- `NewStatusClient` of another package, another constructor or another method is another thing. -/
theorem other_stub :
    let other (n t : String) (p : Placed) : Placed := { p with obs.fields := p.obs.fields.map fun f =>
      if f.name = n then { f with text := t } else f }
    let stub' := stub 4 "api" "status/status.pb.go"
    values inputs (without [4] ++ [other "constructor" "NewHealthClient" stub']) .operation = [] ∧
      values inputs (without [4] ++ [other "method" "Watch" stub']) .operation = [] ∧
      (∀ path ∈ ["health/status.pb.go", "status/v2/status.pb.go"],
        values inputs (without [4] ++ [{ stub' with path }]) .operation = []) ∧
      values inputs (without [4] ++ [{ stub' with obs.fields := stub'.obs.fields.dropLast }])
        .operation = [] := by
  decide +kernel

/-- The alias must be the qualifier. Without an alias the package clause must be. -/
theorem qualifier :
    let im (as : Option String) := import_ 1 "shop" "cmd/main.go" "x.test/api/status" as
    let ask (q : String) : Placed := { s with obs.fields := s.obs.fields.map fun f =>
      if f.name = "package" then { f with text := q } else f }
    answers inputs (without [1] ++ [im (some "other")]) .operation = [] ∧
      answers inputs (without [1] ++ [im none]) .operation = [] ∧
      (answers inputs (without [1] ++ [im none]) .operation (ask "statuspb")).length = 1 ∧
      answers inputs (without [1] ++ [im none]) .operation (ask "status") = [] ∧
      answers inputs base .operation (ask "statuspb") = [] := by
  decide +kernel

/-- An import of another file gives this one nothing. -/
theorem import_of_other_file :
    let im (repo path : String) := import_ 1 repo path "x.test/api/status" (some "pb")
    values inputs (without [1] ++ [im "shop" "cmd/x.go"]) .operation = [] ∧
      values inputs (without [1] ++ [im "srv" "cmd/main.go"]) .operation = [] := by
  decide +kernel

/-- The path of a module ends at a slash: `x.test/api` is not a part of `x.test/apis`. -/
theorem whole_segments :
    inside "x.test/api" "x.test/apis/status" = none ∧ inside "x.test/api" "x.test/api" = some [] ∧
      inside "x.test/api" "x.test/api/status" = some ["status".toList] := by
  decide +kernel

/-! ### Releases -/

/-- The pin of `api` has to be the release that is required. No release at all links nothing. -/
theorem wrong_release :
    values { inputs with release := fun _ => some "v1.3.0" } base .operation = [] ∧
      values { inputs with release := fun _ => none } base .operation = [] ∧
      values { inputs with release := fun _ => none } base .registrations = [] := by
  decide +kernel

/-- Two pins of one module: the call gets to the required one alone. -/
theorem two_pins :
    let old := [module_ 40 "api-old" "go.mod" "x.test/api",
      stub 41 "api-old" "status/status.pb.go" "/old.Status/Check"]
    let I := { inputs with
      mods := ⟨"api-old", "go.mod"⟩ :: inputs.mods
      release := fun m => if m = ⟨"api-old", "go.mod"⟩ then some "v1.1.0" else inputs.release m }
    values I (base ++ old) .operation = [.operation op] := by
  decide +kernel

/-- In one repository the version does not count, and the name of the module does. -/
theorem same_repository :
    let ps := (shop ++ api).map fun p => { p with repo := "mono", path := p.repo ++ "/" ++ p.path }
    let I : Inputs := { mods := [⟨"mono", "shop/go.mod"⟩, ⟨"mono", "api/go.mod"⟩] }
    let more := [module_ 40 "mono" "other/go.mod" "x.test/other",
      stub 41 "mono" "other/status/status.pb.go" forked]
    let I' : Inputs := { mods := ⟨"mono", "other/go.mod"⟩ :: I.mods }
    let s' := { s with repo := "mono", path := "shop/cmd/main.go" }
    answers I ps .operation s' = [([0, 1, 2, 3, 4], .operation op)] ∧
      values I' (ps ++ more) .operation s' = [.operation op] := by
  decide +kernel

/-- A line and a module without a key are not the same module, and two observations without a field do
not agree on it. -/
theorem no_key :
    agrees [s] 0 "receiver" s "receiver" = false ∧
    values inputs (base.map fun p => if p.obs.type = "go.module" ∨ p.obs.type = "go.requirement" then
      { p with ident := none } else p) .operation = [] := by
  decide +kernel

/-! ### Which `go.mod` counts -/

/-- A folder with a `go.mod` of its own is another module, for the file that imports and for the package
that is imported. -/
theorem nested_module :
    let inner (repo path : String) : Inputs := { inputs with mods := ⟨repo, path⟩ :: inputs.mods }
    values (inner "shop" "cmd/go.mod") base .operation = [] ∧
      values (inner "api" "status/go.mod") base .operation = [] ∧
      values (inner "shop" "cmd/tool/go.mod") base .operation = [.operation op] ∧
      values (inner "srv" "cmd/go.mod") base .operation = [.operation op] := by
  decide +kernel

/-- Generated code in the file's own module, at any folder. -/
theorem own_module :
    let ps := [s, import_ 1 "shop" "cmd/main.go" "x.test/shop/gen/status" (some "pb"),
      module_ 2 "shop" "go.mod" "x.test/shop", stub 3 "shop" "gen/status/status.pb.go"]
    answers inputs ps .operation = [([0, 1, 2, 2, 3], .operation op)] := by
  decide +kernel

/-! ### Replacements -/

/-- The inputs when the shop's `go.mod` can replace the module. -/
def replacing : Inputs := { inputs with
  mods := ⟨"shop", "fork/go.mod"⟩ :: ⟨"fork", "api/go.mod"⟩ :: inputs.mods
  outside := fun m t => if m = ⟨"shop", "go.mod"⟩ ∧ t = "../fork/api" then some ⟨"fork", "api/go.mod"⟩
    else none }

/-- The operations that the call gets to with the lines of the scan. -/
def ask (I : Inputs) (ps : List Placed) : List (List Nat × Value) :=
  answers (I.withLines ps) ps .operation

/-- A folder of the repository, whose module has another name. The required release is not looked at. -/
theorem replaced_inside :
    let ps := base ++ [replace_ 40 "shop" "go.mod" "x.test/api" "./fork",
      module_ 41 "shop" "fork/go.mod" "x.test/fork", stub 42 "shop" "fork/status/status.pb.go" forked]
    ask replacing ps = [([0, 1, 40, 41, 42], .operation forked)] := by
  decide +kernel

/-- The target is the folder from the `go.mod` that has the `replace`, in its repository, and no other
module there. -/
theorem replaced_folder :
    let ps := (shop ++ api).map fun p => { p with repo := "mono", path := p.repo ++ "/" ++ p.path }
    let fork (repo folder : String) (id : Nat) := [module_ id repo (folder ++ "/go.mod") "x.test/fork",
      stub (id + 1) repo (folder ++ "/status/status.pb.go") forked]
    let mods : List ModFile := [⟨"mono", "shop/go.mod"⟩, ⟨"mono", "api/go.mod"⟩, ⟨"mono", "fork/go.mod"⟩,
      ⟨"mono", "shop/fork/go.mod"⟩, ⟨"other", "fork/go.mod"⟩]
    let line := replace_ 40 "mono" "shop/go.mod" "x.test/api" "../fork"
    let vs (ps : List Placed) := values (Inputs.withLines { mods } (line :: ps)) (line :: ps) .operation
      { s with repo := "mono", path := "shop/cmd/main.go" }
    vs (ps ++ fork "mono" "fork" 50) = [.operation forked] ∧
      vs (ps ++ fork "mono" "shop/fork" 50 ++ fork "other" "fork" 60) = [] := by
  decide +kernel

/-- A target can be a full path of the machine too, which the inputs can know. -/
theorem replaced_absolute :
    let I := { replacing with outside := fun _ _ => some ⟨"fork", "api/go.mod"⟩ }
    let ps (target : String) := base ++ [replace_ 40 "shop" "go.mod" "x.test/api" target,
      module_ 41 "fork" "api/go.mod" "x.test/api", stub 42 "fork" "api/status/status.pb.go" forked]
    ask I (ps "/src/fork/api") = [([0, 1, 40, 41, 42], .operation forked)] ∧
      ask I (ps "x.test/fork") = [] := by
  decide +kernel

/-- A folder outside it, which the inputs know. The folder of the module there counts. -/
theorem replaced_outside :
    let ps := base ++ [replace_ 40 "shop" "go.mod" "x.test/api" "../fork/api",
      module_ 41 "fork" "api/go.mod" "x.test/api", stub 42 "fork" "api/status/status.pb.go" forked]
    ask replacing ps = [([0, 1, 40, 41, 42], .operation forked)] ∧
      ask { replacing with outside := fun _ _ => none } ps = [] ∧
      ask replacing (without [42] ps ++ [stub 42 "fork" "status/status.pb.go" forked]) = [] := by
  decide +kernel

/-- Another module path as the target, or a `replace` of one version: neither is followed, and the
required module does not answer for it. -/
theorem replaced_unknown :
    let ps (target version : String) := base ++ [replace_ 40 "shop" "go.mod" "x.test/api" target version,
      module_ 41 "shop" "fork/go.mod" "x.test/fork", stub 42 "shop" "fork/status/status.pb.go" forked]
    ask replacing (ps "x.test/fork" "") = [] ∧
      ask replacing (ps "./fork" " v1.2.0") = [] ∧
      ask replacing (ps "fork" "") = [] := by
  decide +kernel

/-- Go takes the `replace` of the required version when there is one, and the other for every other
version. Which of the two holds is not followed, so neither gives an answer. -/
theorem replaced_twice :
    let ps := base ++ [replace_ 40 "shop" "go.mod" "x.test/api" "./fork",
      module_ 41 "shop" "fork/go.mod" "x.test/fork", stub 42 "shop" "fork/status/status.pb.go" forked]
    let and' (repo name : String) :=
      ask replacing (ps ++ [replace_ 43 repo "go.mod" name "./other" " v1.2.0"])
    and' "shop" "x.test/api" = [] ∧ and' "shop" "x.test/other" = ask replacing ps ∧
      and' "srv" "x.test/api" = ask replacing ps := by
  decide +kernel

/-- A `replace` of a module that its `go.mod` does not require does nothing, here one of a shorter path
that the import begins with too. The requirement of another `go.mod` does not count. With both
modules in the build Go refuses the import, and here both answer. -/
theorem replaced_unused :
    let ps := base ++ [replace_ 40 "shop" "go.mod" "x.test" "./fork",
      module_ 41 "shop" "fork/go.mod" "x.test", stub 42 "shop" "fork/api/status/status.pb.go" forked]
    ask replacing (ps ++ [require 43 "srv" "go.mod" "x.test" "v1.0.0"]) =
        [([0, 1, 2, 3, 4], .operation op)] ∧
      ask replacing (ps ++ [require 43 "shop" "go.mod" "x.test" "v1.0.0"]) =
        [([0, 1, 2, 3, 4], .operation op), ([0, 1, 40, 41, 42], .operation forked)] := by
  decide +kernel

/-- The word of an AI that the module is required puts no `replace` in force. -/
theorem replaced_ai :
    let ps := without [2] ++ [replace_ 40 "shop" "go.mod" "x.test/api" "./fork",
      module_ 41 "shop" "fork/go.mod" "x.test/fork", stub 42 "shop" "fork/status/status.pb.go" forked]
    let line := require 2 "shop" "go.mod" "x.test/api" "v1.2.0"
    ask replacing (ps ++ [line]) = [([0, 1, 40, 41, 42], .operation forked)] ∧
      ask replacing (ps ++ [{ line with origin := .ai "m" }]) = [] := by
  decide +kernel

/-- Its word that a module is replaced takes nothing away: not a competing answer, by a `replace` of one
version beside the other one, and not the gap at the unread `go.mod` of another required module. -/
theorem replaced_ai_line :
    let line (name target version : String) : Placed :=
      { replace_ 50 "shop" "go.mod" name target version with origin := .ai "m" }
    let two := base ++ [require 43 "shop" "go.mod" "x.test" "v1.0.0",
      replace_ 40 "shop" "go.mod" "x.test" "./fork", module_ 41 "shop" "fork/go.mod" "x.test",
      stub 42 "shop" "fork/api/status/status.pb.go" forked]
    let I : Inputs := { inputs with
      mods := ⟨"far", "go.mod"⟩ :: inputs.mods
      release := fun m => if m = ⟨"far", "go.mod"⟩ then some "v9" else inputs.release m }
    let gaps (ps : List Placed) := gapsAt (table (I.withLines ps))
      (scan ps [⟨"far", some "go.mod", some ["go.module"], none⟩]) .operation s
    let more := one ++ [require 43 "shop" "go.mod" "x.test" "v9"]
    (ask replacing two).length = 2 ∧
      ask replacing (two ++ [line "x.test" "./other" " v1.0.0"]) = ask replacing two ∧
      gaps more ≠ [] ∧ gaps (more ++ [line "x.test" "./other" ""]) = gaps more := by
  decide +kernel

theorem climbs :
    climb ["a".toList, "b".toList] (segments "../c/./d/".toList) =
        some ["a".toList, "c".toList, "d".toList] ∧
      climb ["a".toList] (segments "../..".toList) = none ∧ climb [] (segments ".".toList) = some [] := by
  decide +kernel

/-! ## The contract -/

/-- Without the declaration the operation has its answer, and nothing about the call is sure. A
declaration in another repository does not count. -/
theorem contract_missing :
    let S := scan (without [6] one ++ [rpc 40 "srv" "status.proto"])
    values inputs S.placed .contract = [] ∧ values inputs S.placed .operation = [.operation op] ∧
      ∀ q ∈ [.operation, .registrations, .definitions], ¬ Sure inputs S q := by
  decide +kernel

/-- The declaration is that of the called method. -/
theorem other_contract :
    let watch := { rpc 40 "api" "status/status.proto" with
      ident := some ⟨"grpc-method", "/s.v1.Status/Watch"⟩ }
    answers inputs (base ++ [watch]) .contract = answers inputs base .contract ∧
      answers inputs (without [6] ++ [watch]) .contract = [] := by
  decide +kernel

/-- Two copies of the module can disagree about the operation. The declaration of one does not make the
contract sure while the other has none. -/
theorem contract_of_a_copy :
    let v2 := "/s.v2.Status/Check"
    let copy : Placed := { stub 40 "api" "status/old.pb.go" with
      ident := some ⟨"grpc-method", v2⟩
      obs.fields := (stub 40 "api" "status/old.pb.go").obs.fields.map fun f =>
        if f.name = "operation" then { f with text := v2 } else f }
    let ps := one ++ [copy]
    values inputs ps .operation = [.operation op, .operation v2] ∧
      values inputs ps .contract = [.operation op] ∧ openItems inputs ps .contract = [[0, 1, 2, 3, 40]] ∧
      ¬ Sure inputs (scan ps) .contract := by
  decide +kernel

/-! ## Registrations -/

/-- A test double, an example and generated code register nothing, even in the same folder. -/
theorem test_double :
    ∀ role ∈ [Role.test, .example, .generated, .vendored, .fixture],
      Sure inputs (scan (one ++ south.map fun p => { p with role })) .registrations := by
  decide +kernel

/-- A server that nothing links does not vanish. It is an open item, and the other server, the only
answer, is not sure. -/
theorem unlinked_server :
    let ps := without [21]
    values inputs ps .registrations = [.registration 12 none] ∧
      openItems inputs ps .registrations = [[0, 1, 2, 3, 4, 20]] ∧
      openItems inputs ps .definitions = [[0, 1, 2, 3, 4, 20]] ∧
      ¬ Sure inputs (scan ps) .registrations ∧ ¬ Sure inputs (scan ps) .definitions := by
  decide +kernel

/-- A server whose generated code has two `replace` lines stays open. The line that does not hold leads to
another service, and must not settle it. -/
theorem replaced_server :
    let ps := one ++ [module_ 30 "far" "go.mod" "x.test/far", require 31 "far" "go.mod" "x.test/api" "v1.2.0",
      replace_ 32 "far" "go.mod" "x.test/api" "./fork",
      replace_ 33 "far" "go.mod" "x.test/api" "./real" " v1.2.0",
      module_ 34 "far" "fork/go.mod" "x.test/api", service 35 "far" "fork/status/status.pb.go" "fork.Status",
      module_ 36 "far" "real/go.mod" "x.test/api", service 37 "far" "real/status/status.pb.go",
      stub 38 "far" "real/status/status.pb.go",
      import_ 39 "far" "main.go" "x.test/api/status" (some "pb"), register 40 "far" "main.go" (some "pb")]
    let I := { inputs with mods := ⟨"far", "go.mod"⟩ :: ⟨"far", "fork/go.mod"⟩ ::
      ⟨"far", "real/go.mod"⟩ :: inputs.mods }
    values (I.withLines ps) ps .registrations = [.registration 12 none] ∧
      openItems (I.withLines ps) ps .registrations = [[0, 1, 2, 3, 4, 40]] ∧
      openItems (I.withLines (without [33] ps)) (without [33] ps) .registrations = [] := by
  decide +kernel

/-- A server of another service with the same Go name is settled: it is no answer and no open item. -/
theorem other_service :
    let ps := without [21] ++ [import_ 21 "srv" "south/main.go" "x.test/srv/other" (some "pb"),
      service 40 "srv" "other/status.pb.go" "other.Status"]
    values inputs ps .registrations = [.registration 12 none] ∧ Sure inputs (scan ps) .registrations := by
  decide +kernel

/-- A function that belongs to another service is no open item, though nothing links it. -/
theorem other_function :
    let health := { register 40 "srv" "x/main.go" (some "pb") with
      obs.fields := [⟨"package", ⟨1, 1⟩, "pb"⟩, ⟨"register", ⟨0, 20⟩, "RegisterHealthServer"⟩] }
    Sure inputs (scan (one ++ [health])) .registrations := by
  decide +kernel

/-- Another service of the same generated code does not settle a registration. -/
theorem other_function_of_package :
    let health := { service 40 "api" "status/status.pb.go" "s.v1.Health" with
      obs.fields := [⟨"package", ⟨0, 1⟩, "statuspb"⟩, ⟨"register", ⟨2, 1⟩, "RegisterHealthServer"⟩,
        ⟨"service", ⟨4, 1⟩, "s.v1.Health"⟩] }
    openItems inputs (without [5] one ++ [health]) .registrations = [[0, 1, 2, 3, 4, 12]] := by
  decide +kernel

/-- The service must be the whole one of the wire name. -/
theorem service_names :
    serves "s.v1.Status" op = true ∧ serves "s.v1.Stat" op = false ∧ serves "v1.Status" op = false ∧
      serves "" op = false := by
  decide +kernel

/-- Another function, such as `RegisterHealthServer`, is not for this service. -/
theorem function_names :
    stem "New" "Client" "NewStatusClient" = some "Status".toList ∧
      stem "Register" "Server" "RegisterStatusServer" = some "Status".toList ∧
      stem "Register" "Server" "RegisterServer" = some [] ∧ stem "New" "Client" "NewClien" = none ∧
      stem "New" "Client" "NewStatusServer" = none ∧ pairs [method 0 "a" "b" "c" "D"] "Serve" = false ∧
      pairs [seen 0 "a" "b" "grpc.client-call" [("constructor", "Dial")]] "Serve" = false ∧
      stem "aba" "aba" "ababa" = none ∧ stem "New" "Client" "newStatusClient" = none := by
  decide +kernel

/-- Generated code of the server's side that has the service without the operation keeps it open. Here
the server uses its own copy of the code. -/
theorem older_server :
    let copy := [import_ 21 "srv" "south/main.go" "x.test/srv/gen" (some "pb"),
      service 40 "srv" "gen/status.pb.go"]
    let ps := without [21] ++ copy
    openItems inputs ps .registrations = [[0, 1, 2, 3, 4, 20]] ∧
      values inputs (ps ++ [stub 41 "srv" "gen/status.pb.go"]) .registrations =
        [.registration 12 none, .registration 20 none] ∧
      (∀ p ∈ [stub 41 "srv" "gen/other.pb.go", stub 41 "srv" "gen/status.pb.go" "/s.v1.Status/Watch"],
        openItems inputs (ps ++ [p]) .registrations = [[0, 1, 2, 3, 4, 20]]) := by
  decide +kernel

/-- A server in the package of the generated code names the function without a qualifier. A dot import
looks the same, and nothing links it. -/
theorem unqualified_registration :
    let reg (path : String) := one ++ [register 40 "api" path none,
      handler 41 "api" path none "T", method 42 "api" path "statuspb" "T"]
    values inputs (reg "status/server.go") .registrations =
        [.registration 40 none, .registration 12 none] ∧
      openItems inputs (reg "status/server.go") .registrations = [] ∧
      values inputs (reg "status/server.go") .definitions =
        [.definition "api/status.T.Check", .definition "srv/handler.North.Check"] ∧
      openItems inputs (reg "status/server.go") .definitions = [] ∧
      values inputs (reg "cmd/main.go") .registrations = [.registration 12 none] ∧
      openItems inputs (reg "cmd/main.go") .registrations = [[0, 1, 2, 3, 4, 40]] := by
  decide +kernel

/-! ## Handlers -/

/-- A method that the handler has from an embedded type is not found. The registration stays sure, and
the definition is open. -/
theorem promoted_method :
    let ps := without [16] one ++ [method 16 "srv" "handler/north.go" "handler" "Embedded"]
    values inputs ps .definitions = [] ∧ Sure inputs (scan ps) .registrations ∧
      openItems inputs ps .definitions = [[0, 1, 2, 3, 4, 12, 13, 11, 3, 5, 4]] := by
  decide +kernel

/-- The type and the method must be those of the handler and the call, in code that is no test. -/
theorem other_methods :
    let with' (p : Placed) := values inputs (without [16] one ++ [p]) .definitions
    let m := method 16 "srv" "handler/north.go" "handler" "North"
    with' (method 16 "srv" "handler/north.go" "handler" "North" "Watch") = [] ∧
      with' { m with path := "north/north.go" } = [] ∧ with' { m with repo := "api" } = [] ∧
      with' { m with role := .test } = [] ∧
      with' (method 16 "srv" "handler/north.go" "other" "North") = [] ∧
      with' { m with role := .generated } = [.definition "srv/handler.North.Check"] := by
  decide +kernel

/-- A handler of the file's own package has its method in that repository. -/
theorem own_package :
    values inputs (without [23] ++ [method 40 "shop" "south/check.go" "main" "South"]) .definitions =
      [.definition "srv/handler.North.Check"] := by
  decide +kernel

/-- Two registrations in one file keep their own handlers. -/
theorem two_in_one_file :
    let ps := one ++ [register 40 "srv" "north/main.go" (some "statuspb") 500,
      handler 41 "srv" "north/main.go" none "Main" 500, method 42 "srv" "north/check.go" "main" "Main"]
    (answers inputs ps .definitions).map (fun x => (x.1[5]?, x.2)) =
      [(some 40, .definition "srv/north.Main.Check"), (some 12, .definition "srv/handler.North.Check")] := by
  decide +kernel

/-- One name of a method in two packages is two definitions. -/
theorem definition_names :
    definitionOf (method 0 "srv" "main.go" "main" "T") = "srv.T.Check" ∧
      definitionOf (method 0 "srv" "a/b/x.go" "b" "T") = "srv/a/b.T.Check" := by
  decide +kernel

/-! ## Gaps -/

def bad (id : Nat) (repo path type : String) (fields : List (String × String)) (role : Role := .source) :
    Placed := seen id repo path type fields none role true

/-- What a gap reaches, among the questions. -/
def reached (ps : List Placed) (skipped : List Skip := []) : List Question :=
  [.operation, .contract, .registrations, .definitions].filter fun q =>
    !(gapsAt (table inputs) (scan ps skipped) q s).isEmpty

/-- A generated method without a wire name matters where the call leads, and to that call. -/
theorem stub_gap :
    let g (path method : String) := without [4] one ++ [bad 40 "api" path "grpc.stub-gap"
      [("package", "statuspb"), ("constructor", "NewStatusClient"), ("client", "c"), ("method", method)]
      .generated]
    reached (g "status/status.pb.go" "Check") = [.operation, .contract, .registrations, .definitions] ∧
      reached (g "status/status.pb.go" "Watch") = [] ∧ reached (g "other/status.pb.go" "Check") = [] := by
  decide +kernel

/-- With no alias, the gap must be in the package of the qualifier. In the server's copy of the code it
matters to the registration. -/
theorem stub_gap_package :
    let gap (id : Nat) (repo path pkg : String) := bad id repo path "grpc.stub-gap"
      [("package", pkg), ("constructor", "NewStatusClient"), ("client", "c"), ("method", "Check")] .generated
    let g (pkg : String) := without [1] one ++ [import_ 1 "shop" "cmd/main.go" "x.test/api/status",
      gap 40 "api" "status/x.pb.go" pkg]
    reached (g "pb") = [.operation, .contract, .registrations, .definitions] ∧ reached (g "other") = [] ∧
      reached (without [21] ++ [import_ 21 "srv" "south/main.go" "x.test/srv/gen" (some "pb"),
        service 40 "srv" "gen/status.pb.go", gap 41 "srv" "gen/status.pb.go" "statuspb"]) =
        [.registrations, .definitions] := by
  decide +kernel

/-- A registration that the model does not follow matters to its own service. A `RegisterService` matters
to every one. In a test neither does. -/
theorem registration_gap :
    let g (name : String) (role : Role := .source) :=
      one ++ [bad 40 "srv" "x/main.go" "grpc.registration-gap" [("register", name)] role]
    reached (g "RegisterStatusServer") = [.registrations, .definitions] ∧
      reached (g "RegisterService") = [.registrations, .definitions] ∧
      reached (g "RegisterHealthServer") = [] ∧ reached (g "RegisterService" .test) = [] := by
  decide +kernel

/-- A handler from a function or a field matters to the definition of its own registration. -/
theorem handler_gap :
    let g (path : String) (at' : Nat) := without [14] one ++ [{ handler 40 "srv" path none "" at' with
      gap := true
      obs := ⟨"grpc.handler-gap", [⟨"register", ⟨at', 20⟩, "RegisterStatusServer"⟩]⟩ }]
    reached (g "north/main.go" 0) = [.definitions] ∧ reached (g "north/main.go" 500) = [] ∧
      reached (g "south/main.go" 0) = [] := by
  decide +kernel

theorem rpc_gap :
    let g (repo method : String) := one ++ [bad 40 repo "x.proto" "proto.rpc-gap" [("method", method)]]
    reached (g "api" "Check") = [.contract] ∧ reached (g "api" "Watch") = [] ∧
      reached (g "api" "heck") = [] ∧ reached (g "srv" "Check") = [] := by
  decide +kernel

/-- A client that is used in a way that the model does not follow hides nothing of the calls it reads. -/
theorem client_gap :
    reached (one ++ [bad 40 "shop" "cmd/main.go" "grpc.client-gap"
      [("constructor", "NewStatusClient")]]) = [] := by
  decide +kernel

/-- A skipped file matters where a chain could go on in it: generated code in the folder that the call
leads to, a `go.mod` of the shop, which could be above the file or declare the module, and any Go file for a
registration. It counts with each type that its model has, unsupported forms too. -/
theorem skipped_files :
    let skip (repo path : String) (types : List String) : List Question :=
      reached one [⟨repo, some path, some types, none⟩]
    let stubs := ["grpc.stub-method", "grpc.stub-gap", "grpc.stub-service"]
    let mods := ["go.module", "go.requirement", "go.replace"]
    let servers := ["grpc.registration", "grpc.registration-gap", "grpc.handler", "grpc.handler-gap",
      "go.method"]
    skip "api" "status/more.pb.go" stubs = [.operation, .contract, .registrations, .definitions] ∧
      skip "api" "other/more.pb.go" stubs = [] ∧
      skip "shop" "go.mod" mods = [.operation, .contract, .registrations, .definitions] ∧
      skip "x" "go.mod" mods = [] ∧
      skip "x" "a.go" servers = [.registrations, .definitions] ∧
      skip "x" "a.go" ["go.import"] = [] ∧
      skip "x" "a.go" ["grpc.client-call", "grpc.client-gap", "grpc.raw-call"] = [] ∧
      skip "api" "x.proto" ["proto.rpc", "proto.rpc-gap"] = [.contract] ∧
      skip "x" "x.proto" ["proto.rpc", "proto.rpc-gap"] = [] := by
  decide +kernel

/-- A Go file that was not read matters by the role that its path gives it. A test registers nothing and serves
nothing, and generated code can hold the method of a handler. A file of any role is as one of source. -/
theorem skipped_roles :
    let skip (role : Option Role) : List Question := reached one [⟨"srv", some "handler/a.go",
      some ["grpc.registration", "grpc.registration-gap", "grpc.handler", "grpc.handler-gap", "go.method"],
      role⟩]
    skip (some .test) = [] ∧ skip (some .example) = [] ∧ skip (some .generated) = [.definitions] ∧
      skip (some .source) = [.registrations, .definitions] ∧
      skip none = [.registrations, .definitions] := by
  decide +kernel

/-- A skipped `go.mod` of a module that the import is not of does not matter. -/
theorem skipped_other_module :
    let I := { inputs with
      mods := ⟨"far", "go.mod"⟩ :: inputs.mods
      release := fun m => if m = ⟨"far", "go.mod"⟩ then some "v9" else inputs.release m }
    let skip (ps : List Placed) := gapsAt (table I) (scan ps [⟨"far", some "go.mod", some ["go.module"], none⟩])
      .operation s
    skip (one ++ [require 40 "shop" "go.mod" "x.test/far" "v9"]) = [] ∧
      skip (one ++ [require 40 "shop" "go.mod" "x.test/api/status" "v9"]) ≠ [] := by
  decide +kernel

/-- An import says nothing about a name without a qualifier, so a `go.mod` does not matter to it. -/
theorem skipped_unqualified :
    let ps := one ++ [register 40 "api" "status/server.go" none,
      import_ 41 "api" "status/server.go" "x.test/a"]
    reached ps [⟨"api", some "go.mod", some ["go.requirement"], none⟩] = [] := by
  decide +kernel

/-- Every gap type of the trace's models is one that each step names or waives (`table_ok`). A gap is
never the subject of a question. -/
theorem gap_types :
    (table inputs).gapTypes = ["grpc.client-gap", "grpc.stub-gap", "grpc.registration-gap",
        "grpc.handler-gap", "proto.rpc-gap", "grpc.connection-gap", "deploy.binding-gap"] ∧
      (table inputs).asks .operation { s with gap := true } = false := by
  decide +kernel

/-! ## The clients of a file -/

/-- The clients that the import `i` leads to. -/
def clientsOf (I : Inputs) (ps : List Placed) (i : Placed) : List (List Nat) :=
  (chainsAt ps I.toClient i).map ids

/-- A file that gets its client from another function, a field or a parameter has the import and no call.
The import leads to the method. One of another package leads to none, and nothing else starts a chain. -/
theorem clients_without_a_call :
    let ps := without [0]
    let i := import_ 1 "shop" "cmd/main.go" "x.test/api/status" (some "pb")
    clientsOf inputs ps i = [[1, 2, 3, 4]] ∧
      clientsOf inputs (import_ 40 "shop" "cmd/main.go" "x.test/api/status" :: ps)
        (import_ 40 "shop" "cmd/main.go" "x.test/api/status") = [[40, 2, 3, 4]] ∧
      clientsOf inputs ps (import_ 40 "shop" "cmd/main.go" "x.test/api") = [] ∧
      clientsOf inputs ps (import_ 40 "shop" "cmd/main.go" "context") = [] ∧ clientsOf inputs base s = [] := by
  decide +kernel

/-- An import leads nowhere without the generated code, its module or the line of the `go.mod`, and with
another release than the required one. So no client is no sign that the file makes no call. -/
theorem clients_need_the_scan :
    let i := import_ 1 "shop" "cmd/main.go" "x.test/api/status" (some "pb")
    (∀ n ∈ [2, 3, 4], clientsOf inputs (without [n]) i = []) ∧
      clientsOf { inputs with release := fun _ => none } base i = [] := by
  decide +kernel

/-! ## Withdrawal -/

/-- Without one observation the answers are those that did not use it. With the requirement of the shop
gone, nothing is left. -/
theorem withdrawn :
    values inputs (without [13]) .registrations = [.registration 20 none] ∧
      values inputs (without [22]) .definitions = [.definition "srv/handler.North.Check"] ∧
      ∀ q ∈ [.operation, .contract, .registrations, .definitions], values inputs (without [2]) q = [] := by
  decide +kernel

end Mitos.Rules.Grpc.Examples
