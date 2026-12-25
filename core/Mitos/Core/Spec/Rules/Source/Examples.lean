module

public import Mitos.Core.Spec.Rules.Source.Theorems
public import Mitos.Core.Spec.Rules.Binding.Examples

@[expose] public section

/-!
# Examples of the source of a target

The shop, the generated code and the two servers are those of `Mitos.Core.Spec.Rules.Grpc.Examples`. Here
the shop's program `checkout` dials `STATUS_ADDR`, each server is a program of its own, and the repository
`deploy` points the shop to `north` in `prod` and to `south` in `stage`. All names are invented. Most
cases change one thing in `base`. The numbers in an answer are the ids of its observations.
-/

namespace Mitos.Rules.Source.Examples

open Run (Placed)
open Grpc (Inputs)
open Grpc.Examples (seen module_ import_ register handler method scan inputs s op)
open Binding.Examples (connection workload binding)

def main_ (id : Nat) (repo path : String) : Placed := seen id repo path "go.main" [("package", "main")]

/-- The program of the shop, and those of the two servers. -/
def programs : List Placed :=
  [connection 30 "STATUS_ADDR" 0 "cmd/main.go", main_ 31 "shop" "cmd/main.go",
    module_ 32 "shop" "go.mod" "x.test/shop", main_ 33 "srv" "north/main.go", main_ 34 "srv" "south/main.go"]

def shopProgram : String := "x.test/shop/cmd"
def northProgram : String := "x.test/srv/north"
def southProgram : String := "x.test/srv/south"

def prod : List Placed :=
  [workload 40 "prod" "checkout" shopProgram, binding 41 "prod" "checkout" "STATUS_ADDR" "north",
    workload 42 "prod" "north" northProgram, workload 43 "prod" "south" southProgram]

def stage : List Placed :=
  [workload 50 "stage" "checkout" shopProgram, binding 51 "stage" "checkout" "STATUS_ADDR" "south",
    workload 52 "stage" "south" southProgram]

def base : List Placed := Grpc.Examples.base ++ programs ++ prod ++ stage

def without (is : List Nat) (ps : List Placed := base) : List Placed := ps.filter fun p => !is.contains p.id

def answers (ps : List Placed) (env : String := "prod") (s : Placed := s) (I : Inputs := inputs) :
    List (List Nat × Value) :=
  (derivations (table I) ps (.source env) s).map fun d => (d.key.support, d.value)

def values (ps : List Placed) (env : String := "prod") (s : Placed := s) (I : Inputs := inputs) :
    List Value :=
  (answers ps env s I).map (·.2)

/-- What is open, with the types that are wanted next. -/
def openItems (ps : List Placed) (env : String := "prod") (I : Inputs := inputs) :
    List (List Nat × List String) :=
  (unlinkedAt (table I) ps (.source env) s).map fun x => (x.support, x.wants)

def gaps (ps : List Placed) (skipped : List Skip := []) (env : String := "prod") : List Gap :=
  gapsAt (table inputs) (scan ps skipped) (.source env) s

/-- The question has an answer that is confirmed when no AI is behind it. -/
def Sure (ps : List Placed) (q : Question := .source "prod") (I : Inputs := inputs) (T : Table := table I) :
    Prop :=
  Supported T (scan ps) q s ∧ derivations T ps q s ≠ []

instance (ps : List Placed) (q : Question) (I : Inputs) (T : Table) : Decidable (Sure ps q I T) := by
  unfold Sure; infer_instance

def north : Value := .source northProgram "srv/handler.North.Check"
def south : Value := .source southProgram "srv/south.South.Check"

/-! ## Sources -/

theorem base_wellFormed : (scan base).WellFormed := by decide +kernel

/-- The environment selects the server, and the support shows every step on both sides of it. The key names
the environment, and how the server names the generated function and its handler. -/
theorem base_answers :
    answers base = [([0, 30, 31, 32, 40, 41, 42, 1, 2, 3, 4, 12, 13, 11, 3, 5, 4, 33, 10, 14, 15, 10, 10, 16],
        north)] ∧
      answers base "stage" =
        [([0, 30, 31, 32, 50, 51, 52, 1, 2, 3, 4, 20, 21, 11, 3, 5, 4, 34, 10, 22, 23], south)] ∧
      (derivations (table inputs) base (.source "stage") s).map (fun d => (d.key.rule, d.key.param)) =
        [("trace.source", ["stage", "qualified", "unqualified"])] := by
  decide +kernel

/-- Both are sure, though the call has two servers, and so no one registration or definition. -/
theorem base_status :
    Sure base ∧ Sure base (.source "stage") ∧ Sure base (.destination "prod") ∧ Sure base .operation ∧
      ¬ Sure base .registrations ∧ ¬ Sure base .definitions := by
  decide +kernel

/-- An environment that no file has gives no source, and says what is missing. -/
theorem other_environment :
    answers base "dev" = [] ∧ (stopsAt (table inputs) base (.source "dev") s).map (·.wants) =
      [["deploy.workload"], ["deploy.workload"], ["deploy.workload"], ["deploy.workload"]] := by
  decide +kernel

/-- Two servers with one handler are two programs, so the environments still differ. -/
theorem shared_handler :
    let ps := without [22, 23] ++ [handler 60 "srv" "south/main.go" (some "h") "North",
      import_ 61 "srv" "south/main.go" "x.test/srv/handler" (some "h")]
    values ps = [north] ∧ values ps "stage" = [.source southProgram "srv/handler.North.Check"] ∧
      Sure ps ∧ Sure ps (.source "stage") ∧ Sure ps .definitions := by
  decide +kernel

/-! ## Targets -/

/-- The target stays when its program or its server is gone, and the other server is not put in its
place. -/
theorem no_selected_server :
    (∀ i ∈ [42, 12, 33], values (without [i]) = [] ∧ Sure (without [i]) (.destination "prod")) ∧
      openItems (without [42]) = [([0, 30, 31, 32, 40, 41], ["deploy.workload"])] ∧
      (openItems (without [12])).map (·.1) = [[0, 30, 31, 32, 40, 41, 42]] ∧
      (∀ i ∈ [42, 12, 33], values (without [i]) "stage" = [south]) := by
  decide +kernel

/-- A second target without source: there is one path to source, and it is not sure. The open item names the
binding of the other one. -/
theorem conflicting_target :
    let ps := base ++ [binding 60 "prod" "checkout" "STATUS_ADDR" "west"]
    values ps = [north] ∧ ¬ Sure ps (.destination "prod") ∧ ¬ Sure ps ∧ Sure ps (.source "stage") ∧
      openItems ps = [([0, 30, 31, 32, 40, 60], ["deploy.workload"])] := by
  decide +kernel

/-- Two bindings to one target are two supports. Without one of them the other stands. -/
theorem duplicate_binding :
    let ps := base ++ [binding 60 "prod" "checkout" "STATUS_ADDR" "north"]
    values ps = [north, north] ∧ Sure ps ∧
      (answers (without [41] ps)).map (fun x => (x.1[5]?, x.2)) = [(some 60, north)] ∧
      answers (without [41, 60] ps) = [] := by
  decide +kernel

/-- What a workload of another environment or name runs does not count. -/
theorem other_workloads :
    let run (env name : String) := values (without [42] ++ [workload 60 env name northProgram])
    run "prod" "north" = [north] ∧ run "stage" "north" = [] ∧ run "prod" "northern" = [] := by
  decide +kernel

/-- A target with two programs can be either. One with a server gives an answer that is not sure, and two
with servers compete. -/
theorem two_programs :
    let also (program : String) := base ++ [workload 60 "prod" "north" program]
    values (also "x.test/srv/proxy") = [north] ∧ ¬ Sure (also "x.test/srv/proxy") ∧
      (openItems (also "x.test/srv/proxy")).map (·.1) = [[0, 30, 31, 32, 40, 41, 60]] ∧
      values (also southProgram) = [south, north] ∧ ¬ Sure (also southProgram) ∧ Sure (also northProgram) := by
  decide +kernel

/-- Only another repository says what the target runs. It can mean another workload of that name, so its
answer is not sure. -/
theorem lent_program :
    let ps := without [42] ++ [workload 60 "prod" "north" northProgram "other"]
    values ps = [north] ∧ openItems ps = [([0, 30, 31, 32, 40, 41], ["deploy.workload"])] ∧ ¬ Sure ps ∧
      Sure (ps ++ [workload 42 "prod" "north" northProgram]) ∧
      ¬ Sure (base ++ [workload 60 "prod" "north" "x.test/other" "other"]) := by
  decide +kernel

/-! ## Servers -/

/-- A library that registers the service can be part of the program of the target, whatever else that
program registers. A test, an example and generated code register nothing. -/
theorem library_registration :
    let library (path : String) := base ++ [register 60 "srv" path (some "pb"),
      import_ 61 "srv" path "x.test/api/status" (some "pb"), handler 62 "srv" path none "L",
      method 63 "srv" "serve/l.go" "serve" "L"]
    let ps := library "serve/serve.go"
    values ps = [north] ∧ (openItems ps).map (·.2) = [["go.main"]] ∧ ¬ Sure ps ∧
      ¬ Sure ps (.source "stage") ∧ Sure ps (.destination "prod") ∧
      Sure (ps ++ [main_ 64 "srv" "serve/serve.go"]) ∧
      ∀ role ∈ [Role.test, .example, .generated],
        Sure (ps.map fun p => if p.id = 60 then { p with role } else p) := by
  decide +kernel

/-- So can a registration in a main package whose module is not known. -/
theorem unknown_module :
    let ps := base ++ [register 60 "far" "main.go" none, main_ 61 "far" "main.go",
      Grpc.Examples.service 62 "far" "x.pb.go", Grpc.Examples.stub 63 "far" "x.pb.go",
      handler 64 "far" "main.go" none "F", method 65 "far" "f.go" "main" "F"]
    values ps = [north] ∧ (openItems ps).map (·.2) = [["go.module"]] ∧ ¬ Sure ps := by
  decide +kernel

/-- The program is that of the registration's own file, in the module above it. -/
theorem other_program :
    let run (program : String) := values (without [42] ++ [workload 60 "prod" "north" program])
    run "x.test/srv" = [] ∧ run "x.test/srv/north/cmd" = [] ∧ run "north" = [] ∧
      run "x.test/shop/north" = [] ∧
      values (without [33] ++ [main_ 60 "srv" "north/other.go"]) = [] ∧
      values base "prod" s { inputs with mods := ⟨"srv", "north/go.mod"⟩ :: inputs.mods } = [] := by
  decide +kernel

/-- The program of the target has two servers for the service. Each gives its definition. -/
theorem two_servers :
    let ps := base ++ [register 60 "srv" "north/main.go" (some "statuspb") 500,
      handler 61 "srv" "north/main.go" none "Main" 500, method 62 "srv" "north/check.go" "main" "Main"]
    values ps = [.source northProgram "srv/north.Main.Check", north] ∧ ¬ Sure ps ∧
      Sure ps (.source "stage") := by
  decide +kernel

/-- A server that nothing links, and a handler whose method is not found, keep the source open. That holds
for a server that the target does not run too, because an open item of `definitions` is one here. -/
theorem open_servers :
    (∀ i ∈ [16, 15, 21, 23], ¬ Sure (without [i])) ∧
      values (without [16]) = [] ∧ values (without [21]) = [north] ∧
      openItems (without [21]) = [([0, 1, 2, 3, 4, 20], ["grpc.stub-service", "go.import"])] := by
  decide +kernel

/-! ## The call -/

/-- The source rests on the operation and its contract. -/
theorem contract_missing :
    values (without [6]) = [north] ∧ ¬ Sure (without [6]) ∧ Sure (without [6]) (.destination "prod") := by
  decide +kernel

/-- Without the operation there is a target and no source. A raw call names none, and a call in a test is
not followed. -/
theorem no_operation :
    let raw := seen 60 "shop" "cmd/main.go" "grpc.raw-call"
      [("package", "pb"), ("constructor", "NewStatusClient"), ("method", "Check"), ("receiver", "conn")]
    let conn := { connection 61 "STATUS_ADDR" 0 "cmd/main.go" with
      obs := ⟨"grpc.connection", [⟨"key", ⟨540, 11⟩, "STATUS_ADDR"⟩, ⟨"use", ⟨60, 4⟩, "conn"⟩]⟩ }
    let ps := base ++ [raw, conn]
    let of (q : Question) (s : Placed) := (derivations (table inputs) ps q s).map (·.value)
    of (.destination "prod") raw = [.destination "prod" "north"] ∧ of (.source "prod") raw = [] ∧
      (table inputs).asks (.source "prod") raw = true ∧ unlinkedAt (table inputs) ps (.source "prod") raw = [] ∧
      of (.source "prod") { s with role := .test } = [] ∧ values (without [4]) = [] ∧
      Sure (without [4]) (.destination "prod") := by
  decide +kernel

/-! ## An AI's word -/

/-- It can open an item, and closes none. -/
theorem ai_word :
    let ai (p : Placed) : Placed := { p with origin := .ai "m" }
    let target := without [42] ++ [ai (workload 42 "prod" "north" northProgram)]
    let server := without [33] ++ [ai (main_ 33 "srv" "north/main.go")]
    values target = [north] ∧ ¬ Sure target ∧ values server = [north] ∧ ¬ Sure server ∧
      ¬ Sure (base ++ [ai (workload 60 "prod" "north" "x.test/other")]) ∧
      ¬ Sure (base ++ [ai (register 60 "far" "main.go" none)]) := by
  decide +kernel

/-! ## Forms and files that are not read -/

def bad (fields : List (String × String)) : Placed :=
  seen 60 "deploy" "x.yaml" "deploy.binding-gap" (fields ++ [("at", "x")]) none .source true

/-- What a deployment file that is not read hides from the step of the target alone, when nothing else in
its way is unknown: the program of that workload in that environment. An item with a key hides none. -/
theorem target_gap :
    let c := [s, connection 30 "STATUS_ADDR", main_ 31 "shop" "x", main_ 32 "shop" "x",
      workload 40 "prod" "checkout" shopProgram, binding 41 "prod" "checkout" "STATUS_ADDR" "north"]
    let hidden (fields : List (String × String)) := (targetStep "prod").gapped c (bad fields)
    hidden [] = true ∧ hidden [("environment", "prod"), ("workload", "north")] = true ∧
      hidden [("environment", "stage"), ("workload", "north")] = false ∧
      hidden [("environment", "prod"), ("workload", "south")] = false ∧
      hidden [("environment", "prod"), ("workload", "north"), ("key", "STATUS_ADDR")] = false := by
  decide +kernel

/-- What a gap of a target or of a server keeps open, by the environment and the service. -/
theorem gaps_reach :
    let reached (g : Placed) (env : String := "prod") := gaps (base ++ [g]) [] env = [.form 60]
    let server (register : String) := seen 60 "far" "main.go" "grpc.registration-gap" [("register", register)]
      none .source true
    reached (bad []) ∧ reached (bad [("environment", "prod"), ("workload", "north")]) ∧
      ¬ reached (bad [("environment", "prod"), ("workload", "north")]) "stage" ∧
      reached (server "RegisterStatusServer") ∧ reached (server "RegisterService") ∧
      ¬ reached (server "RegisterHealthServer") := by
  decide +kernel

/-- A file that is not read counts where a chain could go on in it: the file of any server, a `go.mod` that
could be above it, the package of the target's handler, and any deployment file. -/
theorem skipped_files :
    let skip (repo path : String) (types : List String) : Bool :=
      gaps base [⟨repo, some path, some types, none⟩] ≠ []
    skip "far" "x.yaml" ["deploy.workload"] ∧ skip "srv" "north/main.go" ["go.main"] ∧
      skip "srv" "south/main.go" ["go.main"] ∧ ¬ skip "srv" "north/other.go" ["go.main"] ∧
      skip "srv" "north/go.mod" ["go.module"] ∧ ¬ skip "far" "go.mod" ["go.module"] ∧
      skip "srv" "handler/more.go" ["go.method"] ∧
      ¬ skip "srv" "south/more.go" ["go.method"] := by
  decide +kernel

/-! ## What the rows need -/

/-- Without the relation to the target, or to the operation and its contract, or without any one of the open
items, an answer that can be wrong looks sure. -/
theorem weakened :
    let T := table inputs
    let unrest (qs : List Question) : Table :=
      { T with restsOn := fun q' => (T.restsOn q').filter (q' ≠ .source "prod" || · ∉ qs) }
    let undebt (k : Nat) : Table := { T with
      debts := fun q => if q = .source "prod" then (T.debts q).eraseIdx k else T.debts q }
    let sure (T : Table) (ps : List Placed) : Bool := decide (Sure ps (.source "prod") inputs T)
    -- A second workload of the shop's program has no address, and a second stub sends another name.
    let canary := base ++ [workload 60 "prod" "canary" shopProgram]
    let wires := base ++ [Grpc.Examples.stub 60 "api" "status/more.pb.go" Grpc.Examples.forked]
    -- Another server in the package of the generated code, and one in that of `north`.
    let inApi := base ++ [register 60 "api" "status/serve.go" none, handler 61 "api" "status/serve.go" none "Z"]
    let inNorth := base ++ [register 60 "srv" "north/two.go" (some "pb"), main_ 61 "srv" "north/two.go"]
    let linked := [import_ 62 "srv" "north/two.go" "x.test/api/status" (some "pb"),
      handler 63 "srv" "north/two.go" none "Z"]
    let open_ : List (List Placed) := [inNorth, inApi ++ [main_ 62 "api" "status/serve.go"], inNorth ++ linked,
      without [42] ++ [workload 60 "prod" "north" northProgram "other"],
      base ++ [workload 60 "prod" "north" "x.test/srv/proxy"],
      inApi ++ [method 62 "api" "status/z.go" "statuspb" "Z"], without [34]]
    sure (unrest [.destination "prod"]) canary ∧ ¬ sure T canary ∧
      sure (unrest [.operation, .contract]) wires ∧ ¬ sure T wires ∧ (T.debts (.source "prod")).length = open_.length ∧
      ∀ x ∈ open_.zipIdx, sure (undebt x.2) x.1 ∧ ¬ sure T x.1 := by
  decide +kernel

/-- Without any one observation of its support the answer is gone, and no other one appears. -/
theorem withdrawn :
    ∀ i ∈ [30, 31, 32, 40, 41, 42, 1, 2, 3, 4, 12, 13, 11, 5, 33, 10, 14, 15, 16], values (without [i]) = [] := by
  decide +kernel

end Mitos.Rules.Source.Examples
