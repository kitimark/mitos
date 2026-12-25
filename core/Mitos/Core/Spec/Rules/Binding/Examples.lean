module

public import Mitos.Core.Spec.Rules.Binding.Theorems
public import Mitos.Core.Spec.Rules.Grpc.Examples

@[expose] public section

/-!
# Examples of the target of a call

A shop's program `checkout` makes two calls on two connections. The repository `deploy` says what runs in
`prod` and in `stage`, and where each variable points. All names are invented. Most cases change one thing in
`base`, and say what the question of a target answers then. The numbers in an answer are the ids of
its observations.
-/

namespace Mitos.Rules.Binding.Examples

open Run (Placed)
open Grpc (Inputs step)
open Grpc.Examples (seen module_ scan)

def main' : String := "cmd/checkout/main.go"

/-- A call whose client is made by the constructor at byte `at' + 20`. -/
def call (id : Nat) (at' : Nat := 0) (path : String := main') (role : Role := .source) : Placed :=
  seen id "shop" path "grpc.client-call"
    [("package", "pb"), ("constructor", "NewStatusClient"), ("method", "Check")] none role false at'

/-- The connection that the constructor at byte `at' + 20` takes. Every one has the same name. -/
def connection (id : Nat) (key : String) (at' : Nat := 0) (path : String := main') : Placed :=
  { seen id "shop" path "grpc.connection" [] with
    obs := ⟨"grpc.connection", [⟨"dial", ⟨at' + 500, 9⟩, "NewClient"⟩, ⟨"conn", ⟨at' + 520, 4⟩, "conn"⟩,
      ⟨"key", ⟨at' + 540, key.utf8ByteSize⟩, key⟩, ⟨"constructor", ⟨at' + 20, 15⟩, "NewStatusClient"⟩,
      ⟨"use", ⟨at' + 36, 4⟩, "conn"⟩]⟩ }

def main_ (id : Nat) (path : String := main') : Placed := seen id "shop" path "go.main" [("package", "main")]

def workload (id : Nat) (env name program : String) (repo : String := "deploy") : Placed :=
  seen id repo (env ++ "/" ++ name ++ ".yaml") "deploy.workload"
    [("environment", env), ("workload", name), ("program", program)]

def binding (id : Nat) (env name key service : String) (repo : String := "deploy") : Placed :=
  seen id repo (env ++ "/" ++ name ++ "-env.yaml") "deploy.binding"
    [("environment", env), ("workload", name), ("key", key), ("service", service)]

def program : String := "x.test/shop/cmd/checkout"

/-- Two calls, their two connections, and the program that they are part of. -/
def shop : List Placed :=
  [call 0, connection 1 "STATUS_ADDR", main_ 2, module_ 3 "shop" "go.mod" "x.test/shop",
    call 4 1000, connection 5 "AUDIT_ADDR" 1000]

/-- `billing` has a binding of the same variable, and runs another program. -/
def prod : List Placed :=
  [workload 10 "prod" "checkout" program, binding 11 "prod" "checkout" "STATUS_ADDR" "north",
    binding 12 "prod" "checkout" "AUDIT_ADDR" "south",
    workload 13 "prod" "billing" "x.test/shop/cmd/billing", binding 14 "prod" "billing" "STATUS_ADDR" "west"]

def stage : List Placed :=
  [workload 20 "stage" "checkout" program, binding 21 "stage" "checkout" "STATUS_ADDR" "south",
    binding 22 "stage" "checkout" "AUDIT_ADDR" "south"]

def base : List Placed := shop ++ prod ++ stage

def inputs : Inputs where
  mods := [⟨"shop", "go.mod"⟩]

/-- The call that every case asks about, and the other one. -/
def s : Placed := call 0
def t : Placed := call 4 1000

def without (is : List Nat) (ps : List Placed := base) : List Placed := ps.filter fun p => !is.contains p.id

def answers (ps : List Placed) (env : String := "prod") (s : Placed := s) (I : Inputs := inputs) :
    List (List Nat × Value) :=
  (derivations (table I) ps (.destination env) s).map fun d => (d.key.support, d.value)

/-- The services that the answers name. -/
def services (ps : List Placed) (env : String := "prod") (s : Placed := s) (I : Inputs := inputs) :
    List String :=
  (answers ps env s I).filterMap fun a => match a.2 with
    | .destination e x => if e = env then some x else none
    | _ => none

def openItems (ps : List Placed) (env : String := "prod") : List (List Nat) :=
  (unlinkedAt (table inputs) ps (.destination env) s).map (·.support)

def gaps (ps : List Placed) (skipped : List Skip := []) (env : String := "prod") : List Gap :=
  gapsAt (table inputs) (scan ps skipped) (.destination env) s

/-- The question has an answer that is confirmed when no AI is behind it. -/
def Sure (ps : List Placed) (env : String := "prod") (s : Placed := s) : Prop :=
  Supported (table inputs) (scan ps) (.destination env) s ∧ services ps env s ≠ []

instance (ps : List Placed) (env : String) (s : Placed) : Decidable (Sure ps env s) := by
  unfold Sure; infer_instance

/-! ## Targets -/

theorem base_wellFormed : (scan base).WellFormed := by decide +kernel

/-- The environment decides, and so does the connection. The variable of `billing` answers nothing. -/
theorem base_answers :
    answers base = [([0, 1, 2, 3, 10, 11], .destination "prod" "north")] ∧
      answers base "stage" = [([0, 1, 2, 3, 20, 21], .destination "stage" "south")] ∧
      answers base "prod" t = [([4, 5, 2, 3, 10, 12], .destination "prod" "south")] ∧
      Sure base ∧ Sure base "stage" ∧ Sure base "prod" t := by
  decide +kernel

/-- An environment that no file has gives no answer, and says what is missing. -/
theorem other_environment :
    services base "dev" = [] ∧ stopsAt (table inputs) base (.destination "dev") s =
      [⟨"trace.destination", ["dev"], [0, 1, 2, 3], ["deploy.workload"]⟩] := by
  decide +kernel

/-- A call that names its operation by hand has a target, by the receiver. Nothing says what a call with
no receiver is made on. -/
theorem raw_call :
    let raw (fields : List (String × String)) := seen 40 "shop" main' "grpc.raw-call" fields
    let conn := { connection 41 "STATUS_ADDR" with
      obs := ⟨"grpc.connection", [⟨"key", ⟨540, 11⟩, "STATUS_ADDR"⟩, ⟨"use", ⟨0, 4⟩, "conn"⟩]⟩ }
    let ps (fields : List (String × String)) := base ++ [raw fields, conn]
    let named := [("receiver", "conn"), ("call", "Invoke")]
    answers (ps named) "prod" (raw named) = [([40, 41, 2, 3, 10, 11], .destination "prod" "north")] ∧
      Sure (ps named) "prod" (raw named) ∧
      derivations (table inputs) (ps named) .operation (raw named) = [] ∧
      services (ps [("call", "Invoke")]) "prod" (raw [("call", "Invoke")]) = [] := by
  decide +kernel

/-- Two equal bindings are two supports of one service. Without one of them the other stands. -/
theorem duplicate_binding :
    let ps := base ++ [binding 40 "prod" "checkout" "STATUS_ADDR" "north"]
    answers ps = [([0, 1, 2, 3, 10, 11], .destination "prod" "north"),
        ([0, 1, 2, 3, 10, 40], .destination "prod" "north")] ∧ Sure ps ∧
      answers (without [11] ps) = [([0, 1, 2, 3, 10, 40], .destination "prod" "north")] := by
  decide +kernel

/-- Two services compete, though nothing in the scan implements either. -/
theorem conflicting_binding :
    let ps := base ++ [binding 40 "prod" "checkout" "STATUS_ADDR" "west"]
    services ps = ["north", "west"] ∧ ¬ Sure ps ∧ Sure ps "stage" := by
  decide +kernel

/-- One name means one environment in every repository, so a binding from another one competes too. -/
theorem two_repositories :
    let ps := base ++ [binding 40 "prod" "checkout" "STATUS_ADDR" "west" "other"]
    services ps = ["north", "west"] ∧ ¬ Sure ps := by
  decide +kernel

/-! ## What is missing -/

/-- Without the binding there is no answer, and the workload is an open item. The variable of another
workload, another variable, and the same one in another environment do not stand in for it. -/
theorem no_binding :
    services (without [11]) = [] ∧ openItems (without [11]) = [[0, 1, 2, 3, 10]] ∧
      openItems base = [] ∧ Sure (without [11]) "stage" := by
  decide +kernel

/-- A binding that names no service is none. -/
theorem no_service :
    let b := binding 40 "prod" "checkout" "STATUS_ADDR" "north"
    let ps := without [11] ++ [{ b with obs.fields := b.obs.fields.dropLast }]
    answers ps = [] ∧ openItems ps = [[0, 1, 2, 3, 10]] := by
  decide +kernel

/-- Without the program of the workload there is no answer, and its binding is an open item. -/
theorem no_workload :
    services (without [10]) = [] ∧ openItems (without [10]) = [[0, 1, 2, 3, 11]] := by
  decide +kernel

/-- A second workload has the variable, and no file says what it runs. It can be this program, so the answer
is not sure. Once a file of its repository gives it another program, the answer is. -/
theorem unplaced_binding :
    let ps := base ++ [binding 40 "prod" "canary" "STATUS_ADDR" "west"]
    services ps = ["north"] ∧ openItems ps = [[0, 1, 2, 3, 40]] ∧ ¬ Sure ps ∧ Sure ps "stage" ∧
      Sure ps "prod" t ∧ Sure (ps ++ [workload 41 "prod" "canary" "y.test/x"]) ∧
      ¬ Sure (ps ++ [workload 41 "stage" "canary" "y.test/x"]) ∧
      ¬ Sure (ps ++ [workload 41 "prod" "canary" "y.test/x" "other"]) ∧
      ¬ Sure (ps ++ [{ workload 41 "prod" "canary" "" with obs.fields := (workload 41 "prod" "canary" "").obs.fields.dropLast }]) ∧
      services (ps ++ [workload 41 "prod" "canary" program]) = ["north", "west"] := by
  decide +kernel

/-- A second workload of the program has to say where the variable points too. If it does not, the answer
of the first is not sure. -/
theorem unbound_workload :
    let ps := base ++ [workload 40 "prod" "canary" program]
    services ps = ["north"] ∧ openItems ps = [[0, 1, 2, 3, 40]] ∧ ¬ Sure ps ∧ Sure ps "stage" ∧
      Sure (ps ++ [binding 41 "prod" "canary" "STATUS_ADDR" "north"]) ∧
      services (ps ++ [binding 41 "prod" "canary" "STATUS_ADDR" "west"]) = ["north", "west"] := by
  decide +kernel

/-- What is not reported: a second workload without the variable, whose program no file gives. The answer
stays sure, though with that program it would not be. -/
theorem unknown_workload :
    let ps := base ++ [binding 40 "prod" "canary" "AUDIT_ADDR" "south"]
    Sure ps ∧ ¬ Sure (ps ++ [workload 41 "prod" "canary" program]) := by
  decide +kernel

/-- Two repositories use one name for two workloads. The binding of the other one answers, and does not settle
that the first has none, whether or not a file says what the other runs. -/
theorem lent_binding :
    let ps := without [11] ++ [binding 41 "prod" "checkout" "STATUS_ADDR" "west" "other"]
    let named := ps ++ [workload 40 "prod" "checkout" "y.test/checkout" "other"]
    services ps = ["west"] ∧ openItems ps = [[0, 1, 2, 3, 10], [0, 1, 2, 3, 41]] ∧ ¬ Sure ps ∧
      services named = ["west"] ∧ openItems named = [[0, 1, 2, 3, 10]] ∧ ¬ Sure named := by
  decide +kernel

/-- With a binding of its own, each workload is settled, and the services compete. -/
theorem same_name :
    let other (service : String) := base ++ [workload 40 "prod" "checkout" "y.test/checkout" "other",
      binding 41 "prod" "checkout" "STATUS_ADDR" service "other"]
    Sure (other "north") ∧ services (other "west") = ["north", "west"] ∧ ¬ Sure (other "west") := by
  decide +kernel

/-- One repository gives a workload two programs, so its binding can be meant for either. In another
environment the name says nothing. -/
theorem two_programs :
    let other (env : String) := base ++ [workload 40 env "checkout" "y.test/checkout"]
    services (other "prod") = ["north"] ∧ openItems (other "prod") = [[0, 1, 2, 3, 10, 40]] ∧
      ¬ Sure (other "prod") ∧ Sure (other "stage") := by
  decide +kernel

/-- An AI's word can open an item, and closes none. -/
theorem ai_word :
    let ai (p : Placed) : Placed := { p with origin := .ai "m" }
    let bound := without [11] ++ [ai (binding 40 "prod" "checkout" "STATUS_ADDR" "north")]
    services bound = ["north"] ∧ openItems bound = [[0, 1, 2, 3, 10]] ∧ ¬ Sure bound ∧
      ¬ Sure (base ++ [binding 40 "prod" "canary" "STATUS_ADDR" "west",
        ai (workload 41 "prod" "canary" "y.test/x")]) ∧
      ¬ Sure (base ++ [ai (workload 40 "prod" "canary" program)]) ∧
      ¬ Sure (base ++ [ai (workload 40 "prod" "checkout" "y.test/x")]) := by
  decide +kernel

/-! ## The connection -/

/-- The connection is the one that the constructor takes, in the same file. The name of its variable does
not count, and neither does one that has no such place. -/
theorem other_connection :
    let with' (p : Placed) := services (without [1] ++ [p])
    with' (connection 40 "STATUS_ADDR" 7) = [] ∧
      with' (connection 40 "STATUS_ADDR" 0 "cmd/checkout/x.go") = [] ∧
      with' { connection 40 "STATUS_ADDR" with repo := "deploy" } = [] ∧
      onCall (seen 0 "a" "b" "grpc.client-call" []) (seen 1 "a" "b" "grpc.connection" []) = false ∧
      onCall (seen 0 "a" "b" "grpc.raw-call" []) (seen 1 "a" "b" "grpc.connection" []) = false := by
  decide +kernel

/-- An address that is not read from the environment is a gap of its own call, and gives no answer. -/
theorem connection_gap :
    let gap (at' : Nat) (path : String := main') : Placed := { connection 40 "" at' path with
      gap := true
      obs := ⟨"grpc.connection-gap", [⟨"constructor", ⟨at' + 20, 15⟩, "NewStatusClient"⟩,
        ⟨"use", ⟨at' + 36, 4⟩, "conn"⟩]⟩ }
    services (without [1] ++ [gap 0]) = [] ∧ gaps (without [1] ++ [gap 0]) = [.form 40] ∧
      gaps (base ++ [gap 1000]) = [] ∧ gaps (base ++ [gap 0 "cmd/checkout/x.go"]) = [] := by
  decide +kernel

/-! ## The program -/

/-- A library is no program, though its folder has the path of one. -/
theorem library :
    services (without [2]) = [] ∧ services (without [2] ++ [main_ 40 "cmd/checkout/x.go"]) = [] ∧
      stopsAt (table inputs) (without [2]) (.destination "prod") s =
        [⟨"trace.destination", ["prod"], [0, 1], ["go.main"]⟩] := by
  decide +kernel

/-- A call in a test, an example or generated code gets no answer, and is not left out. -/
theorem other_roles :
    ∀ role ∈ [Role.test, .example, .generated, .vendored, .fixture],
      services base "prod" (call 0 0 main' role) = [] ∧
      (table inputs).asks (.destination "prod") (call 0 0 main' role) = true := by
  decide +kernel

/-- The program is the module's path and the folder of the file below it, all of both. -/
theorem programs :
    let run (program module path : String) :=
      services ([call 0 0 path, connection 1 "STATUS_ADDR" 0 path, main_ 2 path, module_ 3 "shop" "go.mod" module,
        workload 10 "prod" "checkout" program, binding 11 "prod" "checkout" "STATUS_ADDR" "north"])
        "prod" (call 0 0 path)
    run "x.test/shop" "x.test/shop" "main.go" = ["north"] ∧
      run "x.test/shop/v2/cmd/a" "x.test/shop/v2" "cmd/a/main.go" = ["north"] ∧
      run "x.test/shop/cmd" "x.test/shop" "cmd/checkout/main.go" = [] ∧
      run "x.test/shop/cmd/checkout/x" "x.test/shop" "cmd/checkout/main.go" = [] ∧
      run "x.test/shopcmd/checkout" "x.test/shop" "cmd/checkout/main.go" = [] ∧
      run "cmd/checkout" "x.test/shop" "cmd/checkout/main.go" = [] := by
  decide +kernel

/-- The module is that of the nearest `go.mod`, read or not. -/
theorem nested_module :
    let I : Inputs := { mods := ⟨"shop", "cmd/go.mod"⟩ :: inputs.mods }
    let inner := module_ 40 "shop" "cmd/go.mod" "x.test/tools"
    services base "prod" s I = [] ∧ services (base ++ [inner]) "prod" s I = [] ∧
      services (base ++ [inner, workload 41 "prod" "tools" "x.test/tools/checkout",
        binding 42 "prod" "tools" "STATUS_ADDR" "east"]) "prod" s I = ["east"] ∧
      services base "prod" s { mods := ⟨"deploy", "cmd/go.mod"⟩ :: inputs.mods } = ["north"] := by
  decide +kernel

/-! ## Forms and files that are not read -/

def bad (fields : List (String × String)) : Placed :=
  seen 40 "deploy" "x.yaml" "deploy.binding-gap" (fields ++ [("at", "x")]) none .source true

/-- One item that is not read counts for its own variable and environment, whatever its workload, because no
rule can tell whether a file gives that workload's program. The rest of its file is read, so it hides no
other variable and no program. -/
theorem item_gap :
    let reached (env name key : String) :=
      gaps (base ++ [bad [("environment", env), ("workload", name), ("key", key)]]) ≠ []
    reached "prod" "checkout" "STATUS_ADDR" ∧ ¬ reached "prod" "checkout" "AUDIT_ADDR" ∧
      reached "prod" "billing" "STATUS_ADDR" ∧ ¬ reached "stage" "checkout" "STATUS_ADDR" := by
  decide +kernel

/-- A file whose body is not read can hold a program, so it counts for the whole environment that it
names, whatever its workload. One that names no environment counts for all. -/
theorem file_gap :
    let reached (fields : List (String × String)) := gaps (base ++ [bad fields]) = [.form 40]
    reached [("environment", "prod"), ("workload", "checkout")] ∧
      reached [("environment", "prod"), ("workload", "billing")] ∧
      gaps (base ++ [bad [("environment", "stage"), ("workload", "checkout")]]) = [] ∧ reached [] ∧
      ¬ Sure (base ++ [bad []]) ∧ ¬ Sure (base ++ [bad []]) "stage" := by
  decide +kernel

/-- It counts where no workload is known yet, too, and says so beside a missing answer. -/
theorem file_gap_first :
    services (without [10] ++ [bad []]) = [] ∧ gaps (without [10] ++ [bad []]) = [.form 40] := by
  decide +kernel

/-- A deployment file that was not read counts from anywhere. A Go file counts when it is the call's own,
and a `go.mod` when it could be the one above it. -/
theorem skipped_files :
    let skip (repo path : String) (types : List String) : Bool := gaps base [⟨repo, some path, some types, none⟩] ≠ []
    let deploy := ["deploy.workload", "deploy.binding", "deploy.binding-gap"]
    let conn := ["grpc.connection", "grpc.connection-gap", "go.main"]
    skip "far" "x.yaml" deploy ∧ skip "shop" main' conn ∧ skip "shop" main' ["go.main"] ∧
      ¬ skip "shop" "cmd/checkout/x.go" conn ∧ skip "shop" "go.mod" ["go.module"] ∧
      ¬ skip "deploy" "go.mod" ["go.module"] ∧ ¬ skip "shop" "cmd/billing/go.mod" ["go.module"] ∧
      ¬ skip "shop" main' ["grpc.stub-method", "grpc.registration", "go.import"] := by
  decide +kernel

/-! ## Beside the other questions -/

/-- The whole trace of one call: its operation, its server and its target. Without the generated code and
the server the target stays, and without the deployment files the server does. -/
theorem whole_trace :
    let shop := [call 60 0 "cmd/main.go", connection 61 "STATUS_ADDR" 0 "cmd/main.go",
      main_ 62 "cmd/main.go", module_ 63 "shop" "go.mod" "x.test/shop",
      workload 70 "prod" "checkout" "x.test/shop/cmd", binding 71 "prod" "checkout" "STATUS_ADDR" "north"]
    let ps := without [0] Grpc.Examples.one ++ shop
    let T := table Grpc.Examples.inputs
    let values (ps : List Placed) (q : Question) := (derivations T ps q (call 60 0 "cmd/main.go")).map (·.value)
    let sure (ps : List Placed) (q : Question) := Supported T (scan ps) q (call 60 0 "cmd/main.go")
    values ps .operation = [.operation Grpc.Examples.op] ∧
      values ps .registrations = [.registration 12 none] ∧
      values ps (.destination "prod") = [.destination "prod" "north"] ∧
      (∀ q ∈ [.operation, .registrations, .destination "prod"], sure ps q) ∧
      values shop (.destination "prod") = [.destination "prod" "north"] ∧ sure shop (.destination "prod") ∧
      values (without [61, 62, 70, 71] ps) .registrations = [.registration 12 none] ∧
      sure (without [61, 62, 70, 71] ps) .registrations ∧
      values (without [61, 62, 70, 71] ps) (.destination "prod") = [] := by
  decide +kernel

/-- Without any one observation of its support the answer is gone, and no other one appears. -/
theorem withdrawn : ∀ i ∈ [1, 2, 3, 10, 11], services (without [i]) = [] := by decide +kernel

end Mitos.Rules.Binding.Examples
