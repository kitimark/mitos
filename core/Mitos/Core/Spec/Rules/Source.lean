module

public import Mitos.Core.Spec.Rules.Binding

@[expose] public section

/-!
# From a Go gRPC call to the source code of the service that it is configured to reach

`destination` ends at the name of a service. A deployment file of the same environment names the program
that this service runs, and a registration in that program's own code says which handler serves the call.
The rule joins them for one environment (`source`): everything behind the target, the workload with the
name of the service, the generated code of the call, a registration of its operation in the files of the
workload's program, and the method of its handler.

A server that the target does not run is never put in its place. An answer says what the files configure.
It does not say that a call was made or that a service runs.

`source` keeps the open items of `definitions`: a server that no way links, and a handler whose method is
not found. Three more things are open items:

- a service whose program no file of the binding's own repository gives (`placeDebt`). One of another
  repository still answers, and can be another workload of the same name;
- a program of the service in which no registration of the operation is found (`serverDebt`), because the
  call can end there;
- a registration of the operation in production code of a library, or of a program whose module is not known
  (`libraryDebt`). The program of the service can import it, and to follow imports takes any number of
  steps.

**Assumed.** A `service` in a binding is the `workload` of that name. What `Mitos.Core.Spec.Rules.Binding`
and `Mitos.Core.Spec.Rules.Grpc` assume is assumed here too. So a program is known by its import path alone,
and where two repositories declare one module, a registration in either is one of the program.
-/

namespace Mitos.Rules.Source

open Run (Placed)
open Grpc (Inputs Way step text agrees modOf)
open Binding (inEnv allows bindingStep connectionStep mainStep moduleStep workloadStep)

/-! ## Steps

The steps of the target stand at 0 to 5, and the workload that the service names at 6. The generated
method stands at 10 and the registration at 11, then the links of the registration. Its main package and
its module come next, and then the handler. -/

/-- Where the generated method stands. -/
def stubAt : Nat := 10

/-- Only source code is followed, as for a target. A raw call names no operation, so it has no source. -/
def callStep : Step := step ["grpc.client-call"] (fun _ _ _ => true) fun _ p => p.role == .source

/-- What an answer to `destination env` takes. -/
def toBinding (I : Inputs) (env : String) : List Step :=
  [callStep, connectionStep, mainStep, moduleStep I, workloadStep I env, bindingStep env]

/-- The gap `p` can hide what the target runs. One that has a `key` is about one item of a file whose
other lines are read. -/
def hides (env : String) (c : List Placed) (p : Placed) : Bool :=
  allows p "environment" (some env) && allows p "workload" (Grpc.field c 5 "service") &&
    (text p "key").isNone

/-- The workload that the service of the binding names, where `near` looks. -/
def targetStep (env : String) (near : List Placed → String → String → Bool := fun _ _ _ => true) : Step :=
  step ["deploy.workload"] near (fun c p => inEnv env p && agrees c 5 "service" p "workload")
    ["deploy.binding-gap"] (hides env)

/-- The file is in the repository of the binding. -/
def ownRepo (c : List Placed) (repo _path : String) : Bool := c[5]?.any (·.repo == repo)

/-- The module of the file of the registration `r`, in which that file is of the program of the
target. -/
def programStep (I : Inputs) (r : Nat) : Step :=
  { moduleStep I r with
    ok := fun c p => c[r]?.any fun s => (text p "module").any fun name =>
      (Grpc.field c 6 "program").any fun pkg => I.holds (modOf p) name pkg s.repo s.path }

/-! ## The rule and its open items -/

def toTarget (I : Inputs) (env : String) : List Step := toBinding I env ++ [targetStep env]

/-- From the target to a registration in its program. The last observation stands at
`stubAt + 5 + v.size`. -/
def server (I : Inputs) (v : Way) : List Step :=
  I.operation 7 ++ I.registration stubAt v ++ [mainStep (stubAt + 1), programStep I (stubAt + 1)]

def sourceRule (I : Inputs) (env : String) (v w : Way) : Rule :=
  ⟨"trace.source", [env, v.name, w.name],
    toTarget I env ++ server I v ++ I.definition (stubAt + 1) (stubAt + 5 + v.size) w,
    fun c => .source ((Grpc.field c 6 "program").getD "")
      ((c.getLast?.map Grpc.definitionOf).getD "")⟩

/-- The binding's own repository says what the service runs. -/
def placeDebt (I : Inputs) (env : String) : Debt := ⟨toBinding I env, [[targetStep env ownRepo]]⟩

/-- Every program that the service runs registers the operation. -/
def serverDebt (I : Inputs) (env : String) : Debt := ⟨toTarget I env, Grpc.ways.map (server I)⟩

/-- Every registration of the operation in production code is in a program. -/
def libraryDebt (I : Inputs) (v : Way) : Debt :=
  ⟨I.toRegistration v, [[mainStep (Grpc.stubAt + 1), moduleStep I (Grpc.stubAt + 1)]]⟩

/-! ## The table -/

/-- The table of the whole gRPC trace. -/
def table (I : Inputs) : Table where
  rules
    | .source env => Grpc.ways.flatMap fun v => Grpc.ways.map (sourceRule I env v)
    | q => (Binding.table I).rules q
  asks
    | .source _, p => (Binding.table I).asks .operation p
    | q, p => (Binding.table I).asks q p
  restsOn
    | .source env => [.operation, .contract, .destination env]
    | q => (Binding.table I).restsOn q
  debts
    | .source env => (Binding.table I).debts .definitions ++
        placeDebt I env :: serverDebt I env :: Grpc.ways.map (libraryDebt I)
    | q => (Binding.table I).debts q
  gapTypes := Grpc.gapTypes

end Mitos.Rules.Source
