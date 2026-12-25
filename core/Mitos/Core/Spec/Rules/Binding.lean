module

public import Mitos.Core.Spec.Rules.Grpc

@[expose] public section

/-!
# From a Go gRPC call to the service that it is configured to reach

A client's connection reads its address from an environment variable. A deployment file names the
program that a workload runs, and another one the service that each variable of the workload points to.
The rule joins them for one environment (`destination`): the call, the connection that it is made on,
the program that its file is part of, a workload that runs the program, and the workload's binding of the
variable. It never looks at the operation, the generated code or a server, so a raw call has a target
too, and a service that nothing in the scan implements still competes.

An answer says what the files configure. It does not say that a call was made or that a service runs.

Nothing in a chain can say that something is missing, or that something else is there too. So three things
are open items:

- a workload that runs the program and has no binding of the variable in its own repository (`bindDebt`);
- a binding of the variable for a workload whose program no file of that repository gives, since that can be
  this program (`programDebt`). A workload that is no Go program has nothing true to give there, so it keeps
  the item open;
- a workload that another file of its repository says runs another program (`otherDebt`).

A binding of another repository for a workload of the same name still answers and competes. It settles
nothing, because the two can be different workloads.

An item of a deployment file that is not read counts for its variable in its environment, whatever its
workload (`hides`).

**Not reported.** A workload whose program no file gives, when the scan has neither a binding of the variable
for it nor an unread form that could be one. If it runs this program, the variable has no known address
there. To report it, an unread item of any variable would have to count for every target of its environment,
and a plain `value` is such an item. A deployment file that the model does not take for one, such as a
Kubernetes manifest, is not reported either.

**Assumed.** An environment name means one environment in every repository of the scan. A `program` is written
as the import path of the package, so one with a slash at its end is another program. A program is known by
that path alone, so every repository that declares the module holds the program. Every file of the package is
built into it, also one that a build constraint leaves out. Only a file in `package main` is part of a
program here. A library that opens a connection has no answer.
-/

namespace Mitos.Rules.Binding

open Run (Placed)
open Grpc (Inputs step text spanOf agrees sameFile modOf)

/-! ## Steps

The call stands at 0, the connection at 1, the main package at 2 and the module at 3. In an answer the
workload stands at 4 and its binding at 5. -/

/-- Only source code is followed. A test and an example are not deployed, and a call in generated code gets
no answer. -/
def callStep : Step := step Grpc.callTypes (fun _ _ _ => true) fun _ p => p.role == .source

/-- `p` is about the connection that the call `s` is made on: the constructor of its client takes it, or
it is the receiver of a raw call. The spans decide it, so two connections with one name stay apart. -/
def onCall (s p : Placed) : Bool :=
  if s.obs.type = "grpc.raw-call" then
    (spanOf s "receiver").isSome && spanOf p "use" == spanOf s "receiver"
  else (spanOf s "constructor").isSome && spanOf p "constructor" == spanOf s "constructor"

def connectionStep : Step :=
  let ok (c : List Placed) (p : Placed) : Bool := c[0]?.any (onCall · p)
  step ["grpc.connection"] (sameFile 0) ok ["grpc.connection-gap"] ok

/-- The file of the observation `i` is in `package main`. -/
def mainStep (i : Nat := 0) : Step := step ["go.main"] (sameFile i) fun _ _ => true

/-- The module of that file, by the nearest `go.mod` above it. -/
def moduleStep (I : Inputs) (i : Nat := 0) : Step :=
  step ["go.module"] (fun c repo path => c[i]?.any fun s => I.governs ⟨repo, path⟩ s.repo s.path)
    fun _ _ => true

/-- `p` names `env` as its environment. -/
def inEnv (env : String) (p : Placed) : Bool := text p "environment" == some env

/-- The program of `p` is the package of the call's file, in the module at 3. -/
def runs (I : Inputs) (c : List Placed) (p : Placed) : Bool :=
  c[0]?.any fun s => c[3]?.any fun m => (text m "module").any fun name =>
    (text p "program").any fun pkg => I.holds (modOf m) name pkg s.repo s.path

/-- What the gap `p` says of `n`, if anything, is `t`. A field that it lacks could be anything. -/
def allows (p : Placed) (n : String) (t : Option String) : Bool := (text p n).all (some · == t)

/-- The gap `p` can hide a workload of the environment or a binding of the connection's variable. One item of
a file whose other lines are read has a `key`, and then it is about that variable alone. The workload that
`p` names does not count, because nothing here tells which program that one runs. -/
def hides (env : String) (c : List Placed) (p : Placed) : Bool :=
  allows p "environment" (some env) && allows p "key" (Grpc.field c 1 "key")

/-- A workload of the environment that runs the program. -/
def workloadStep (I : Inputs) (env : String) : Step :=
  step ["deploy.workload"] (fun _ _ _ => true) (fun c p => inEnv env p && runs I c p)
    ["deploy.binding-gap"] (hides env)

/-- The file is in the repository of the observation at 4. -/
def ownRepo (c : List Placed) (repo _path : String) : Bool := c[4]?.any (·.repo == repo)

/-- The binding of the connection's variable for that workload, where `near` looks. -/
def bindingStep (env : String) (near : List Placed → String → String → Bool := fun _ _ _ => true) : Step :=
  step ["deploy.binding"] near
    (fun c p => inEnv env p && agrees c 4 "workload" p "workload" && agrees c 1 "key" p "key" &&
      (text p "service").isSome)
    ["deploy.binding-gap"] (hides env)

/-- A binding of the variable for any workload. -/
def anyBindingStep (env : String) : Step :=
  step ["deploy.binding"] (fun _ _ _ => true)
    (fun c p => inEnv env p && agrees c 1 "key" p "key") ["deploy.binding-gap"] (hides env)

/-- What the workload of the binding at 4 runs, whatever it is. -/
def anyProgramStep (env : String) : Step :=
  step ["deploy.workload"] ownRepo
    fun c p => inEnv env p && agrees c 4 "workload" p "workload" && (text p "program").isSome

/-- A file that says that the workload at 4 runs another program. -/
def otherStep (I : Inputs) (env : String) : Step :=
  step ["deploy.workload"] ownRepo
    (fun c p => inEnv env p && agrees c 4 "workload" p "workload" && !runs I c p)
    ["deploy.binding-gap"] (hides env)

/-! ## The rule and its open items -/

/-- The call as a part of a program. -/
def toModule (I : Inputs) : List Step := [callStep, connectionStep, mainStep, moduleStep I]

def toWorkload (I : Inputs) (env : String) : List Step := toModule I ++ [workloadStep I env]

def destinationRule (I : Inputs) (env : String) : Rule :=
  ⟨"trace.destination", [env], toWorkload I env ++ [bindingStep env],
    fun c => .destination env ((Grpc.field c 5 "service").getD "")⟩

/-- Every workload of the environment that runs the program binds the variable, in its own repository. -/
def bindDebt (I : Inputs) (env : String) : Debt := ⟨toWorkload I env, [[bindingStep env ownRepo]]⟩

/-- Every workload that has a binding of the variable has a program, in the repository of the binding. -/
def programDebt (I : Inputs) (env : String) : Debt :=
  ⟨toModule I ++ [anyBindingStep env], [[anyProgramStep env]]⟩

/-- No file of its repository says that a workload that runs the program runs another one. Nothing settles
this item. -/
def otherDebt (I : Inputs) (env : String) : Debt := ⟨toWorkload I env ++ [otherStep I env], []⟩

/-! ## The table -/

/-- The table of the gRPC trace with the question of a target. -/
def table (I : Inputs) : Table where
  rules
    | .destination env => [destinationRule I env]
    | q => (Grpc.table I).rules q
  asks
    | .destination _, p => (Grpc.table I).asks .operation p
    | q, p => (Grpc.table I).asks q p
  restsOn := (Grpc.table I).restsOn
  debts
    | .destination env => [bindDebt I env, programDebt I env, otherDebt I env]
    | q => (Grpc.table I).debts q
  gapTypes := Grpc.gapTypes

end Mitos.Rules.Binding
