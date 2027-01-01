module

public import Ir.Only

public section

/-!
# Functions that nobody here calls

A test, a program that imports the package, or a later commit calls them, with values that nobody here knows. Without this a question about such a function would say
that it leads nowhere, because nothing ever gets to its parameters.
-/

namespace Ir
open Std

/-- The functions that some step calls by name, or uses as a value. -/
def spoken (us : List Unit) : HashSet Name := HashSet.ofList (us.flatMap fun u => u.steps.filterMap fun
  | .call { callee := .known f, .. } => some f
  | .is _ (.func f) => some f
  | _ => none)

/-- Each parameter of such a function gets a value of the code outside. -/
def withRoots (us : List Unit) : List Unit :=
  let said := spoken us
  us.map fun u =>
    if u.asked.isEmpty then u else -- no reader wrote it
    let free := u.fns.filter fun F => !said.contains F.name
    let open' := free.flatMap fun F => (F.params.filter (·.text != "")).map fun q => Step.is q Only.lib
    { u with steps := u.steps ++ open' }

end Ir
