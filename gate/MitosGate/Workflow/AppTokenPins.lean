module

public import MitosGate.Workflow.PinNode
import all MitosGate.Workflow.PinNode

@[expose] public section

namespace MitosGate.Workflow.AppTokenPins

open Yaml PinNode

private def action : String := "actions/create-github-app-token"

private def lower (s : String) : String :=
  String.ofList (s.toList.map fun c =>
    if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c)

private def lowerStartsWith (s pattern : String) : Bool :=
  List.isPrefixOf pattern.toList (lower s).toList

private theorem lowerStartsWith_eq (s pattern : String) :
    lowerStartsWith s pattern = (lower s).startsWith pattern := by
  rw [Bool.eq_iff_iff]
  simp only [lowerStartsWith, List.isPrefixOf_iff_prefix, String.startsWith_string_iff]

private def immutableAction (name ref : String) : Bool :=
  let stem := (name ++ "@").toList
  let chars := ref.toList
  let hash := chars.drop stem.length
  chars.take stem.length == stem && hash.length == 40 &&
    hash.all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f'))

private def mintLeaf (leaf : Leaf) : Bool :=
  leaf.path.any (fun seg => match seg with
    | .key key => lower key == "uses" | _ => false) && match leaf.value with
    | .text ref => lowerStartsWith ref action
    | _ => false

@[no_expose]
def mintCount (workflows : List Doc) : Nat :=
  (workflows.flatMap fun d => d.leaves.filter mintLeaf).length

private def permissionKey (key : String) : Bool :=
  lowerStartsWith key "permission-"

private def supportedPermission (key value : String) : Bool :=
  ["permission-contents", "permission-pull-requests", "permission-workflows",
    "permission-statuses"].contains key && ["read", "write"].contains value

private def forbiddenKey (key : String) : Bool :=
  ["owner", "repositories", "skip-token-revoke"].contains (lower key)

private def permissionPath (leaf : Leaf) : Bool :=
  if leaf.path.any (fun s => match s with | .key k => permissionKey k | _ => false) then
    match leaf.path, leaf.value with
    | [.key "with", .key key], .text value => supportedPermission key value
    | _, _ => false
  else true

private def mintAuthority (d : Doc) (leaf : Leaf) : Bool :=
  match leaf.path, leaf.value with
  | [.key "jobs", .key job, .key "steps", .idx i, .key "uses"], .text ref =>
    let path := [.key "jobs", .key job, .key "steps", .idx i]
    match d.root.get? path, mapAt? d (path ++ [.key "with"]) with
    | some (.map entries), some inputs =>
      immutableAction action ref &&
        textAt? d [.key "jobs", .key job, .key "environment"] == some "trusted" &&
        inputs.any (fun entry => permissionKey entry.1) &&
        (Node.map entries).leaves.all permissionPath &&
        (Node.map entries).leaves.all (fun l => !l.path.any (fun s => match s with
          | .key k => forbiddenKey k | _ => false))
    | _, _ => false
  | _, _ => false

private def workflowShape (d : Doc) : Bool :=
  match mapAt? d [.key "jobs"] with
  | none => false
  | some jobs => !jobs.isEmpty && jobs.all fun (_, node) =>
    match node with
    | .map _ =>
      match node.get? [.key "steps"] with
      | none => true
      | some (.seq steps) =>
        let ids := steps.filterMap fun step => match step.get? [.key "id"] with
          | some (.text id) => some (lower id)
          | _ => none
        steps.all (fun step => match step with
          | .map _ => match step.get? [.key "id"] with
            | none => true
            | some (.text _) => true
            | _ => false
          | _ => false) && ids.eraseDups.length == ids.length
      | _ => false
    | _ => false

private def workflowAuthority (d : Doc) : Bool :=
  (d.leaves.filter mintLeaf).all (mintAuthority d)

@[no_expose]
def holds (land : Doc) (unprivileged : List Doc) : Prop :=
  let allWorkflows := land :: unprivileged
  mintCount allWorkflows ≠ 0 ∧ allWorkflows.all workflowShape = true ∧
    allWorkflows.all workflowAuthority = true ∧ mintCount unprivileged = 0

@[no_expose]
def check (land : Doc) (unprivileged : List Doc) : Except String Unit :=
  let allWorkflows := land :: unprivileged
  if mintCount allWorkflows = 0 then .error "mint.missing"
  else if !allWorkflows.all workflowShape then .error "mint.shape"
  else if !allWorkflows.all workflowAuthority then .error "mint.authority"
  else if mintCount unprivileged ≠ 0 then .error "mint.inventory"
  else .ok ()

theorem check_sound (h : check land unprivileged = .ok ()) :
    holds land unprivileged := by
  unfold check at h
  dsimp only at h
  repeat' split at h <;> simp_all [holds]

theorem check_has_mint (h : check land unprivileged = .ok ()) :
    0 < mintCount (land :: unprivileged) :=
  Nat.pos_of_ne_zero (check_sound h).1

theorem check_no_unprivileged_mint
    (h : check land unprivileged = .ok ()) :
    mintCount unprivileged = 0 := (check_sound h).2.2.2

example : immutableAction action
    "actions/create-github-app-token@64ab729a6294000f5aa4a4bc0b73d1f32bc45510" = true := by
  decide +kernel
example : immutableAction action "actions/create-github-app-token@v1" = false := by
  decide +kernel
example : permissionPath ⟨[.key "env", .key "permission-contents"], .text "write"⟩ = false := by
  decide +kernel
example : permissionPath ⟨[.key "with", .key "permission-contents"], .text "write"⟩ = true := by
  decide +kernel
example : permissionPath ⟨[.key "with", .key "permission-administration"], .text "read"⟩ = false := by
  decide +kernel
example : permissionPath ⟨[.key "with", .key "permission-administration"], .text "write"⟩ = false := by
  decide +kernel

private def mintFixture : Doc :=
  ⟨.map [("jobs", .map [("read", .map [("environment", .text "trusted"), ("steps", .seq [
    .map [("uses", .text "actions/create-github-app-token@64ab729a6294000f5aa4a4bc0b73d1f32bc45510"),
      ("with", .map [("permission-contents", .text "read")])]])])])], by decide +kernel⟩

private def emptyFixture : Doc :=
  ⟨.map [("jobs", .map [("check", .map [("steps", .seq [])])])], by decide +kernel⟩

private def fixtureRefusal? (unprivileged : List Doc) : Option String :=
  match check mintFixture unprivileged with
  | .ok () => none
  | .error reason => some reason

example : fixtureRefusal? [] = none := by decide +kernel
example : fixtureRefusal? [emptyFixture] = none := by decide +kernel
example : fixtureRefusal? [mintFixture] = some "mint.inventory" := by decide +kernel

example : (match check emptyFixture [] with
    | .error reason => some reason | .ok () => none) = some "mint.missing" := by
  decide +kernel

end MitosGate.Workflow.AppTokenPins
