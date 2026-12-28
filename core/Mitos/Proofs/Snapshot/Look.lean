module

public import Mitos.Core.Snapshot.Schema
public import Mitos.Impl.Snapshot
public import Mitos.Proofs.Query

public section

/-! Each lookup gives back the record whose JSON it is given. -/

namespace Mitos.Proofs.Snapshot

open Mitos.Snapshot Mitos.Impl.Snapshot
open Mitos.Impl.Query (J.get J.opt asStr asNum asBool)
open Mitos.Proofs.Query (list_map strs_eq nums_eq)

theorem scope_eq (a : Scope) : lookScope (jScope a) = some a := by cases a <;> rfl
theorem part_eq (a : Part) : lookPart (jPart a) = some a := by
  cases a <;> found [lookPart, jPart]
theorem keyRule_eq (a : KeyRule) : lookKeyRule (jKeyRule a) = some a := by
  found [lookKeyRule, jKeyRule, list_map part_eq]
theorem shape_eq (a : Shape) : lookShape (jShape a) = some a := by
  rcases a with ⟨_, _ | _⟩ <;> found [lookShape, jShape, keyRule_eq]
theorem type_eq (a : ObsType) : lookType (jType a) = some a := by
  found [lookType, jType, scope_eq, list_map shape_eq]
theorem extractor_eq (a : Mitos.Snapshot.Extractor) : lookExtractor (jExtractor a) = some a := by
  found [lookExtractor, jExtractor, list_map type_eq]
theorem release_eq (a : Release) : lookRelease (jRelease a) = some a := by
  found [lookRelease, jRelease]
theorem outside_eq (a : Outside) : lookOutside (jOutside a) = some a := by
  found [lookOutside, jOutside]
theorem repo_eq (a : Repo) : lookRepo (jRepo a) = some a := by
  found [lookRepo, jRepo, list_map release_eq, list_map outside_eq]
theorem loc_eq (a : LeanProvider.Loc) : lookLoc (jLoc a) = some a := by
  found [lookLoc, jLoc]
theorem glob_eq (a : LeanProvider.Glob) : lookGlob (jGlob a) = some a := by
  cases a <;> found [lookGlob, jGlob]
theorem targetShape_eq (a : LeanProvider.Shape) : lookTargetShape (jTargetShape a) = some a := by
  cases a <;> found [lookTargetShape, jTargetShape, list_map strs_eq, list_map glob_eq]
theorem target_eq (a : LeanProvider.Target) : lookTarget (jTarget a) = some a := by
  found [lookTarget, jTarget, loc_eq, targetShape_eq]
theorem mapping_eq (a : LeanProvider.Mapping) : lookMapping (jMapping a) = some a := by
  cases a <;> rfl
theorem package_eq (a : LeanProvider.Package) : lookPackage (jPackage a) = some a := by
  found [lookPackage, jPackage, mapping_eq, list_map target_eq]
theorem input_eq (a : Input) : lookInput (jInput a) = some a := by
  found [lookInput, jInput]
theorem build_eq (a : Build) : lookBuild (jBuild a) = some a := by
  found [lookBuild, jBuild, list_map input_eq, list_map package_eq, list_map loc_eq]
theorem role_eq (a : Role) : lookRole (jRole a) = some a := by cases a <;> rfl
theorem field_eq (a : Field) : lookField (jField a) = some a := by
  found [lookField, jField]
theorem entry_eq (a : Entry) : lookEntry (jEntry a) = some a := by
  found [lookEntry, jEntry, list_map field_eq]
theorem problem_eq (a : Problem) : lookProblem (jProblem a) = some a := by
  cases a <;> found [lookProblem, jProblem]
theorem skip_eq (a : Skip) : lookSkip (jSkip a) = some a := by cases a <;> rfl
theorem exclusion_eq (a : Exclusion) : lookExclusion (jExclusion a) = some a := by cases a <;> rfl
theorem file_eq (a : File) : lookFile (jFile a) = some a := by
  rcases a with ⟨_ | _, _, _, _ | _ | _ | ⟨_, _ | _⟩ | _⟩ <;>
    found [lookFile, lookOutcome, jFile, outcomeFields, role_eq, list_map entry_eq, problem_eq,
      skip_eq, exclusion_eq]
theorem manifest_eq (s : Mitos.Snapshot) : lookManifest (jManifest s) =
    some (s.rules, s.builds.length, s.repos, s.extractors) := by
  found [lookManifest, jManifest, list_map repo_eq, list_map extractor_eq]

end Mitos.Proofs.Snapshot
