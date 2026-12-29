import Cli.Imports
/-! What kills the mutant `| fs => fs.take 1` of `resolver` (cli/Cli/Imports.lean), which every suite lets through.
    lake --dir cli env lean tests-resolver.lean -/
namespace Cli

/-- The source folders of the packages that the package of `file` can see. -/
def nearSources (ps : List Package) (file : String) : List String :=
  ((ps.map fun p => (p.dir, sources (closure ps p.dir))).lookup (((owner? ps file).map (·.dir)).getD "")).getD []

/-- **No file that an import can mean is lost.** Each source folder that the file's own package sees counts, not only the first. -/
theorem resolver_near {ps : List Package} {has : FileSet} {file mod src : String} (hs : src ∈ nearSources ps file)
    (hf : has.contains (moduleFile src mod) = true) : moduleFile src mod ∈ resolver ps has file mod := by
  have hm : moduleFile src mod ∈ ((nearSources ps file).map (moduleFile · mod)).eraseDups.filter has.contains :=
    List.mem_filter.2 ⟨List.mem_eraseDups.2 (List.mem_map.2 ⟨src, hs, rfl⟩), hf⟩
  unfold resolver; dsimp only; split
  · next h => exact absurd (h ▸ hm) (by simp)
  · exact hm

/-- If nothing near fits, each package of the repository counts. So an import without a file here comes from outside. -/
theorem resolver_none {ps : List Package} {has : FileSet} {file mod : String} (h : resolver ps has file mod = []) :
    ∀ src ∈ sources ps, has.contains (moduleFile src mod) = false := by
  intro src hs
  unfold resolver at h; dsimp only at h; split at h
  · have := List.filter_eq_nil_iff.1 h _ (List.mem_eraseDups.2 (List.mem_map.2 ⟨src, hs, rfl⟩))
    simpa using this
  · next hne => exact absurd h hne

/-- It gives no file that is not there. -/
theorem resolver_there {ps : List Package} {has : FileSet} {file mod f : String} (h : f ∈ resolver ps has file mod) :
    has.contains f = true := by
  unfold resolver at h; dsimp only at h; split at h <;> exact (List.mem_filter.1 h).2

#print axioms resolver_near
#print axioms resolver_none
end Cli
