module
public import EFL13.M33Three.ReciprocalTwoBatchLow17
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion Finset
variable {Q : Family}
theorem fullLow17 (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 17) :
    tri (completion Q) = tri Q ∧ count (completion Q) 3 = 17 ∧
    Linear (completion Q) ∧ (∀ M ∈ completion Q, 2 ≤ M.card) ∧
    ∀ M ∈ completion Q, M.card ≤ 3 := by
  have eq : tri (completion Q) = tri Q := by
    refine Subset.antisymm ?_ (filter_subset_filter _ (subset_completion Q))
    intro M h
    obtain ⟨m,c⟩ := mem_filter.mp h
    rcases mem_union.mp m with old|new
    · exact mem_filter.mpr ⟨old,c⟩
    have := (mem_missing.mp new).1
    omega
  refine ⟨eq,?_,linear_completion lin,length_completion sz,?_⟩
  · change (tri (completion Q)).card = 17
    rw [eq]
    exact t
  intro M h
  rcases mem_union.mp h with orig|new
  · exact cap _ orig
  have := (mem_missing.mp new).1
  omega


theorem low17Partial (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 17)
    (low : ∀ p, degree Q p ≤ 4) : Colorable Q := by
  obtain ⟨eq,u,li,sm,top⟩ := fullLow17 lin sz cap t
  apply of_completion
  apply low17 li sm (covers_completion _) top u
  simpa only [degree,eq] using low

theorem bad17Centre (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 17) (bad : ¬ Colorable Q) :
    ∃ T a b c, Centre60 Q T a b c ∧
      (degree Q a,degree Q b,degree Q c,(away Q T).card) ∈ large17 := by
  apply pivot17 lin t
  by_contra! h
  exact bad (low17Partial lin sz cap t (fun p => Nat.le_of_lt_succ (h p)))

end EFL13M33Three.Outside
