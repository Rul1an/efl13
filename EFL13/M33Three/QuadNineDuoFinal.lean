module
public import EFL13.M33Three.QuadNineDuoFive
public import EFL13.M33Three.QuadNineOnlyFive
public import EFL13.M33Three.QuadNineDuoBound
@[expose] public section
namespace EFL13M33Three.QuadNine
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family Linear count)
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 2400000
theorem Quad.nineteenDirect {F : Family} {L : Line} (S : Quad F L)
    (total : count F 3 = 19) : Colorable F :=
  S.reduce35 total (fun five _ _ _ => S.fiveAtNineteen total five)

theorem onlyQuad19Direct {Q : Family} {L : Line}
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : count Q 3 = 19) : Colorable Q := by
  have S := makeQuad sz lin hl four cap (by omega)
  apply of_completion
  apply S.nineteenDirect
  have same : (completion Q).filter (fun M => M.card = 3) = Q.filter (fun M => M.card = 3) := by
    refine Subset.antisymm ?_ (filter_subset_filter _ (subset_completion Q))
    intro M h
    obtain ⟨m,c⟩ := mem_filter.mp h
    rcases mem_union.mp m with old|new
    · exact mem_filter.mpr ⟨old,c⟩
    · have := (mem_missing.mp new).1
      omega
  unfold count
  rw [same]
  exact many
end EFL13M33Three.QuadNine
