module
public import EFL13.M33Three.QuadNineRoots
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFL13Geometry EFL13Completion
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 2600000
theorem linearViaFive (roots : ∀ t ∈ duo8, RootBank t) {Q : Family} {L : Line}
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q) (hl : L ∈ Q) (four : L.card = 4)
    (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3) (many : 8 ≤ count Q 3)
    (meet : ∀ M ∈ Q, M.card = 3 → ¬ Disjoint M L) : Colorable Q := by
  apply of_completion
  have g : LL.Space (completion Q) :=
    ⟨length_completion sz,linear_completion lin,covers_completion Q⟩
  have s : Quad (completion Q) L := by
    refine ⟨g,subset_completion Q hl,four,?_,many.trans (card_le_card ?_)⟩
    · intro M m ne
      rcases mem_union.mp m with old|new
      · exact cap M old ne
      · exact (mem_missing.mp new).1.le.trans (by decide)
    · intro M hm
      obtain ⟨m,c⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨subset_completion Q m,c⟩
  apply s.viaFive _ roots
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro M hm
  obtain ⟨out,c⟩ := mem_filter.mp hm
  obtain ⟨m,d⟩ := mem_filter.mp out
  rcases mem_union.mp m with old|new
  · exact meet M old c d
  · have := (mem_missing.mp new).1
    omega
end EFL13M33Three.QuadNine
