module
public import EFL13.M33Three.QuadNineDuoFinish
public import EFL13.M33Three.QuadNineSaturated
@[expose] public section
namespace EFL13M33Three.QuadNine
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family Linear count)
open EFL13M33Three.Vacancy (outer)
variable {F Q : Family} {L : Line}
theorem Quad.fourteenSmall (S : Quad F L) (total : count F 3 = 14 + (outer F L).card)
    (n : (outer F L).card ≤ 4) : Colorable F := by
  obtain ⟨P⟩ := S.order
  rcases S.fourteenAnchored total P with two|even
  · exact S.threeFull n P 2 (by decide) two
  exact Duo.even S n P even

theorem Quad.eighteenFour (S : Quad F L) (total : count F 3 = 18) (n : (outer F L).card = 4) :
    Colorable F := S.fourteenSmall (by omega) n.le

theorem fourteenIncident
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 14 + (outer Q L).card ≤ count Q 3) (few : (outer Q L).card ≤ 4)
    (upper : count Q 3 ≤ 19) : Colorable Q := by
  by_cases large : 15 + (outer Q L).card ≤ count Q 3
  · exact fifteenIncident sz lin hl four cap large few upper
  have S := makeQuad sz lin hl four cap (by omega)
  have same : count (completion Q) 3 = count Q 3 := by
    unfold count
    apply congrArg Finset.card
    apply Subset.antisymm _ (filter_subset_filter _ (subset_completion Q))
    intro M h
    obtain ⟨m,c⟩ := mem_filter.mp h
    rcases mem_union.mp m with orig|new
    · exact mem_filter.mpr ⟨orig,c⟩
    · have := (mem_missing.mp new).1
      omega
  have sub : outer (completion Q) L ⊆ outer Q L := by
    intro M h
    obtain ⟨o,c⟩ := mem_filter.mp h
    obtain ⟨m,d⟩ := mem_filter.mp o
    rcases mem_union.mp m with orig|new
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨orig,d⟩,c⟩
    · have := (mem_missing.mp new).1
      omega
  have lo : outer Q L ⊆ outer (completion Q) L := by
    intro M h
    obtain ⟨m,c⟩ := mem_filter.mp h
    obtain ⟨q,d⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨subset_completion Q q,d⟩,c⟩
  have eq := Subset.antisymm sub lo
  exact of_completion (S.fourteenSmall (by rw [eq]; omega) (by rw [eq]; exact few))

theorem eighteenAtMostFour
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 18 ≤ count Q 3) (few : (outer Q L).card ≤ 4) (upper : count Q 3 ≤ 19) :
    Colorable Q := fourteenIncident sz lin hl four cap (by omega) few upper

end EFL13M33Three.QuadNine
