module
public import EFL13.M33Three.FiveMoreOne
public import EFL13.M33Three.FiveMoreZero
public import EFL13.M33Three.FiveMoreSheets

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.More
open Finset EFL13Geometry EFL13Completion
variable {F : Family} {L : Line}
theorem eightApart (S : Sparse F L) (many : 8 ≤ count F 3)
    (apart : (outer F L : Set Line).PairwiseDisjoint id) : Colorable F := by
  rcases apartTail S many apart with done|⟨low,_,_⟩
  · exact done
  by_cases z : (outer F L).card = 0
  · exact zero S many z
  exact coverOne allSheets S many (by omega)

theorem eight (base : Last11) (S : Sparse F L)
    (many : 8 ≤ count F 3) : Colorable F := by
  rcases fromEleven base S many with done|⟨apart,_⟩
  · exact done
  exact eightApart S many apart

theorem eightDisjoint
    (size : ∀ M ∈ F, 2 ≤ M.card) (lin : Linear F) (hl : L ∈ F) (five : L.card=5)
    (cap : ∀ M ∈ F, M ≠ L → M.card ≤ 3) (many : 8 ≤ count F 3)
    (apart : (↑(F.filter (fun M => M.card = 3 ∧ Disjoint M L)) : Set Line).PairwiseDisjoint id) :
    Colorable F := by
  apply of_completion
  apply eightApart (completedSparse size lin hl five cap)
  · exact many.trans (card_le_card (filter_subset_filter _ (subset_completion F)))
  · rwa [sameExterior]

theorem eightLinear (base : Last11)
    (size : ∀ M ∈ F, 2 ≤ M.card) (lin : Linear F) (hl : L ∈ F) (five : L.card=5)
    (cap : ∀ M ∈ F, M ≠ L → M.card ≤ 3) (many : 8 ≤ count F 3) : Colorable F := by
  apply of_completion
  apply eight base (completedSparse size lin hl five cap)
  exact many.trans (card_le_card (filter_subset_filter _ (subset_completion F)))

end EFL13M33Three.Vacancy.Flex.More
