module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlimCells
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W0
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def edges : List ℕ := [24, 48, 68, 80, 132, 257, 3, 34, 129, 136, 160, 258, 260, 17, 18, 72, 192, 9, 36, 66, 5, 33, 40]
def p : List Cell := [(0, 6), (1, 1), (1, 3), (2, 2), (2, 3), (3, 2), (3, 4), (4, 0), (4, 4), (5, 1), (6, 1), (6, 6), (7, 6), (7, 7), (8, 2), (8, 4), (8, 6)]
theorem basicp : SlimCells.basic roots w0 p = true := by decide +kernel
theorem many0 : 3 ≤ (singles (base roots) (colour w0) 5).card := by
  let L := base [3, 5, 9]
  have a : 3 ≤ L.card := by decide +kernel
  have b : L ⊆ singles (base roots) (colour w0) 5 := by
    have test : ∀ e ∈ L, e ⊆ firstNine ∧ e.card = 2 ∧
        (∀ M ∈ base roots, ¬ e ⊆ M) ∧ colour w0 e ≠ 5 := by decide +kernel
    intro e he
    obtain ⟨sub,sz,avoid,ne⟩ := test e he
    exact mem_filter.mpr ⟨mem_union_right _ (mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨sub,sz⟩,avoid⟩),sz,ne⟩
  exact a.trans (card_le_card b)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W0
