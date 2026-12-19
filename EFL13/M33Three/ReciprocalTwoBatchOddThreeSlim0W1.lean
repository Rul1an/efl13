module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlimCells
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W1
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def edges : List ℕ := [260, 264, 20, 24, 40, 48, 130, 17, 33, 66, 132, 192, 258, 3, 65, 80, 129, 160, 9, 18, 34, 36, 68, 136, 257, 5, 72]
def p : List Cell := [(0, 4), (1, 3), (1, 5), (2, 5), (2, 7), (3, 2), (3, 4), (4, 0), (4, 2), (5, 3), (5, 6), (6, 4), (7, 3), (7, 7), (8, 5), (8, 6), (8, 7)]
theorem basicp : SlimCells.basic roots w1 p = true := by decide +kernel
theorem many1 : 3 ≤ (singles (base roots) (colour w1) 1).card := by
  let L := base [3, 5, 9]
  have a : 3 ≤ L.card := by decide +kernel
  have b : L ⊆ singles (base roots) (colour w1) 1 := by
    have test : ∀ e ∈ L, e ⊆ firstNine ∧ e.card = 2 ∧
        (∀ M ∈ base roots, ¬ e ⊆ M) ∧ colour w1 e ≠ 1 := by decide +kernel
    intro e he
    obtain ⟨sub,sz,avoid,ne⟩ := test e he
    exact mem_filter.mpr ⟨mem_union_right _ (mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨sub,sz⟩,avoid⟩),sz,ne⟩
  exact a.trans (card_le_card b)
theorem many2 : 3 ≤ (singles (base roots) (colour w1) 8).card := by
  let L := base [3, 9, 17]
  have a : 3 ≤ L.card := by decide +kernel
  have b : L ⊆ singles (base roots) (colour w1) 8 := by
    have test : ∀ e ∈ L, e ⊆ firstNine ∧ e.card = 2 ∧
        (∀ M ∈ base roots, ¬ e ⊆ M) ∧ colour w1 e ≠ 8 := by decide +kernel
    intro e he
    obtain ⟨sub,sz,avoid,ne⟩ := test e he
    exact mem_filter.mpr ⟨mem_union_right _ (mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨sub,sz⟩,avoid⟩),sz,ne⟩
  exact a.trans (card_le_card b)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W1
