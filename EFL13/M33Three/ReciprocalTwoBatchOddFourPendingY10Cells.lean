module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Done
public import EFL13.M33Three.ReciprocalTwoBatchOddFourCellsY10End
@[expose] public section
namespace EFL13M33Three.QuadNine.OddFour.Tables.Y10
open OddThree.OrbitRows
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem cellInput : OddFour.CellsOK kit := OddFour.Cells.Y10.asCells (K:=kit) (by decide +kernel)
theorem assembled : ∃ K : Slim.Kit roots, OddFour.CellsOK K ∧ K.Checked := by
  refine ⟨kit,cellInput,?_⟩
  intro a b c d hs q hq
  exact ⟨kit.lookup bundle a b q, allPending a b c d hs q hq⟩
end EFL13M33Three.QuadNine.OddFour.Tables.Y10
