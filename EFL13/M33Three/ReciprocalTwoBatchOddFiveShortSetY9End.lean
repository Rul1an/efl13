module
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9G1
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9G3
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9G4
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9G6
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9G8
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9G9
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9G12
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePalette
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveCellsY9End
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allBook : Book kit data bundle :=
  dispatch kit data bundle book4300 book4210 book4111 book3310 book3220 book3211 book2221
theorem allPending : kit.Pending bundle := pending kit data bundle allFacts allBook

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem cellInput : OddFive.Cells.CellsOK kit := OddFive.Cells.Y9.asCells (K:=kit) (by decide +kernel)

theorem assembled : ∃ K : Slim.Kit roots, OddFive.Cells.CellsOK K ∧ K.Checked := by
  refine ⟨kit,cellInput,?_⟩
  intro a b c d hs q hq
  exact ⟨kit.lookup bundle a b q, allPending a b c d hs q hq⟩

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
