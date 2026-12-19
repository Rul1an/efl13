module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourFromRoots
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY0End
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY1End
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY2End
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY3End
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY4End
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY5End
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY6End
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY7End
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY8End
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY9End
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Cells
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour
open Finset LL NineRows Mono39 Walk8 OddThree.OrbitRows
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

theorem checkedRoots : Input :=
  inputOfRoots
    OddFour.Tables.Y0.assembled
    OddFour.Tables.Y1.assembled
    OddFour.Tables.Y2.assembled
    OddFour.Tables.Y3.assembled
    OddFour.Tables.Y4.assembled
    OddFour.Tables.Y5.assembled
    OddFour.Tables.Y6.assembled
    OddFour.Tables.Y7.assembled
    OddFour.Tables.Y8.assembled
    OddFour.Tables.Y9.assembled
    OddFour.Tables.Y10.assembled

theorem checkedShort {t : ℕ} (lo : 8 ≤ t) (hi : t ≤ 11) : AtCross t 4 :=
  solve checkedRoots lo hi
end EFL13M33Three.QuadNine.OddFour
