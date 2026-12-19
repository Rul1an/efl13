module
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveFromRoots
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Cells
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY1End
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY2End
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY3End
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY4End
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY5End
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY6End
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY7End
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY8End
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9End
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY10End
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY11End
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY12End
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY13End
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY14End
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY15End
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY16End
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY17End
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY18End
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFive
open Finset LL NineRows Mono39 Walk8 OddThree.OrbitRows
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

theorem checkedRoots : Input :=
  inputOfRoots
    OddFour.Tables.FiveY0.assembled
    OddFour.Tables.FiveY1.assembled
    OddFour.Tables.FiveY2.assembled
    OddFour.Tables.FiveY3.assembled
    OddFour.Tables.FiveY4.assembled
    OddFour.Tables.FiveY5.assembled
    OddFour.Tables.FiveY6.assembled
    OddFour.Tables.FiveY7.assembled
    OddFour.Tables.FiveY8.assembled
    OddFour.Tables.FiveY9.assembled
    OddFour.Tables.FiveY10.assembled
    OddFour.Tables.FiveY11.assembled
    OddFour.Tables.FiveY12.assembled
    OddFour.Tables.FiveY13.assembled
    OddFour.Tables.FiveY14.assembled
    OddFour.Tables.FiveY15.assembled
    OddFour.Tables.FiveY16.assembled
    OddFour.Tables.FiveY17.assembled
    OddFour.Tables.FiveY18.assembled

theorem checkedShort {t : ℕ} (lo : 8 ≤ t) (hi : t ≤ 12) : AtCross t 5 :=
  atFiveFull (palette checkedRoots) lo hi
end EFL13M33Three.QuadNine.OddFive
