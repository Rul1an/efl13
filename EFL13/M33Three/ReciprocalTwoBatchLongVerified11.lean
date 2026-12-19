module
public import EFL13.M33Three.ReciprocalTwoBatchLongCombine11
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY0Close
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY1Close
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY2Close
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY3Close
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY4Close
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY5Close
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY6Close
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY7Close
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY8Close
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY9Close
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY10Close
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint
open Finset LL NineRows OrbitRows Walk8
open EFLOuter (mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option autoImplicit false

theorem verified11 : LongTables lev4 := combine11
    FourY0.closedPairs
    FourY1.closedPairs
    FourY2.closedPairs
    FourY3.closedPairs
    FourY4.closedPairs
    FourY5.closedPairs
    FourY6.closedPairs
    FourY7.closedPairs
    FourY8.closedPairs
    FourY9.closedPairs
    FourY10.closedPairs

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint
