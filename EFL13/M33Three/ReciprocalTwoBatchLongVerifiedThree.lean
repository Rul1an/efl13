module
public import EFL13.M33Three.ReciprocalTwoBatchLongCombineThree
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY0Close
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1Close
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY2Close
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY3Close
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
theorem verifiedThree : LongTables c3 :=
  combineThree
    (pairTable ThreeY0.closedPairs)
    (pairTable ThreeY1.closedPairs)
    (pairTable ThreeY2.closedPairs)
    (pairTable ThreeY3.closedPairs)
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint
