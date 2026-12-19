module
public import EFL13.M33Three.ReciprocalTwoBatchLongNeededLayers
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY0Close
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY1Close
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY2Close
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3Close
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY4Close
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5Close
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY6FewClose
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY7Close
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY8FewClose
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY9FewClose
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY10FewClose
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY11FewClose
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY12FewClose
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY13FewClose
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY14FewClose
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY15FewClose
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY16FewClose
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY17FewClose
public import EFL13.M33Three.ReciprocalTwoBatchLongComplete18
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint
open Walk8
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
theorem mixed5 : Usable lev5 ∧ ThirdFull :=
  combineNeeded19
    (keepBank BankY0.closedPairs)
    (keepBank BankY1.closedPairs)
    (keepBank BankY2.closedPairs)
    (keepBank BankY3.closedPairs)
    (keepBank BankY4.closedPairs)
    (keepBank BankY5.closedPairs)
    BankY6.closedNeeded
    (keepBank BankY7.closedPairs)
    BankY8.closedNeeded
    BankY9.closedNeeded
    BankY10.closedNeeded
    BankY11.closedNeeded
    BankY12.closedNeeded
    BankY13.closedNeeded
    BankY14.closedNeeded
    BankY15.closedNeeded
    BankY16.closedNeeded
    BankY17.closedNeeded
    (keepBank (pairOfBank Pilot18.Bridge.bank18))
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint
