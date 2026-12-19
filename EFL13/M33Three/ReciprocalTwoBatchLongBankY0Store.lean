module
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY0Cache0
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY0Cache1
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY0Cache2
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY0Cache3
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY0Cache4
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY0Cache5
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY0Cache6
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY0.Saved
open PairCache
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option Elab.async false
set_option exponentiation.threshold 100000
def store := (PairCache.splitAt 243 (PairCache.splitAt 65 store0 (PairCache.splitAt 137 store1 store2)) (PairCache.splitAt 604 (PairCache.splitAt 359 store3 store4) (PairCache.splitAt 1122 store5 store6)))
theorem stored : PairCache.Valid inp store 0 1123 := (PairCache.groupRange (PairCache.groupRange cache0 (PairCache.groupRange cache1 cache2)) (PairCache.groupRange (PairCache.groupRange cache3 cache4) (PairCache.groupRange cache5 cache6)))
theorem correct (k : ℕ) (h : Rain.live k = true) :
    store k = tail 90 247 (Rain.b k) (Rain.s k) := PairCache.done limit stored k h
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY0.Saved
