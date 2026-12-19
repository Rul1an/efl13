module
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3Cache0
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3Cache1
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3Cache2
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3Cache3
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3Cache4
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3Cache5
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3Cache6
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3Cache7
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3Cache8
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY3.Saved
open PairCache
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option Elab.async false
set_option exponentiation.threshold 100000
def store := (PairCache.splitAt 240 (PairCache.splitAt 120 (PairCache.splitAt 60 store0 store1) (PairCache.splitAt 180 store2 store3)) (PairCache.splitAt 370 (PairCache.splitAt 302 store4 store5) (PairCache.splitAt 464 store6 (PairCache.splitAt 752 store7 store8))))
theorem stored : PairCache.Valid inp store 0 805 := (PairCache.groupRange (PairCache.groupRange (PairCache.groupRange cache0 cache1) (PairCache.groupRange cache2 cache3)) (PairCache.groupRange (PairCache.groupRange cache4 cache5) (PairCache.groupRange cache6 (PairCache.groupRange cache7 cache8))))
theorem correct (k : ℕ) (h : Rain.live k = true) :
    store k = tail 114 255 (Rain.b k) (Rain.s k) := PairCache.done limit stored k h
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY3.Saved
