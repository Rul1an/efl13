module
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY3Cache0
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY3Cache1
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY3Cache2
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY3Cache3
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY3Cache4
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY3Cache5
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY3Cache6
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY3Cache7
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY3Cache8
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.ThreeY3.Saved
open PairCache
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option Elab.async false
set_option exponentiation.threshold 320000
def store := (PairCache.splitAt 685 (PairCache.splitAt 212 (PairCache.splitAt 102 store0 store1) (PairCache.splitAt 399 store2 store3)) (PairCache.splitAt 1368 (PairCache.splitAt 856 store4 store5) (PairCache.splitAt 1533 store6 (PairCache.splitAt 1645 store7 store8))))
theorem stored : PairCache.Valid inp store 0 1729 := (PairCache.groupRange (PairCache.groupRange (PairCache.groupRange cache0 cache1) (PairCache.groupRange cache2 cache3)) (PairCache.groupRange (PairCache.groupRange cache4 cache5) (PairCache.groupRange cache6 (PairCache.groupRange cache7 cache8))))
theorem correct (k : ℕ) (h : Rain.live k = true) :
    store k = tail 204 458 (Rain.b k) (Rain.s k) := PairCache.done limit stored k h
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.ThreeY3.Saved
