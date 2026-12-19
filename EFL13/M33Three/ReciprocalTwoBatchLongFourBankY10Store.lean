module
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY10Cache0
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY10Cache1
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY10Cache2
public import EFL13.M33Three.ReciprocalTwoBatchLongFourBankY10Cache3
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY10.Saved
open PairCache
set_option autoImplicit false
set_option maxHeartbeats 9200000
set_option maxRecDepth 8192
set_option Elab.async false
set_option exponentiation.threshold 200000
def store := (PairCache.splitAt 1792 (PairCache.splitAt 1034 store0 store1) (PairCache.splitAt 3138 store2 store3))
theorem stored : PairCache.Valid inp store 0 3792 := (PairCache.groupRange (PairCache.groupRange cache0 cache1) (PairCache.groupRange cache2 cache3))
theorem correct (k : ℕ) (h : Rain.live k = true) :
    store k = tail 60 272 (Rain.b k) (Rain.s k) := PairCache.done limit stored k h
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.FourY10.Saved
