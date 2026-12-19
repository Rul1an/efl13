module
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Cache0
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Cache1
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Cache2
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Cache3
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Cache4
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Cache5
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Bank18
open Finset LL NineRows
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
set_option exponentiation.threshold 30000

def store := (splitAt 226 (splitAt 75 store0 (splitAt 150 store1 store2)) (splitAt 311 store3 (splitAt 427 store4 store5)))
theorem stored : Valid tableData store 0 792 := (groupRange (groupRange cache0 (groupRange cache1 cache2)) (groupRange cache3 (groupRange cache4 cache5)))
theorem correct (k : ℕ) (h : tableData.live k = true) : store k = tableData.plane k :=
  stored k (Nat.zero_le k) (Rain.liveBound h) h
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Bank18
