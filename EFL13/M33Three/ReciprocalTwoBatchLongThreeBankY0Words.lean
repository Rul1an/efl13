module
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY0Part0
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY0Part1
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY0Part2
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY0Part3
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY0Part4
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.ThreeY0.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
theorem allSound : Certified ids :=
  (join (join batch0 batch1) (join batch2 (join batch3 batch4)))

theorem atBit {k : ℕ} (hk : usable k = true) :
    firstNine.map (back k) = firstNine ∧ send (back k) (base roots) = base roots ∧
      Works firstNine (base roots) (colour (ink k)) ∧
      ∃ P, LongBranches (base roots) (colour (ink k)) 0 P :=
  access allSound hk

theorem atKey {k : ℕ} (hk : k ∈ keys) :
    firstNine.map (back k) = firstNine ∧ send (back k) (base roots) = base roots ∧
      Works firstNine (base roots) (colour (ink k)) ∧
      ∃ P, LongBranches (base roots) (colour (ink k)) 0 P :=
  atBit (List.all_eq_true.mp hits _ hk)

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.ThreeY0.Words
