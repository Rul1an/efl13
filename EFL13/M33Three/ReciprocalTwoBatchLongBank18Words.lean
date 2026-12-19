module
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Part0
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Part1
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Part2
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Part3
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Part4
public import EFL13.M33Three.ReciprocalTwoBatchLongBank18Part5
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Bank18.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
theorem allSound : Certified ids :=
  (join (join (join (join (join (join reused batch0) batch1) batch2) batch3) batch4) batch5)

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

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.Bank18.Words
