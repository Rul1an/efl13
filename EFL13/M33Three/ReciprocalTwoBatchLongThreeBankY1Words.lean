module
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1Part0
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1Part1
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1Part2
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1Part3
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1Part4
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1Part5
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1Part6
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1Part7
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1Part8
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1Part9
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1Part10
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1Part11
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1Part12
public import EFL13.M33Three.ReciprocalTwoBatchLongThreeBankY1Part13
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.ThreeY1.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
theorem allSound : Certified ids :=
  (join (join (join batch0 (join batch1 batch2)) (join (join batch3 batch4) (join batch5 batch6))) (join (join batch7 (join batch8 batch9)) (join (join batch10 batch11) (join batch12 batch13))))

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

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.ThreeY1.Words
