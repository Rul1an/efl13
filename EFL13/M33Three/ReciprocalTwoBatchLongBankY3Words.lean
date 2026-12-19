module
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3Part0
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3Part1
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3Part2
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3Part3
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3Part4
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3Part5
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3Part6
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY3Part7
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY3.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
theorem allSound : Certified ids :=
  (join (join (join batch0 batch1) (join batch2 batch3)) (join (join batch4 batch5) (join batch6 batch7)))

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

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY3.Words
