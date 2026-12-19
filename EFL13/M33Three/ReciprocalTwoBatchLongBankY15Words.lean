module
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY15Block0To2
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY15Block3To5
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY15Block6To8
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY15Block9To11
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY15.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
theorem allSound : Certified ids :=
  (join (join (join batch0 (join batch1 batch2)) (join batch3 (join batch4 batch5))) (join (join batch6 (join batch7 batch8)) (join batch9 (join batch10 batch11))))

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

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY15.Words
