module
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY4Block0To2
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY4Block3To5
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY4Block6To8
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY4Block9To11
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY4Block12To14
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY4Block15To17
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY4Part18
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY4.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
theorem allSound : Certified ids :=
  (join (join (join (join batch0 batch1) (join batch2 batch3)) (join (join batch4 batch5) (join batch6 (join batch7 batch8)))) (join (join (join batch9 batch10) (join batch11 (join batch12 batch13))) (join (join batch14 batch15) (join batch16 (join batch17 batch18)))))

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

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY4.Words
