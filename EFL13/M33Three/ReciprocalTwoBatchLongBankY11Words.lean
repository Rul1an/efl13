module
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY11Block0To3
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY11Block4To7
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY11Block8To11
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY11Block12To15
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY11Block16To19
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY11Block20To23
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY11Block24To27
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY11Block28To30
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY11Block31To33
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY11Block34To36
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY11.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
theorem allSound : Certified ids :=
  (join (join (join (join (join batch0 batch1) (join batch2 batch3)) (join (join batch4 batch5) (join batch6 (join batch7 batch8)))) (join (join (join batch9 batch10) (join batch11 batch12)) (join (join batch13 batch14) (join batch15 (join batch16 batch17))))) (join (join (join (join batch18 batch19) (join batch20 batch21)) (join (join batch22 batch23) (join batch24 (join batch25 batch26)))) (join (join (join batch27 batch28) (join batch29 (join batch30 batch31))) (join (join batch32 batch33) (join batch34 (join batch35 batch36))))))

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

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY11.Words
