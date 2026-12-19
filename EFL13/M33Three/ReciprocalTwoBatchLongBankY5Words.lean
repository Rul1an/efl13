module
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5Block0To2
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5Block3To5
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5Block6To8
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5Block9To11
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5Block12To14
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5Block15To17
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5Block18To20
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5Block21To23
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5Block24To26
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5Block27To29
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5Block30To32
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5Block33To35
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5Block36To38
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5Part39
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY5Part40
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY5.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
theorem allSound : Certified ids :=
  (join (join (join (join (join batch0 batch1) (join batch2 (join batch3 batch4))) (join (join batch5 batch6) (join batch7 (join batch8 batch9)))) (join (join (join batch10 batch11) (join batch12 (join batch13 batch14))) (join (join batch15 batch16) (join batch17 (join batch18 batch19))))) (join (join (join (join batch20 batch21) (join batch22 (join batch23 batch24))) (join (join batch25 batch26) (join batch27 (join batch28 batch29)))) (join (join (join batch30 batch31) (join batch32 (join batch33 batch34))) (join (join batch35 (join batch36 batch37)) (join batch38 (join batch39 batch40))))))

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

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY5.Words
