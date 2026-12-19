module
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY8Block0To3
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY8Block4To7
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY8Block8To11
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY8Block12To15
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY8Block16To19
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY8Block20To23
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY8Block24To27
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY8Block28To31
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY8Block32To34
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY8Block35To37
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY8.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
theorem allSound : Certified ids :=
  (join (join (join (join (join batch0 batch1) (join batch2 batch3)) (join (join batch4 batch5) (join batch6 (join batch7 batch8)))) (join (join (join batch9 batch10) (join batch11 (join batch12 batch13))) (join (join batch14 batch15) (join batch16 (join batch17 batch18))))) (join (join (join (join batch19 batch20) (join batch21 batch22)) (join (join batch23 batch24) (join batch25 (join batch26 batch27)))) (join (join (join batch28 batch29) (join batch30 (join batch31 batch32))) (join (join batch33 batch34) (join batch35 (join batch36 batch37))))))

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

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY8.Words
