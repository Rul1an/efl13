module
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY14Block0To3
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY14Block4To7
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY14Block8To11
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY14Block12To15
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY14Block16To19
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY14Block20To23
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY14Block24To27
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY14Block28To31
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY14Block32To35
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY14Block36To39
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY14Block40To43
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY14.Words
open Finset LL NineRows
open OddTwo.Small (colour col)
open OrbitRows
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option Elab.async false
theorem allSound : Certified ids :=
  (join (join (join (join (join batch0 batch1) (join batch2 (join batch3 batch4))) (join (join batch5 (join batch6 batch7)) (join batch8 (join batch9 batch10)))) (join (join (join batch11 batch12) (join batch13 (join batch14 batch15))) (join (join batch16 (join batch17 batch18)) (join batch19 (join batch20 batch21))))) (join (join (join (join batch22 batch23) (join batch24 (join batch25 batch26))) (join (join batch27 (join batch28 batch29)) (join batch30 (join batch31 batch32)))) (join (join (join batch33 batch34) (join batch35 (join batch36 batch37))) (join (join batch38 (join batch39 batch40)) (join batch41 (join batch42 batch43))))))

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

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY14.Words
