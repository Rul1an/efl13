module
public import EFL13.MixedLongDec10.Color504Table
public import EFL13.MixedLongDec10.Color504_0256

@[expose] public section

namespace EFLMixedLong
open EFLTree EFLBitCheck EFLPacked EFLF2Q0
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor504 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active504) : Colourable 13 13 F := by
  apply color504node10571 F lin
  have h : 2 ^ active504.length - 1 = 0x3fffffffffffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLMixedLong
