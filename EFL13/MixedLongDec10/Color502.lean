module
public import EFL13.MixedLongDec10.Color502Table
public import EFL13.MixedLongDec10.Color502_0002

@[expose] public section

namespace EFLMixedLong
open EFLTree EFLBitCheck EFLPacked EFLF2Q0
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor502 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active502) : Colourable 13 13 F := by
  apply color502node105 F lin
  have h : 2 ^ active502.length - 1 = 0x7ffffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLMixedLong
