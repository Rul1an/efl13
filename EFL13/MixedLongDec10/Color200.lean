module
public import EFL13.MixedLongDec10.Color200Table
public import EFL13.MixedLongDec10.Color200_0075

@[expose] public section

namespace EFLMixedLong
open EFLTree EFLBitCheck EFLPacked EFLF2Q0
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor200 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active200) : Colourable 13 13 F := by
  apply color200node3431 F lin
  have h : 2 ^ active200.length - 1 = 0x7ffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLMixedLong
