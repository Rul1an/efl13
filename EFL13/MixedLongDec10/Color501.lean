module
public import EFL13.MixedLongDec10.Color501Table
public import EFL13.MixedLongDec10.Color501_0027

@[expose] public section

namespace EFLMixedLong
open EFLTree EFLBitCheck EFLPacked EFLF2Q0
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor501 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active501) : Colourable 13 13 F := by
  apply color501node1109 F lin
  have h : 2 ^ active501.length - 1 = 0x3ffffffffffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLMixedLong
