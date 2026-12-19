module
public import EFL13.MixedLongDec10.Color500Table
public import EFL13.MixedLongDec10.Color500_0003

@[expose] public section

namespace EFLMixedLong
open EFLTree EFLBitCheck EFLPacked EFLF2Q0
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor500 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active500) : Colourable 13 13 F := by
  apply color500node149 F lin
  have h : 2 ^ active500.length - 1 = 0x7ffffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLMixedLong
