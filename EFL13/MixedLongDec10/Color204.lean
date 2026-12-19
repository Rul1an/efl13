module
public import EFL13.MixedLongDec10.Color204Table
public import EFL13.MixedLongDec10.Color204_0240

@[expose] public section

namespace EFLMixedLong
open EFLTree EFLBitCheck EFLPacked EFLF2Q0
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor204 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active204) : Colourable 13 13 F := by
  apply color204node10521 F lin
  have h : 2 ^ active204.length - 1 = 0xfffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLMixedLong
