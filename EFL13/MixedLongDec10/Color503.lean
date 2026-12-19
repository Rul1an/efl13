module
public import EFL13.MixedLongDec10.Color503Table
public import EFL13.MixedLongDec10.Color503_0005

@[expose] public section

namespace EFLMixedLong
open EFLTree EFLBitCheck EFLPacked EFLF2Q0
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor503 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active503) : Colourable 13 13 F := by
  apply color503node335 F lin
  have h : 2 ^ active503.length - 1 = 0x7ffffffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLMixedLong
