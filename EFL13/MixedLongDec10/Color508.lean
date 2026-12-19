module
public import EFL13.MixedLongDec10.Color508Table
public import EFL13.MixedLongDec10.Color508_0005

@[expose] public section

namespace EFLMixedLong
open EFLTree EFLBitCheck EFLPacked EFLF2Q0
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor508 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active508) : Colourable 13 13 F := by
  apply color508node317 F lin
  have h : 2 ^ active508.length - 1 = 0xfffffffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLMixedLong
