module
public import EFL13.MixedLongDec10.Color510Table
public import EFL13.MixedLongDec10.Color510_0026

@[expose] public section

namespace EFLMixedLong
open EFLTree EFLBitCheck EFLPacked EFLF2Q0
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor510 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active510) : Colourable 13 13 F := by
  apply color510node1021 F lin
  have h : 2 ^ active510.length - 1 = 0xfffffffffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLMixedLong
