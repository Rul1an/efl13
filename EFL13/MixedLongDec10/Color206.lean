module
public import EFL13.MixedLongDec10.Color206Table
public import EFL13.MixedLongDec10.Color206_0027

@[expose] public section

namespace EFLMixedLong
open EFLTree EFLBitCheck EFLPacked EFLF2Q0
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor206 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active206) : Colourable 13 13 F := by
  apply color206node1075 F lin
  have h : 2 ^ active206.length - 1 = 0xffffffffffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLMixedLong
