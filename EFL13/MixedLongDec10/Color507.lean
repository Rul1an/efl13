module
public import EFL13.MixedLongDec10.Color507Table
public import EFL13.MixedLongDec10.Color507_0045

@[expose] public section

namespace EFLMixedLong
open EFLTree EFLBitCheck EFLPacked EFLF2Q0
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor507 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active507) : Colourable 13 13 F := by
  apply color507node1759 F lin
  have h : 2 ^ active507.length - 1 = 0x7ffffffffffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLMixedLong
