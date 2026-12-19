module
public import EFL13.MixedLongDec10.Color505Table
public import EFL13.MixedLongDec10.Color505_0012

@[expose] public section

namespace EFLMixedLong
open EFLTree EFLBitCheck EFLPacked EFLF2Q0
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor505 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active505) : Colourable 13 13 F := by
  apply color505node631 F lin
  have h : 2 ^ active505.length - 1 = 0x7ffffffffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLMixedLong
