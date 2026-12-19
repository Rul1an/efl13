module
public import EFL13.MixedLongDec10.Color201Table
public import EFL13.MixedLongDec10.Color201_0017

@[expose] public section

namespace EFLMixedLong
open EFLTree EFLBitCheck EFLPacked EFLF2Q0
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor201 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active201) : Colourable 13 13 F := by
  apply color201node693 F lin
  have h : 2 ^ active201.length - 1 = 0x7fffffffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLMixedLong
