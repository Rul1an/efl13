module
public import EFL13.MixedLongDec10.Color509Table
public import EFL13.MixedLongDec10.Color509_0018

@[expose] public section

namespace EFLMixedLong
open EFLTree EFLBitCheck EFLPacked EFLF2Q0
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor509 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active509) : Colourable 13 13 F := by
  apply color509node739 F lin
  have h : 2 ^ active509.length - 1 = 0xfffffffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLMixedLong
