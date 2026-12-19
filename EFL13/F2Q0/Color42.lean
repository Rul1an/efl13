module
public import EFL13.F2Q0.Color42Table
public import EFL13.F2Q0.Color42_0000
@[expose] public section

namespace EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor42 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active42) : Colourable 13 13 F := by
  apply color42node43 F lin
  have h : 2 ^ active42.length - 1 = 0x7ffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLF2Q0
