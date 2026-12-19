module
public import EFL13.F2Q0.Color39Table
public import EFL13.F2Q0.Color39_0001
@[expose] public section

namespace EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor39 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active39) : Colourable 13 13 F := by
  apply color39node45 F lin
  have h : 2 ^ active39.length - 1 = 0xfffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLF2Q0
