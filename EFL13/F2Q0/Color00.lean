module
public import EFL13.F2Q0.Color00Table
public import EFL13.F2Q0.Color00_0049
@[expose] public section

namespace EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor00 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active00) : Colourable 13 13 F := by
  apply color00node1609 F lin
  have h : 2 ^ active00.length - 1 = 0x3fffffffffffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLF2Q0
