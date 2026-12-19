module
public import EFL13.F2Q0.Color38Table
public import EFL13.F2Q0.Color38_0000
@[expose] public section

namespace EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor38 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active38) : Colourable 13 13 F := by
  apply color38node41 F lin
  have h : 2 ^ active38.length - 1 = 0x7ffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLF2Q0
