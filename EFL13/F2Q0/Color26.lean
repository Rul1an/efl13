module
public import EFL13.F2Q0.Color26Table
public import EFL13.F2Q0.Color26_0000
@[expose] public section

namespace EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor26 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active26) : Colourable 13 13 F := by
  apply color26node41 F lin
  have h : 2 ^ active26.length - 1 = 0x3ffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLF2Q0
