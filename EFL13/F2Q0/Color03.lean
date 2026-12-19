module
public import EFL13.F2Q0.Color03Table
public import EFL13.F2Q0.Color03_0000
@[expose] public section

namespace EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor03 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active03) : Colourable 13 13 F := by
  apply color03node37 F lin
  have h : 2 ^ active03.length - 1 = 0xffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLF2Q0
