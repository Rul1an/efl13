module
public import EFL13.F2Q0.Color48Table
public import EFL13.F2Q0.Color48_0001
@[expose] public section

namespace EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor48 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active48) : Colourable 13 13 F := by
  apply color48node49 F lin
  have h : 2 ^ active48.length - 1 = 0x3fffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLF2Q0
