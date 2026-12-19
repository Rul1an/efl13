module
public import EFL13.F2Q0.Color46Table
public import EFL13.F2Q0.Color46_0001
@[expose] public section

namespace EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor46 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active46) : Colourable 13 13 F := by
  apply color46node45 F lin
  have h : 2 ^ active46.length - 1 = 0xfffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLF2Q0
