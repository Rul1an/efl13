module
public import EFL13.M33Three.Root31.Color131Table
public import EFL13.M33Three.Root31.Color131_0002
@[expose] public section

namespace EFLM33Root31
open EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor131 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active131) : Colourable 13 13 F := by
  apply color131node43 F lin
  have h : 2 ^ active131.length - 1 = 0x7fffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLM33Root31
