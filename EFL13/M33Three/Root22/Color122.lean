module
public import EFL13.M33Three.Root22.Color122Table
public import EFL13.M33Three.Root22.Color122_0021
@[expose] public section

namespace EFLM33Root22
open EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor122 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active122) : Colourable 13 13 F := by
  apply color122node575 F lin
  have h : 2 ^ active122.length - 1 = 0x1ffffffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLM33Root22
