module
public import EFL13.M33Three.Root20.Color120Table
public import EFL13.M33Three.Root20.Color120_0016
@[expose] public section

namespace EFLM33Root20
open EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor120 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active120) : Colourable 13 13 F := by
  apply color120node461 F lin
  have h : 2 ^ active120.length - 1 = 0x3fffffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLM33Root20
