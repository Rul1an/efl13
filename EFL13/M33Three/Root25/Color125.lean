module
public import EFL13.M33Three.Root25.Color125Table
public import EFL13.M33Three.Root25.Color125_0009
@[expose] public section

namespace EFLM33Root25
open EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor125 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active125) : Colourable 13 13 F := by
  apply color125node291 F lin
  have h : 2 ^ active125.length - 1 = 0x7ffffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLM33Root25
