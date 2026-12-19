module
public import EFL13.M33Three.Root23.Color123Table
public import EFL13.M33Three.Root23.Color123_0006
@[expose] public section

namespace EFLM33Root23
open EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor123 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active123) : Colourable 13 13 F := by
  apply color123node217 F lin
  have h : 2 ^ active123.length - 1 = 0xffffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLM33Root23
