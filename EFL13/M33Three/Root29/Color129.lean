module
public import EFL13.M33Three.Root29.Color129Table
public import EFL13.M33Three.Root29.Color129_0001
@[expose] public section

namespace EFLM33Root29
open EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor129 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active129) : Colourable 13 13 F := by
  apply color129node37 F lin
  have h : 2 ^ active129.length - 1 = 0xfffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLM33Root29
