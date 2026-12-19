module
public import EFL13.M33Three.Root28.Color128Table
public import EFL13.M33Three.Root28.Color128_0003
@[expose] public section

namespace EFLM33Root28
open EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor128 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active128) : Colourable 13 13 F := by
  apply color128node113 F lin
  have h : 2 ^ active128.length - 1 = 0x1fffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLM33Root28
