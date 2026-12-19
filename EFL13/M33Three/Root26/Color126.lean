module
public import EFL13.M33Three.Root26.Color126Table
public import EFL13.M33Three.Root26.Color126_0003
@[expose] public section

namespace EFLM33Root26
open EFLF2Q0
open EFLTree EFLBitCheck EFLPacked
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rootColor126 (F : Nat → Prop) (lin : Linear 13 F)
    (cover : ∀ a, F a → a ∈ active126) : Colourable 13 13 F := by
  apply color126node81 F lin
  have h : 2 ^ active126.length - 1 = 0x3ffffffffffffffffffffffffffffffff := by decide +kernel
  rw [← h]
  exact inv_full cover

end EFLM33Root26
