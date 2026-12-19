module
public import EFL13.M33Three.QuadNineZ631Table
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix31
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
abbrev roots := Z631.roots
abbrev D := Z631.D
def B : Piles := fun j => if j = 0 then [(0,0,0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)] else Z631.B j
theorem table : Table8 7 roots D B := by
  intro i _
  by_cases h : i.val = 0
  · rw [h]
    decide +kernel
  · unfold B
    rw [ite_eq_right h]
    exact Z631.table i (by omega)
def available := trim8 7 B
end EFL13M33Three.QuadNine.Stripe3.MassSix31
