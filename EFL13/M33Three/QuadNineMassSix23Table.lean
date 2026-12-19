module
public import EFL13.M33Three.QuadNineZ623Table
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix23
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
abbrev roots := Z623.roots
abbrev D := Z623.D
def B : Piles := fun j => if j = 0 then [(0,0,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff)] else Z623.B j
theorem table : Table8 7 roots D B := by
  intro i _
  by_cases h : i.val = 0
  · rw [h]
    decide +kernel
  · unfold B
    rw [ite_eq_right h]
    exact Z623.table i (by omega)
def available := trim8 7 B
end EFL13M33Three.QuadNine.Stripe3.MassSix23
