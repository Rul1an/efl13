module
public import EFL13.M33Three.QuadNineZ625Done
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix25
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
abbrev roots := Z625.roots
abbrev D := Z625.D
def B : Piles := fun j => if j = 0 then [(0,0,0x0)] else Z625.B j
theorem table : Table8 7 roots D B := by
  intro i _
  by_cases h : i.val = 0
  · rw [h]
    decide +kernel
  · unfold B
    rw [ite_eq_right h]
    exact Z625.table i (by omega)
def available := trim8 7 B
theorem cut3_0 : part8 available 12 (full D) 3 0 60 = true := Strips.even_strips rfl (by decide +kernel)
theorem last3 : later8 available 12 (full D) 3 60 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 60 cut3_0 last3)
theorem last4 : later8 available 12 (full D) 4 0 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  last4
theorem checked : flow 4 4 12 available (full D) = true := by
  apply done8
  intro j hj
  rw [show maxima 4 4 12 = [3, 4] by decide +kernel] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl
  · exact all3
  · exact all4
theorem solved : Bank8 7 roots :=
  certify8 Z625.ls Z625.ok Z625.free table checked (by decide +kernel) Z625.tr
end EFL13M33Three.QuadNine.Stripe3.MassSix25
