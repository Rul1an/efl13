module
public import EFL13.M33Three.QuadNineZ700Q0
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Z700
open Finset LL Route8
set_option maxHeartbeats 8200000
set_option maxRecDepth 16384
theorem last3 : later8 available 12 (full D) 3 91 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 91 cut3_0 last3)
theorem last4 : later8 available 12 (full D) 4 24 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  (through8 0 18 cut4_0 (through8 18 6 cut4_18 last4))
theorem checked : flow 4 4 12 available (full D) = true := by
  apply done8
  intro j hj
  rw [show maxima 4 4 12 = [3, 4] by decide +kernel] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl
  · exact all3
  · exact all4
theorem solved : Bank8 7 roots :=
  certify8 ls ok free table checked (by decide +kernel) tr
end EFL13M33Three.QuadNine.Stripe3.Z700
