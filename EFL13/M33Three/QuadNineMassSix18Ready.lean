module
public import EFL13.M33Three.QuadNineMassSix18Cut00
public import EFL13.M33Three.QuadNineMassSix18Cut01
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix18
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem last3 : later8 available 12 (full D) 3 105 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 40 cut3_0 (through8 40 65 cut3_40 last3))
theorem last4 : later8 available 12 (full D) 4 27 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  (through8 0 15 cut4_0 (through8 15 11 cut4_15 (through8 26 1 cut4_26 last4)))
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
end EFL13M33Three.QuadNine.Stripe3.MassSix18
