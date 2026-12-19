module
public import EFL13.M33Three.QuadNineMassSix19Cut00
public import EFL13.M33Three.QuadNineMassSix19Cut01
public import EFL13.M33Three.QuadNineMassSix19Cut02
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix19
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem last3 : later8 available 12 (full D) 3 119 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 18 cut3_0 (through8 18 15 cut3_18 (through8 33 17 cut3_33 (through8 50 69 cut3_50 last3))))
theorem last4 : later8 available 12 (full D) 4 31 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  (through8 0 7 cut4_0 (through8 7 5 cut4_7 (through8 12 4 cut4_12 (through8 16 4 cut4_16 (through8 20 4 cut4_20 (through8 24 4 cut4_24 (through8 28 3 cut4_28 last4)))))))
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
end EFL13M33Three.QuadNine.Stripe3.MassSix19
