module
public import EFL13.M33Three.QuadNineMassSix26Cut00
public import EFL13.M33Three.QuadNineMassSix26Cut01
public import EFL13.M33Three.QuadNineMassSix26Cut02
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix26
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem last3 : later8 available 12 (full D) 3 116 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 18 cut3_0 (through8 18 20 cut3_18 (through8 38 23 cut3_38 (through8 61 55 cut3_61 last3))))
theorem last4 : later8 available 12 (full D) 4 26 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  (through8 0 7 cut4_0 (through8 7 4 cut4_7 (through8 11 5 cut4_11 (through8 16 5 cut4_16 (through8 21 5 cut4_21 last4)))))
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
end EFL13M33Three.QuadNine.Stripe3.MassSix26
