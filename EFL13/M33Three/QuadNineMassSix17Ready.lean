module
public import EFL13.M33Three.QuadNineMassSix17Cut00
public import EFL13.M33Three.QuadNineMassSix17Cut01
public import EFL13.M33Three.QuadNineMassSix17Cut02
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix17
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem last3 : later8 available 12 (full D) 3 115 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 15 cut3_0 (through8 15 18 cut3_15 (through8 33 18 cut3_33 (through8 51 64 cut3_51 last3))))
theorem last4 : later8 available 12 (full D) 4 24 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  (through8 0 6 cut4_0 (through8 6 4 cut4_6 (through8 10 4 cut4_10 (through8 14 4 cut4_14 (through8 18 4 cut4_18 (through8 22 2 cut4_22 last4))))))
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
end EFL13M33Three.QuadNine.Stripe3.MassSix17
