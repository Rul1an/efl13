module
public import EFL13.M33Three.QuadNineMassSix14Cut00
public import EFL13.M33Three.QuadNineMassSix14Cut01
public import EFL13.M33Three.QuadNineMassSix14Cut02
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix14
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem last3 : later8 available 12 (full D) 3 110 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 14 cut3_0 (through8 14 12 cut3_14 (through8 26 19 cut3_26 (through8 45 65 cut3_45 last3))))
theorem last4 : later8 available 12 (full D) 4 18 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  (through8 0 2 cut4_0 (through8 2 3 cut4_2 (through8 5 3 cut4_5 (through8 8 3 cut4_8 (through8 11 3 cut4_11 (through8 14 3 cut4_14 (through8 17 1 cut4_17 last4)))))))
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
end EFL13M33Three.QuadNine.Stripe3.MassSix14
