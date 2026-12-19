module
public import EFL13.M33Three.QuadNineMassSix23Cut00
public import EFL13.M33Three.QuadNineMassSix23Cut01
public import EFL13.M33Three.QuadNineMassSix23Cut02
public import EFL13.M33Three.QuadNineMassSix23Cut03
public import EFL13.M33Three.QuadNineMassSix23Cut04
public import EFL13.M33Three.QuadNineMassSix23Cut05
public import EFL13.M33Three.QuadNineMassSix23Cut06
public import EFL13.M33Three.QuadNineMassSix23Cut07
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix23
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem last3 : later8 available 12 (full D) 3 138 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 9 cut3_0 (through8 9 7 cut3_9 (through8 16 8 cut3_16 (through8 24 7 cut3_24 (through8 31 7 cut3_31 (through8 38 9 cut3_38 (through8 47 14 cut3_47 (through8 61 77 cut3_61 last3))))))))
theorem last4 : later8 available 12 (full D) 4 41 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  (through8 0 3 cut4_0 (through8 3 2 cut4_3 (through8 5 2 cut4_5 (through8 7 2 cut4_7 (through8 9 2 cut4_9 (through8 11 2 cut4_11 (through8 13 2 cut4_13 (through8 15 2 cut4_15 (through8 17 2 cut4_17 (through8 19 2 cut4_19 (through8 21 1 cut4_21 (through8 22 1 cut4_22 (through8 23 1 cut4_23 (through8 24 2 cut4_24 (through8 26 2 cut4_26 (through8 28 2 cut4_28 (through8 30 2 cut4_30 (through8 32 2 cut4_32 (through8 34 2 cut4_34 (through8 36 2 cut4_36 (through8 38 2 cut4_38 (through8 40 1 cut4_40 last4))))))))))))))))))))))
theorem checked : flow 4 4 12 available (full D) = true := by
  apply done8
  intro j hj
  rw [show maxima 4 4 12 = [3, 4] by decide +kernel] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl
  · exact all3
  · exact all4
theorem solved : Bank8 7 roots :=
  certify8 Z623.ls Z623.ok Z623.free table checked (by decide +kernel) Z623.tr
end EFL13M33Three.QuadNine.Stripe3.MassSix23
