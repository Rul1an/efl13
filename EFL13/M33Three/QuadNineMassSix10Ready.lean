module
public import EFL13.M33Three.QuadNineMassSix10Cut00
public import EFL13.M33Three.QuadNineMassSix10Cut01
public import EFL13.M33Three.QuadNineMassSix10Cut02
public import EFL13.M33Three.QuadNineMassSix10Cut03
public import EFL13.M33Three.QuadNineMassSix10Cut04
public import EFL13.M33Three.QuadNineMassSix10Cut05
public import EFL13.M33Three.QuadNineMassSix10Cut06
public import EFL13.M33Three.QuadNineMassSix10Cut07
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix10
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem last3 : later8 available 12 (full D) 3 140 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 10 cut3_0 (through8 10 9 cut3_10 (through8 19 9 cut3_19 (through8 28 8 cut3_28 (through8 36 8 cut3_36 (through8 44 10 cut3_44 (through8 54 22 cut3_54 (through8 76 64 cut3_76 last3))))))))
theorem last4 : later8 available 12 (full D) 4 45 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  (through8 0 3 cut4_0 (through8 3 3 cut4_3 (through8 6 2 cut4_6 (through8 8 2 cut4_8 (through8 10 2 cut4_10 (through8 12 2 cut4_12 (through8 14 2 cut4_14 (through8 16 2 cut4_16 (through8 18 2 cut4_18 (through8 20 3 cut4_20 (through8 23 2 cut4_23 (through8 25 2 cut4_25 (through8 27 1 cut4_27 (through8 28 2 cut4_28 (through8 30 2 cut4_30 (through8 32 2 cut4_32 (through8 34 2 cut4_34 (through8 36 2 cut4_36 (through8 38 2 cut4_38 (through8 40 2 cut4_40 (through8 42 2 cut4_42 (through8 44 1 cut4_44 last4))))))))))))))))))))))
theorem checked : flow 4 4 12 available (full D) = true := by
  apply done8
  intro j hj
  rw [show maxima 4 4 12 = [3, 4] by decide +kernel] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl
  · exact all3
  · exact all4
theorem solved : Bank8 7 roots :=
  certify8 Z610.ls Z610.ok Z610.free table checked (by decide +kernel) Z610.tr
end EFL13M33Three.QuadNine.Stripe3.MassSix10
