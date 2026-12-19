module
public import EFL13.M33Three.QuadNineMassSix06Cut00
public import EFL13.M33Three.QuadNineMassSix06Cut01
public import EFL13.M33Three.QuadNineMassSix06Cut02
public import EFL13.M33Three.QuadNineMassSix06Cut03
public import EFL13.M33Three.QuadNineMassSix06Cut04
public import EFL13.M33Three.QuadNineMassSix06Cut05
public import EFL13.M33Three.QuadNineMassSix06Cut06
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix06
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem last3 : later8 available 12 (full D) 3 138 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 10 cut3_0 (through8 10 10 cut3_10 (through8 20 8 cut3_20 (through8 28 10 cut3_28 (through8 38 9 cut3_38 (through8 47 17 cut3_47 (through8 64 74 cut3_64 last3)))))))
theorem last4 : later8 available 12 (full D) 4 46 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  (through8 0 4 cut4_0 (through8 4 2 cut4_4 (through8 6 2 cut4_6 (through8 8 3 cut4_8 (through8 11 3 cut4_11 (through8 14 3 cut4_14 (through8 17 3 cut4_17 (through8 20 3 cut4_20 (through8 23 3 cut4_23 (through8 26 2 cut4_26 (through8 28 2 cut4_28 (through8 30 2 cut4_30 (through8 32 2 cut4_32 (through8 34 2 cut4_34 (through8 36 2 cut4_36 (through8 38 2 cut4_38 (through8 40 2 cut4_40 (through8 42 2 cut4_42 (through8 44 2 cut4_44 last4)))))))))))))))))))
theorem checked : flow 4 4 12 available (full D) = true := by
  apply done8
  intro j hj
  rw [show maxima 4 4 12 = [3, 4] by decide +kernel] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl
  · exact all3
  · exact all4
theorem solved : Bank8 7 roots :=
  certify8 Z606.ls Z606.ok Z606.free table checked (by decide +kernel) Z606.tr
end EFL13M33Three.QuadNine.Stripe3.MassSix06
