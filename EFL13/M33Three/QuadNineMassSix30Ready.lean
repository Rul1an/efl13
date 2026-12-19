module
public import EFL13.M33Three.QuadNineMassSix30Cut00
public import EFL13.M33Three.QuadNineMassSix30Cut01
public import EFL13.M33Three.QuadNineMassSix30Cut02
public import EFL13.M33Three.QuadNineMassSix30Cut03
public import EFL13.M33Three.QuadNineMassSix30Cut04
public import EFL13.M33Three.QuadNineMassSix30Cut05
public import EFL13.M33Three.QuadNineMassSix30Cut06
public import EFL13.M33Three.QuadNineMassSix30Cut07
public import EFL13.M33Three.QuadNineMassSix30Cut08
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix30
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem last3 : later8 available 12 (full D) 3 144 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 11 cut3_0 (through8 11 9 cut3_11 (through8 20 9 cut3_20 (through8 29 9 cut3_29 (through8 38 11 cut3_38 (through8 49 9 cut3_49 (through8 58 24 cut3_58 (through8 82 62 cut3_82 last3))))))))
theorem last4 : later8 available 12 (full D) 4 57 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  (through8 0 3 cut4_0 (through8 3 4 cut4_3 (through8 7 3 cut4_7 (through8 10 2 cut4_10 (through8 12 2 cut4_12 (through8 14 2 cut4_14 (through8 16 2 cut4_16 (through8 18 2 cut4_18 (through8 20 2 cut4_20 (through8 22 2 cut4_22 (through8 24 2 cut4_24 (through8 26 2 cut4_26 (through8 28 2 cut4_28 (through8 30 2 cut4_30 (through8 32 3 cut4_32 (through8 35 2 cut4_35 (through8 37 3 cut4_37 (through8 40 3 cut4_40 (through8 43 3 cut4_43 (through8 46 2 cut4_46 (through8 48 2 cut4_48 (through8 50 2 cut4_50 (through8 52 2 cut4_52 (through8 54 2 cut4_54 (through8 56 1 cut4_56 last4)))))))))))))))))))))))))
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
end EFL13M33Three.QuadNine.Stripe3.MassSix30
