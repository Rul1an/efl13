module
public import EFL13.M33Three.QuadNineMassSix07Cut00
public import EFL13.M33Three.QuadNineMassSix07Cut01
public import EFL13.M33Three.QuadNineMassSix07Cut02
public import EFL13.M33Three.QuadNineMassSix07Cut03
public import EFL13.M33Three.QuadNineMassSix07Cut04
public import EFL13.M33Three.QuadNineMassSix07Cut05
public import EFL13.M33Three.QuadNineMassSix07Cut06
public import EFL13.M33Three.QuadNineMassSix07Cut07
public import EFL13.M33Three.QuadNineMassSix07Cut08
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix07
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem last3 : later8 available 12 (full D) 3 144 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 9 cut3_0 (through8 9 9 cut3_9 (through8 18 9 cut3_18 (through8 27 8 cut3_27 (through8 35 7 cut3_35 (through8 42 8 cut3_42 (through8 50 10 cut3_50 (through8 60 84 cut3_60 last3))))))))
theorem last4 : later8 available 12 (full D) 4 52 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  (through8 0 3 cut4_0 (through8 3 3 cut4_3 (through8 6 2 cut4_6 (through8 8 2 cut4_8 (through8 10 2 cut4_10 (through8 12 2 cut4_12 (through8 14 2 cut4_14 (through8 16 2 cut4_16 (through8 18 2 cut4_18 (through8 20 2 cut4_20 (through8 22 2 cut4_22 (through8 24 2 cut4_24 (through8 26 2 cut4_26 (through8 28 2 cut4_28 (through8 30 2 cut4_30 (through8 32 1 cut4_32 (through8 33 1 cut4_33 (through8 34 1 cut4_34 (through8 35 1 cut4_35 (through8 36 2 cut4_36 (through8 38 1 cut4_38 (through8 39 2 cut4_39 (through8 41 2 cut4_41 (through8 43 2 cut4_43 (through8 45 2 cut4_45 (through8 47 2 cut4_47 (through8 49 2 cut4_49 (through8 51 1 cut4_51 last4))))))))))))))))))))))))))))
theorem checked : flow 4 4 12 available (full D) = true := by
  apply done8
  intro j hj
  rw [show maxima 4 4 12 = [3, 4] by decide +kernel] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl
  · exact all3
  · exact all4
theorem solved : Bank8 7 roots :=
  certify8 Z607.ls Z607.ok Z607.free table checked (by decide +kernel) Z607.tr
end EFL13M33Three.QuadNine.Stripe3.MassSix07
