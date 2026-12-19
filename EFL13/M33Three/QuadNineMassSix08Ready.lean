module
public import EFL13.M33Three.QuadNineMassSix08Cut00
public import EFL13.M33Three.QuadNineMassSix08Cut01
public import EFL13.M33Three.QuadNineMassSix08Cut02
public import EFL13.M33Three.QuadNineMassSix08Cut03
public import EFL13.M33Three.QuadNineMassSix08Cut04
public import EFL13.M33Three.QuadNineMassSix08Cut05
public import EFL13.M33Three.QuadNineMassSix08Cut06
public import EFL13.M33Three.QuadNineMassSix08Cut07
public import EFL13.M33Three.QuadNineMassSix08Cut08
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix08
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem last3 : later8 available 12 (full D) 3 141 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 9 cut3_0 (through8 9 9 cut3_9 (through8 18 8 cut3_18 (through8 26 10 cut3_26 (through8 36 8 cut3_36 (through8 44 9 cut3_44 (through8 53 13 cut3_53 (through8 66 75 cut3_66 last3))))))))
theorem last4 : later8 available 12 (full D) 4 48 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  (through8 0 3 cut4_0 (through8 3 3 cut4_3 (through8 6 2 cut4_6 (through8 8 2 cut4_8 (through8 10 2 cut4_10 (through8 12 2 cut4_12 (through8 14 2 cut4_14 (through8 16 2 cut4_16 (through8 18 2 cut4_18 (through8 20 2 cut4_20 (through8 22 2 cut4_22 (through8 24 2 cut4_24 (through8 26 2 cut4_26 (through8 28 1 cut4_28 (through8 29 1 cut4_29 (through8 30 1 cut4_30 (through8 31 2 cut4_31 (through8 33 2 cut4_33 (through8 35 2 cut4_35 (through8 37 2 cut4_37 (through8 39 2 cut4_39 (through8 41 2 cut4_41 (through8 43 2 cut4_43 (through8 45 2 cut4_45 (through8 47 1 cut4_47 last4)))))))))))))))))))))))))
theorem checked : flow 4 4 12 available (full D) = true := by
  apply done8
  intro j hj
  rw [show maxima 4 4 12 = [3, 4] by decide +kernel] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl
  · exact all3
  · exact all4
theorem solved : Bank8 7 roots :=
  certify8 Z608.ls Z608.ok Z608.free table checked (by decide +kernel) Z608.tr
end EFL13M33Three.QuadNine.Stripe3.MassSix08
