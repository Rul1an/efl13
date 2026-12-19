module
public import EFL13.M33Three.QuadNineMassSix01Cut00
public import EFL13.M33Three.QuadNineMassSix01Cut01
public import EFL13.M33Three.QuadNineMassSix01Cut02
public import EFL13.M33Three.QuadNineMassSix01Cut03
public import EFL13.M33Three.QuadNineMassSix01Cut04
public import EFL13.M33Three.QuadNineMassSix01Cut05
public import EFL13.M33Three.QuadNineMassSix01Cut06
public import EFL13.M33Three.QuadNineMassSix01Cut07
public import EFL13.M33Three.QuadNineMassSix01Cut08
public import EFL13.M33Three.QuadNineMassSix01Cut09
public import EFL13.M33Three.QuadNineMassSix01Cut10
public import EFL13.M33Three.QuadNineMassSix01Cut11
public import EFL13.M33Three.QuadNineMassSix01Cut12
public import EFL13.M33Three.QuadNineMassSix01Cut13
public import EFL13.M33Three.QuadNineMassSix01Cut14
public import EFL13.M33Three.QuadNineMassSix01Cut15
public import EFL13.M33Three.QuadNineMassSix01Cut16
public import EFL13.M33Three.QuadNineMassSix01Cut17
public import EFL13.M33Three.QuadNineMassSix01Cut18
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix01
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem last3 : later8 available 12 (full D) 3 160 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 4 cut3_0 (through8 4 3 cut3_4 (through8 7 3 cut3_7 (through8 10 3 cut3_10 (through8 13 3 cut3_13 (through8 16 4 cut3_16 (through8 20 3 cut3_20 (through8 23 3 cut3_23 (through8 26 3 cut3_26 (through8 29 4 cut3_29 (through8 33 3 cut3_33 (through8 36 5 cut3_36 (through8 41 4 cut3_41 (through8 45 4 cut3_45 (through8 49 10 cut3_49 (through8 59 10 cut3_59 (through8 69 25 cut3_69 (through8 94 66 cut3_94 last3))))))))))))))))))
theorem last4 : later8 available 12 (full D) 4 58 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  (through8 0 1 cut4_0 (through8 1 1 cut4_1 (through8 2 1 cut4_2 (through8 3 1 cut4_3 (through8 4 1 cut4_4 (through8 5 1 cut4_5 (through8 6 1 cut4_6 (through8 7 1 cut4_7 (through8 8 1 cut4_8 (through8 9 1 cut4_9 (through8 10 1 cut4_10 (through8 11 1 cut4_11 (through8 12 1 cut4_12 (through8 13 1 cut4_13 (through8 14 1 cut4_14 (through8 15 1 cut4_15 (through8 16 1 cut4_16 (through8 17 1 cut4_17 (through8 18 1 cut4_18 (through8 19 1 cut4_19 (through8 20 1 cut4_20 (through8 21 1 cut4_21 (through8 22 1 cut4_22 (through8 23 1 cut4_23 (through8 24 1 cut4_24 (through8 25 1 cut4_25 (through8 26 1 cut4_26 (through8 27 1 cut4_27 (through8 28 1 cut4_28 (through8 29 1 cut4_29 (through8 30 1 cut4_30 (through8 31 1 cut4_31 (through8 32 1 cut4_32 (through8 33 1 cut4_33 (through8 34 1 cut4_34 (through8 35 1 cut4_35 (through8 36 1 cut4_36 (through8 37 1 cut4_37 (through8 38 1 cut4_38 (through8 39 1 cut4_39 (through8 40 1 cut4_40 (through8 41 1 cut4_41 (through8 42 1 cut4_42 (through8 43 1 cut4_43 (through8 44 1 cut4_44 (through8 45 1 cut4_45 (through8 46 1 cut4_46 (through8 47 1 cut4_47 (through8 48 1 cut4_48 (through8 49 1 cut4_49 (through8 50 1 cut4_50 (through8 51 1 cut4_51 (through8 52 1 cut4_52 (through8 53 1 cut4_53 (through8 54 1 cut4_54 (through8 55 1 cut4_55 (through8 56 1 cut4_56 (through8 57 1 cut4_57 last4))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem checked : flow 4 4 12 available (full D) = true := by
  apply done8
  intro j hj
  rw [show maxima 4 4 12 = [3, 4] by decide +kernel] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl
  · exact all3
  · exact all4
theorem solved : Bank8 7 roots :=
  certify8 Z601.ls Z601.ok Z601.free table checked (by decide +kernel) Z601.tr
end EFL13M33Three.QuadNine.Stripe3.MassSix01
