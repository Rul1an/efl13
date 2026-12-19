module
public import EFL13.M33Three.QuadNineMassSix12Cut00
public import EFL13.M33Three.QuadNineMassSix12Cut01
public import EFL13.M33Three.QuadNineMassSix12Cut02
public import EFL13.M33Three.QuadNineMassSix12Cut03
public import EFL13.M33Three.QuadNineMassSix12Cut04
public import EFL13.M33Three.QuadNineMassSix12Cut05
public import EFL13.M33Three.QuadNineMassSix12Cut06
public import EFL13.M33Three.QuadNineMassSix12Cut07
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix12
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem last3 : later8 available 12 (full D) 3 141 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 10 cut3_0 (through8 10 9 cut3_10 (through8 19 7 cut3_19 (through8 26 10 cut3_26 (through8 36 9 cut3_36 (through8 45 11 cut3_45 (through8 56 15 cut3_56 (through8 71 70 cut3_71 last3))))))))
theorem last4 : later8 available 12 (full D) 4 48 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  (through8 0 3 cut4_0 (through8 3 2 cut4_3 (through8 5 2 cut4_5 (through8 7 2 cut4_7 (through8 9 2 cut4_9 (through8 11 2 cut4_11 (through8 13 2 cut4_13 (through8 15 2 cut4_15 (through8 17 2 cut4_17 (through8 19 2 cut4_19 (through8 21 2 cut4_21 (through8 23 2 cut4_23 (through8 25 2 cut4_25 (through8 27 2 cut4_27 (through8 29 2 cut4_29 (through8 31 2 cut4_31 (through8 33 2 cut4_33 (through8 35 2 cut4_35 (through8 37 2 cut4_37 (through8 39 2 cut4_39 (through8 41 2 cut4_41 (through8 43 2 cut4_43 (through8 45 2 cut4_45 (through8 47 1 cut4_47 last4))))))))))))))))))))))))
theorem checked : flow 4 4 12 available (full D) = true := by
  apply done8
  intro j hj
  rw [show maxima 4 4 12 = [3, 4] by decide +kernel] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl
  · exact all3
  · exact all4
theorem solved : Bank8 7 roots :=
  certify8 Z612.ls Z612.ok Z612.free table checked (by decide +kernel) Z612.tr
end EFL13M33Three.QuadNine.Stripe3.MassSix12
