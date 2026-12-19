module
public import EFL13.M33Three.QuadNineMassSix09Cut00
public import EFL13.M33Three.QuadNineMassSix09Cut01
public import EFL13.M33Three.QuadNineMassSix09Cut02
public import EFL13.M33Three.QuadNineMassSix09Cut03
public import EFL13.M33Three.QuadNineMassSix09Cut04
public import EFL13.M33Three.QuadNineMassSix09Cut05
public import EFL13.M33Three.QuadNineMassSix09Cut06
public import EFL13.M33Three.QuadNineMassSix09Cut07
public import EFL13.M33Three.QuadNineMassSix09Cut08
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix09
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem last3 : later8 available 12 (full D) 3 144 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 10 cut3_0 (through8 10 9 cut3_10 (through8 19 8 cut3_19 (through8 27 9 cut3_27 (through8 36 8 cut3_36 (through8 44 9 cut3_44 (through8 53 11 cut3_53 (through8 64 80 cut3_64 last3))))))))
theorem last4 : later8 available 12 (full D) 4 52 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  (through8 0 3 cut4_0 (through8 3 3 cut4_3 (through8 6 3 cut4_6 (through8 9 2 cut4_9 (through8 11 2 cut4_11 (through8 13 2 cut4_13 (through8 15 2 cut4_15 (through8 17 2 cut4_17 (through8 19 2 cut4_19 (through8 21 2 cut4_21 (through8 23 2 cut4_23 (through8 25 2 cut4_25 (through8 27 2 cut4_27 (through8 29 2 cut4_29 (through8 31 2 cut4_31 (through8 33 1 cut4_33 (through8 34 1 cut4_34 (through8 35 1 cut4_35 (through8 36 2 cut4_36 (through8 38 2 cut4_38 (through8 40 2 cut4_40 (through8 42 2 cut4_42 (through8 44 2 cut4_44 (through8 46 2 cut4_46 (through8 48 2 cut4_48 (through8 50 2 cut4_50 last4))))))))))))))))))))))))))
theorem checked : flow 4 4 12 available (full D) = true := by
  apply done8
  intro j hj
  rw [show maxima 4 4 12 = [3, 4] by decide +kernel] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl
  · exact all3
  · exact all4
theorem solved : Bank8 7 roots :=
  certify8 Z609.ls Z609.ok Z609.free table checked (by decide +kernel) Z609.tr
end EFL13M33Three.QuadNine.Stripe3.MassSix09
