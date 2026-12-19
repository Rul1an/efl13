module
public import EFL13.M33Three.QuadNineMassSix00Cut00
public import EFL13.M33Three.QuadNineMassSix00Cut01
public import EFL13.M33Three.QuadNineMassSix00Cut02
public import EFL13.M33Three.QuadNineMassSix00Cut03
public import EFL13.M33Three.QuadNineMassSix00Cut04
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix00
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem last3 : later8 available 12 (full D) 3 132 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 7 cut3_0 (through8 7 8 cut3_7 (through8 15 6 cut3_15 (through8 21 7 cut3_21 (through8 28 7 cut3_28 (through8 35 9 cut3_35 (through8 44 19 cut3_44 (through8 63 69 cut3_63 last3))))))))
theorem last4 : later8 available 12 (full D) 4 26 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  (through8 0 3 cut4_0 (through8 3 2 cut4_3 (through8 5 3 cut4_5 (through8 8 2 cut4_8 (through8 10 2 cut4_10 (through8 12 2 cut4_12 (through8 14 2 cut4_14 (through8 16 2 cut4_16 (through8 18 2 cut4_18 (through8 20 2 cut4_20 (through8 22 2 cut4_22 (through8 24 2 cut4_24 last4))))))))))))
theorem checked : flow 4 4 12 available (full D) = true := by
  apply done8
  intro j hj
  rw [show maxima 4 4 12 = [3, 4] by decide +kernel] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl
  · exact all3
  · exact all4
theorem solved : Bank8 7 roots :=
  certify8 Z600.ls Z600.ok Z600.free table checked (by decide +kernel) Z600.tr
end EFL13M33Three.QuadNine.Stripe3.MassSix00
