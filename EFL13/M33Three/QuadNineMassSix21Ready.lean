module
public import EFL13.M33Three.QuadNineMassSix21Cut00
public import EFL13.M33Three.QuadNineMassSix21Cut01
public import EFL13.M33Three.QuadNineMassSix21Cut02
public import EFL13.M33Three.QuadNineMassSix21Cut03
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix21
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem last3 : later8 available 12 (full D) 3 114 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 10 cut3_0 (through8 10 10 cut3_10 (through8 20 13 cut3_20 (through8 33 23 cut3_33 (through8 56 58 cut3_56 last3)))))
theorem last4 : later8 available 12 (full D) 4 20 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  (through8 0 2 cut4_0 (through8 2 2 cut4_2 (through8 4 2 cut4_4 (through8 6 2 cut4_6 (through8 8 2 cut4_8 (through8 10 2 cut4_10 (through8 12 3 cut4_12 (through8 15 3 cut4_15 (through8 18 2 cut4_18 last4)))))))))
theorem checked : flow 4 4 12 available (full D) = true := by
  apply done8
  intro j hj
  rw [show maxima 4 4 12 = [3, 4] by decide +kernel] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl
  · exact all3
  · exact all4
theorem solved : Bank8 7 roots :=
  certify8 Z621.ls Z621.ok Z621.free table checked (by decide +kernel) Z621.tr
end EFL13M33Three.QuadNine.Stripe3.MassSix21
