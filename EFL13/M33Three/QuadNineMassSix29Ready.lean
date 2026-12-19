module
public import EFL13.M33Three.QuadNineMassSix29Cut00
public import EFL13.M33Three.QuadNineMassSix29Cut01
public import EFL13.M33Three.QuadNineMassSix29Cut02
public import EFL13.M33Three.QuadNineMassSix29Cut03
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix29
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem last3 : later8 available 12 (full D) 3 130 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 21 cut3_0 (through8 21 17 cut3_21 (through8 38 16 cut3_38 (through8 54 76 cut3_54 last3))))
theorem last4 : later8 available 12 (full D) 4 48 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  (through8 0 8 cut4_0 (through8 8 5 cut4_8 (through8 13 5 cut4_13 (through8 18 6 cut4_18 (through8 24 6 cut4_24 (through8 30 6 cut4_30 (through8 36 5 cut4_36 (through8 41 4 cut4_41 (through8 45 3 cut4_45 last4)))))))))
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
end EFL13M33Three.QuadNine.Stripe3.MassSix29
