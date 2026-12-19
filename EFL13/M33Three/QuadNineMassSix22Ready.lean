module
public import EFL13.M33Three.QuadNineMassSix22Cut00
public import EFL13.M33Three.QuadNineMassSix22Cut01
public import EFL13.M33Three.QuadNineMassSix22Cut02
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix22
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem last3 : later8 available 12 (full D) 3 125 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 20 cut3_0 (through8 20 19 cut3_20 (through8 39 18 cut3_39 (through8 57 68 cut3_57 last3))))
theorem last4 : later8 available 12 (full D) 4 39 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  (through8 0 9 cut4_0 (through8 9 5 cut4_9 (through8 14 5 cut4_14 (through8 19 4 cut4_19 (through8 23 4 cut4_23 (through8 27 4 cut4_27 (through8 31 4 cut4_31 (through8 35 4 cut4_35 last4))))))))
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
end EFL13M33Three.QuadNine.Stripe3.MassSix22
