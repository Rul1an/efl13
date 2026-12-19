module
public import EFL13.M33Three.QuadNineMassSix04Cut00
public import EFL13.M33Three.QuadNineMassSix04Cut01
public import EFL13.M33Three.QuadNineMassSix04Cut02
public import EFL13.M33Three.QuadNineMassSix04Cut03
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix04
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem last3 : later8 available 12 (full D) 3 127 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 17 cut3_0 (through8 17 14 cut3_17 (through8 31 18 cut3_31 (through8 49 78 cut3_49 last3))))
theorem last4 : later8 available 12 (full D) 4 39 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  (through8 0 5 cut4_0 (through8 5 5 cut4_5 (through8 10 5 cut4_10 (through8 15 5 cut4_15 (through8 20 3 cut4_20 (through8 23 3 cut4_23 (through8 26 3 cut4_26 (through8 29 3 cut4_29 (through8 32 4 cut4_32 (through8 36 3 cut4_36 last4))))))))))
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
end EFL13M33Three.QuadNine.Stripe3.MassSix04
