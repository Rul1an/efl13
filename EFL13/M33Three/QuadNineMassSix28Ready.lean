module
public import EFL13.M33Three.QuadNineMassSix28Cut00
public import EFL13.M33Three.QuadNineMassSix28Cut01
public import EFL13.M33Three.QuadNineMassSix28Cut02
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix28
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem last3 : later8 available 12 (full D) 3 122 = true := by decide +kernel
theorem all3 : later8 available 12 (full D) 3 0 = true :=
  (through8 0 20 cut3_0 (through8 20 17 cut3_20 (through8 37 18 cut3_37 (through8 55 67 cut3_55 last3))))
theorem last4 : later8 available 12 (full D) 4 35 = true := by decide +kernel
theorem all4 : later8 available 12 (full D) 4 0 = true :=
  (through8 0 7 cut4_0 (through8 7 6 cut4_7 (through8 13 4 cut4_13 (through8 17 4 cut4_17 (through8 21 4 cut4_21 (through8 25 4 cut4_25 (through8 29 4 cut4_29 (through8 33 2 cut4_33 last4))))))))
theorem checked : flow 4 4 12 available (full D) = true := by
  apply done8
  intro j hj
  rw [show maxima 4 4 12 = [3, 4] by decide +kernel] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl
  · exact all3
  · exact all4
theorem solved : Bank8 7 roots :=
  certify8 Z628.ls Z628.ok Z628.free table checked (by decide +kernel) Z628.tr
end EFL13M33Three.QuadNine.Stripe3.MassSix28
