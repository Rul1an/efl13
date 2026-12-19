module
public import EFL13.M33Three.QuadNineZ605Q0
public import EFL13.M33Three.QuadNineZ605Q1
public import EFL13.M33Three.QuadNineZ605Q2
public import EFL13.M33Three.QuadNineZ605Q3
public import EFL13.M33Three.QuadNineZ605Q4
public import EFL13.M33Three.QuadNineZ605Q5
public import EFL13.M33Three.QuadNineZ605Q6
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Z605
open Finset LL Route8
set_option maxHeartbeats 8200000
set_option maxRecDepth 16384
theorem last4 : later8 available 13 (full D) 4 58 = true := by decide +kernel
theorem all4 : later8 available 13 (full D) 4 0 = true :=
  (through8 0 3 cut4_0 (through8 3 2 cut4_3 (through8 5 2 cut4_5 (through8 7 3 cut4_7 (through8 10 3 cut4_10 (through8 13 3 cut4_13 (through8 16 3 cut4_16 (through8 19 3 cut4_19 (through8 22 3 cut4_22 (through8 25 3 cut4_25 (through8 28 3 cut4_28 (through8 31 4 cut4_31 (through8 35 4 cut4_35 (through8 39 4 cut4_39 (through8 43 3 cut4_43 (through8 46 3 cut4_46 (through8 49 3 cut4_49 (through8 52 4 cut4_52 (through8 56 2 cut4_56 last4)))))))))))))))))))
theorem checked : flow 4 4 13 available (full D) = true := by
  apply done8
  intro j hj
  rw [show maxima 4 4 13 = [4] by decide +kernel] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl
  · exact all4
theorem solved : Bank8 6 roots :=
  certify8 ls ok free table checked (by decide +kernel) tr
end EFL13M33Three.QuadNine.Stripe3.Z605
