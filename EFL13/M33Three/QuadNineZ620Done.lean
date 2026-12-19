module
public import EFL13.M33Three.QuadNineZ620Q0
public import EFL13.M33Three.QuadNineZ620Q1
public import EFL13.M33Three.QuadNineZ620Q2
public import EFL13.M33Three.QuadNineZ620Q3
public import EFL13.M33Three.QuadNineZ620Q4
public import EFL13.M33Three.QuadNineZ620Q5
public import EFL13.M33Three.QuadNineZ620Q6
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Z620
open Finset LL Route8
set_option maxHeartbeats 8200000
set_option maxRecDepth 16384
theorem last4 : later8 available 13 (full D) 4 62 = true := by decide +kernel
theorem all4 : later8 available 13 (full D) 4 0 = true :=
  (through8 0 4 cut4_0 (through8 4 2 cut4_4 (through8 6 3 cut4_6 (through8 9 2 cut4_9 (through8 11 3 cut4_11 (through8 14 3 cut4_14 (through8 17 3 cut4_17 (through8 20 3 cut4_20 (through8 23 3 cut4_23 (through8 26 3 cut4_26 (through8 29 3 cut4_29 (through8 32 3 cut4_32 (through8 35 4 cut4_35 (through8 39 4 cut4_39 (through8 43 4 cut4_43 (through8 47 4 cut4_47 (through8 51 3 cut4_51 (through8 54 4 cut4_54 (through8 58 4 cut4_58 last4)))))))))))))))))))
theorem checked : flow 4 4 13 available (full D) = true := by
  apply done8
  intro j hj
  rw [show maxima 4 4 13 = [4] by decide +kernel] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl
  · exact all4
theorem solved : Bank8 6 roots :=
  certify8 ls ok free table checked (by decide +kernel) tr
end EFL13M33Three.QuadNine.Stripe3.Z620
