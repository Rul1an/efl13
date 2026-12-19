module
public import EFL13.M33Three.QuadNineZ601Q0
public import EFL13.M33Three.QuadNineZ601Q1
public import EFL13.M33Three.QuadNineZ601Q2
public import EFL13.M33Three.QuadNineZ601Q3
public import EFL13.M33Three.QuadNineZ601Q4
public import EFL13.M33Three.QuadNineZ601Q5
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Z601
open Finset LL Route8
set_option maxHeartbeats 8200000
set_option maxRecDepth 16384
theorem last4 : later8 available 13 (full D) 4 58 = true := by decide +kernel
theorem all4 : later8 available 13 (full D) 4 0 = true :=
  (through8 0 4 cut4_0 (through8 4 3 cut4_4 (through8 7 3 cut4_7 (through8 10 3 cut4_10 (through8 13 3 cut4_13 (through8 16 3 cut4_16 (through8 19 3 cut4_19 (through8 22 3 cut4_22 (through8 25 3 cut4_25 (through8 28 3 cut4_28 (through8 31 3 cut4_31 (through8 34 4 cut4_34 (through8 38 3 cut4_38 (through8 41 4 cut4_41 (through8 45 3 cut4_45 (through8 48 3 cut4_48 (through8 51 4 cut4_51 (through8 55 3 cut4_55 last4))))))))))))))))))
theorem checked : flow 4 4 13 available (full D) = true := by
  apply done8
  intro j hj
  rw [show maxima 4 4 13 = [4] by decide +kernel] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl
  · exact all4
theorem solved : Bank8 6 roots :=
  certify8 ls ok free table checked (by decide +kernel) tr
end EFL13M33Three.QuadNine.Stripe3.Z601
