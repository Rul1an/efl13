module
public import EFL13.M33Three.QuadNineZ609Q0
public import EFL13.M33Three.QuadNineZ609Q1
public import EFL13.M33Three.QuadNineZ609Q2
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Z609
open Finset LL Route8
set_option maxHeartbeats 8200000
set_option maxRecDepth 16384
theorem last4 : later8 available 13 (full D) 4 52 = true := by decide +kernel
theorem all4 : later8 available 13 (full D) 4 0 = true :=
  (through8 0 10 cut4_0 (through8 10 8 cut4_10 (through8 18 9 cut4_18 (through8 27 7 cut4_27 (through8 34 6 cut4_34 (through8 40 9 cut4_40 (through8 49 3 cut4_49 last4)))))))
theorem checked : flow 4 4 13 available (full D) = true := by
  apply done8
  intro j hj
  rw [show maxima 4 4 13 = [4] by decide +kernel] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl
  · exact all4
theorem solved : Bank8 6 roots :=
  certify8 ls ok free table checked (by decide +kernel) tr
end EFL13M33Three.QuadNine.Stripe3.Z609
