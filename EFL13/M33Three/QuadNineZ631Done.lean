module
public import EFL13.M33Three.QuadNineZ631Q0
public import EFL13.M33Three.QuadNineZ631Q1
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Z631
open Finset LL Route8
set_option maxHeartbeats 8200000
set_option maxRecDepth 16384
theorem last4 : later8 available 13 (full D) 4 54 = true := by decide +kernel
theorem all4 : later8 available 13 (full D) 4 0 = true :=
  (through8 0 12 cut4_0 (through8 12 9 cut4_12 (through8 21 10 cut4_21 (through8 31 11 cut4_31 (through8 42 10 cut4_42 (through8 52 2 cut4_52 last4))))))
theorem checked : flow 4 4 13 available (full D) = true := by
  apply done8
  intro j hj
  rw [show maxima 4 4 13 = [4] by decide +kernel] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl
  · exact all4
theorem solved : Bank8 6 roots :=
  certify8 ls ok free table checked (by decide +kernel) tr
end EFL13M33Three.QuadNine.Stripe3.Z631
