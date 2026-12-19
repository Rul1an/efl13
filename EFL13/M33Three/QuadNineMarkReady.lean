module
public import EFL13.M33Three.QuadNineMarkCut0
public import EFL13.M33Three.QuadNineMarkCut1
public import EFL13.M33Three.QuadNineMarkCut2
public import EFL13.M33Three.QuadNineMarkCut3
public import EFL13.M33Three.QuadNineMarkCut4
public import EFL13.M33Three.QuadNineMarkCut5
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Mark512
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem last4 : later8 available 13 (full D) 4 30 = true := by decide +kernel
theorem all4 : later8 available 13 (full D) 4 0 = true :=
  (through8 0 5 cut4_0 (through8 5 5 cut4_5 (through8 10 5 cut4_10 (through8 15 5 cut4_15 (through8 20 5 cut4_20 (through8 25 5 cut4_25 last4))))))
theorem checked : flow 4 4 13 available (full D) = true := by
  apply done8
  intro j hj
  rw [show maxima 4 4 13 = [4] by decide +kernel] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl
  · exact all4
theorem solved : Bank8 6 roots :=
  certify8 ls ok free table checked (by decide +kernel) tr
end EFL13M33Three.QuadNine.Stripe3.Mark512
