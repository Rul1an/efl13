module
public import EFL13.M31Three.Case15585
@[expose] public section
namespace EFLM31Three.Case15585P240
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case15585
def sources : List Nat := [4289, 4290, 4304, 4320, 4370, 4386, 4400, 4418, 4432, 4448, 4482, 4496, 4512, 4544, 4625, 4641]
def cases : List (Nat × Nat × Nat) := []
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  simp
end EFLM31Three.Case15585P240
