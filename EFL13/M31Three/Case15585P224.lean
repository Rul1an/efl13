module
public import EFL13.M31Three.Case15585
@[expose] public section
namespace EFLM31Three.Case15585P224
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case15585
def sources : List Nat := [4115, 4131, 4145, 4146, 4163, 4177, 4178, 4193, 4194, 4208, 4227, 4241, 4242, 4257, 4258, 4272]
def cases : List (Nat × Nat × Nat) := []
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  simp
end EFLM31Three.Case15585P224
