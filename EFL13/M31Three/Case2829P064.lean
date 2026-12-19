module
public import EFL13.M31Three.Case2829
@[expose] public section
namespace EFLM31Three.Case2829P064
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case2829
def sources : List Nat := [216, 225, 226, 228, 232, 240, 263, 267, 269, 270, 275, 277, 278, 281, 282, 284]
def cases : List (Nat × Nat × Nat) := [(216, 323, 900), (216, 325, 898), (216, 387, 836), (216, 389, 834)]
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem c0 : Sol (es ++ triple (216, 323, 900)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5342,[216, 1026, 4100]),(1351,[323, 1028]),(2950,[900, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c1 : Sol (es ++ triple (216, 325, 898)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5342,[216, 1026, 4100]),(2375,[325, 2050]),(1926,[898, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c2 : Sol (es ++ triple (216, 387, 836)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5342,[216, 1026, 4100]),(1415,[387, 1028]),(2886,[836, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c3 : Sol (es ++ triple (216, 389, 834)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5342,[216, 1026, 4100]),(2439,[389, 2050]),(1862,[834, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  apply cons_all (P := fun t => Sol (es ++ triple t)) c0; apply cons_all (P := fun t => Sol (es ++ triple t)) c1; apply cons_all (P := fun t => Sol (es ++ triple t)) c2; apply cons_all (P := fun t => Sol (es ++ triple t)) c3; simp
end EFLM31Three.Case2829P064
