module
public import EFL13.M31Three.Case2829
@[expose] public section
namespace EFLM31Three.Case2829P096
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case2829
def sources : List Nat := [337, 338, 340, 344, 353, 354, 356, 360, 368, 387, 389, 390, 393, 394, 396, 401]
def cases : List (Nat × Nat × Nat) := [(337, 390, 712), (337, 394, 708), (337, 396, 706), (338, 389, 712), (338, 393, 708), (340, 387, 712), (340, 393, 706), (344, 387, 708), (344, 389, 706), (390, 1161, 1808), (390, 1169, 1800), (390, 1289, 1680), (390, 1297, 1672), (390, 2185, 2832), (390, 2193, 2824), (390, 2313, 2704), (390, 2321, 2696)]
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem c0 : Sol (es ++ triple (337, 390, 712)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5463,[337, 1026, 4100]),(390,[390]),(3790,[712, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c1 : Sol (es ++ triple (337, 394, 708)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5463,[337, 1026, 4100]),(1422,[394, 1028]),(2758,[708, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c2 : Sol (es ++ triple (337, 396, 706)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5463,[337, 1026, 4100]),(2446,[396, 2050]),(1734,[706, 1028])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c3 : Sol (es ++ triple (338, 389, 712)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(338,[338]),(1415,[389, 1026]),(712,[712])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c4 : Sol (es ++ triple (338, 393, 708)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1366,[338, 1028]),(5519,[393, 1026, 4100]),(2758,[708, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c5 : Sol (es ++ triple (340, 387, 712)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1366,[340, 1026]),(387,[387]),(712,[712])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c6 : Sol (es ++ triple (340, 393, 706)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1366,[340, 1026]),(393,[393]),(706,[706])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c7 : Sol (es ++ triple (344, 387, 708)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5470,[344, 1026, 4100]),(1415,[387, 1028]),(2758,[708, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c8 : Sol (es ++ triple (344, 389, 706)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5470,[344, 1026, 4100]),(2439,[389, 2050]),(1734,[706, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c9 : Sol (es ++ triple (390, 1161, 1808)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(390,[390]),(1161,[1161]),(1808,[1808])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c10 : Sol (es ++ triple (390, 1169, 1800)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(390,[390]),(1169,[1169]),(1800,[1800])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c11 : Sol (es ++ triple (390, 1289, 1680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(390,[390]),(1289,[1289]),(1680,[1680])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c12 : Sol (es ++ triple (390, 1297, 1672)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(390,[390]),(1297,[1297]),(1672,[1672])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c13 : Sol (es ++ triple (390, 2185, 2832)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(390,[390]),(2185,[2185]),(2832,[2832])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c14 : Sol (es ++ triple (390, 2193, 2824)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(390,[390]),(2193,[2193]),(2824,[2824])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c15 : Sol (es ++ triple (390, 2313, 2704)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(390,[390]),(2313,[2313]),(2704,[2704])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c16 : Sol (es ++ triple (390, 2321, 2696)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(390,[390]),(2321,[2321]),(2696,[2696])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  apply cons_all (P := fun t => Sol (es ++ triple t)) c0; apply cons_all (P := fun t => Sol (es ++ triple t)) c1; apply cons_all (P := fun t => Sol (es ++ triple t)) c2; apply cons_all (P := fun t => Sol (es ++ triple t)) c3; apply cons_all (P := fun t => Sol (es ++ triple t)) c4; apply cons_all (P := fun t => Sol (es ++ triple t)) c5; apply cons_all (P := fun t => Sol (es ++ triple t)) c6; apply cons_all (P := fun t => Sol (es ++ triple t)) c7; apply cons_all (P := fun t => Sol (es ++ triple t)) c8; apply cons_all (P := fun t => Sol (es ++ triple t)) c9; apply cons_all (P := fun t => Sol (es ++ triple t)) c10; apply cons_all (P := fun t => Sol (es ++ triple t)) c11; apply cons_all (P := fun t => Sol (es ++ triple t)) c12; apply cons_all (P := fun t => Sol (es ++ triple t)) c13; apply cons_all (P := fun t => Sol (es ++ triple t)) c14; apply cons_all (P := fun t => Sol (es ++ triple t)) c15; apply cons_all (P := fun t => Sol (es ++ triple t)) c16; simp
end EFLM31Three.Case2829P096
