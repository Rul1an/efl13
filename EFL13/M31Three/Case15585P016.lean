module
public import EFL13.M31Three.Case15585
@[expose] public section
namespace EFLM31Three.Case15585P016
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case15585
def sources : List Nat := [75, 77, 78, 83, 85, 86, 89, 90, 92, 99, 101, 102, 105, 106, 108, 113]
def cases : List (Nat × Nat × Nat) := [(83, 108, 816), (83, 156, 960), (83, 204, 912), (83, 308, 616), (83, 312, 612), (83, 356, 568), (83, 360, 564), (83, 404, 712), (83, 408, 708), (83, 452, 664), (83, 456, 660), (85, 106, 816), (85, 154, 960), (85, 202, 912), (85, 306, 616), (85, 354, 568), (85, 402, 712), (85, 450, 664), (86, 105, 816), (86, 153, 960), (86, 201, 912), (86, 312, 609), (86, 360, 561), (86, 408, 705), (86, 456, 657), (89, 102, 816), (89, 150, 960), (89, 198, 912), (89, 306, 612), (89, 354, 564), (89, 402, 708), (89, 450, 660), (90, 101, 816), (90, 149, 960), (90, 197, 912), (90, 308, 609), (90, 356, 561), (90, 404, 705), (90, 452, 657), (92, 99, 816), (92, 147, 960), (92, 195, 912), (92, 306, 609), (92, 354, 561), (92, 402, 705), (92, 450, 657), (92, 4115, 4928), (92, 4163, 4880), (92, 4370, 4673), (92, 4418, 4625), (99, 172, 960), (99, 204, 928), (99, 308, 600), (99, 312, 596), (99, 340, 568), (99, 344, 564), (99, 420, 712), (99, 424, 708), (99, 452, 680), (99, 456, 676), (101, 170, 960), (101, 202, 928), (101, 306, 600), (101, 338, 568), (101, 418, 712), (101, 450, 680), (102, 169, 960), (102, 201, 928), (102, 312, 593), (102, 344, 561), (102, 424, 705), (102, 456, 673), (105, 166, 960), (105, 198, 928), (105, 306, 596), (105, 338, 564), (105, 418, 708), (105, 450, 676), (106, 165, 960), (106, 197, 928), (106, 308, 593), (106, 340, 561), (106, 420, 705), (106, 452, 673), (108, 163, 960), (108, 195, 928), (108, 306, 593), (108, 338, 561), (108, 418, 705), (108, 450, 673), (108, 1059, 1856), (108, 1091, 1824), (108, 1314, 1601), (108, 1346, 1569), (108, 2083, 2880), (108, 2115, 2848), (108, 2338, 2625), (108, 2370, 2593), (108, 4131, 4928), (108, 4163, 4896), (108, 4386, 4673), (108, 4418, 4641)]
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem c0 : Sol (es ++ triple (83, 108, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(83,[83]),(108,[108]),(816,[816])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c1 : Sol (es ++ triple (83, 156, 960)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(83,[83]),(156,[156]),(960,[960])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c2 : Sol (es ++ triple (83, 204, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(83,[83]),(204,[204]),(912,[912])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c3 : Sol (es ++ triple (83, 308, 616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(83,[83]),(308,[308]),(616,[616])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c4 : Sol (es ++ triple (83, 312, 612)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(83,[83]),(312,[312]),(612,[612])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c5 : Sol (es ++ triple (83, 356, 568)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(83,[83]),(356,[356]),(568,[568])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c6 : Sol (es ++ triple (83, 360, 564)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(83,[83]),(360,[360]),(564,[564])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c7 : Sol (es ++ triple (83, 404, 712)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(83,[83]),(404,[404]),(712,[712])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c8 : Sol (es ++ triple (83, 408, 708)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(83,[83]),(408,[408]),(708,[708])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c9 : Sol (es ++ triple (83, 452, 664)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(83,[83]),(452,[452]),(664,[664])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c10 : Sol (es ++ triple (83, 456, 660)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(83,[83]),(456,[456]),(660,[660])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c11 : Sol (es ++ triple (85, 106, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(85,[85]),(106,[106]),(816,[816])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c12 : Sol (es ++ triple (85, 154, 960)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(85,[85]),(154,[154]),(960,[960])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c13 : Sol (es ++ triple (85, 202, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(85,[85]),(202,[202]),(912,[912])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c14 : Sol (es ++ triple (85, 306, 616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(85,[85]),(306,[306]),(616,[616])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c15 : Sol (es ++ triple (85, 354, 568)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(85,[85]),(354,[354]),(568,[568])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c16 : Sol (es ++ triple (85, 402, 712)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(85,[85]),(402,[402]),(712,[712])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c17 : Sol (es ++ triple (85, 450, 664)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(85,[85]),(450,[450]),(664,[664])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c18 : Sol (es ++ triple (86, 105, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(86,[86]),(105,[105]),(816,[816])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c19 : Sol (es ++ triple (86, 153, 960)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(86,[86]),(153,[153]),(960,[960])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c20 : Sol (es ++ triple (86, 201, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(86,[86]),(201,[201]),(912,[912])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c21 : Sol (es ++ triple (86, 312, 609)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(86,[86]),(312,[312]),(609,[609])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c22 : Sol (es ++ triple (86, 360, 561)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(86,[86]),(360,[360]),(561,[561])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c23 : Sol (es ++ triple (86, 408, 705)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(86,[86]),(408,[408]),(705,[705])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c24 : Sol (es ++ triple (86, 456, 657)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(86,[86]),(456,[456]),(657,[657])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c25 : Sol (es ++ triple (89, 102, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(89,[89]),(102,[102]),(816,[816])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c26 : Sol (es ++ triple (89, 150, 960)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(89,[89]),(150,[150]),(960,[960])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c27 : Sol (es ++ triple (89, 198, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(89,[89]),(198,[198]),(912,[912])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c28 : Sol (es ++ triple (89, 306, 612)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(89,[89]),(306,[306]),(612,[612])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c29 : Sol (es ++ triple (89, 354, 564)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(89,[89]),(354,[354]),(564,[564])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c30 : Sol (es ++ triple (89, 402, 708)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(89,[89]),(402,[402]),(708,[708])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c31 : Sol (es ++ triple (89, 450, 660)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(89,[89]),(450,[450]),(660,[660])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c32 : Sol (es ++ triple (90, 101, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(90,[90]),(101,[101]),(816,[816])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c33 : Sol (es ++ triple (90, 149, 960)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(90,[90]),(149,[149]),(960,[960])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c34 : Sol (es ++ triple (90, 197, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(90,[90]),(197,[197]),(912,[912])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c35 : Sol (es ++ triple (90, 308, 609)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(90,[90]),(308,[308]),(609,[609])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c36 : Sol (es ++ triple (90, 356, 561)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(90,[90]),(356,[356]),(561,[561])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c37 : Sol (es ++ triple (90, 404, 705)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(90,[90]),(404,[404]),(705,[705])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c38 : Sol (es ++ triple (90, 452, 657)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(90,[90]),(452,[452]),(657,[657])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c39 : Sol (es ++ triple (92, 99, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(92,[92]),(99,[99]),(816,[816])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c40 : Sol (es ++ triple (92, 147, 960)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(92,[92]),(147,[147]),(960,[960])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c41 : Sol (es ++ triple (92, 195, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(92,[92]),(195,[195]),(912,[912])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c42 : Sol (es ++ triple (92, 306, 609)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(92,[92]),(306,[306]),(609,[609])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c43 : Sol (es ++ triple (92, 354, 561)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(92,[92]),(354,[354]),(561,[561])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c44 : Sol (es ++ triple (92, 402, 705)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(92,[92]),(402,[402]),(705,[705])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c45 : Sol (es ++ triple (92, 450, 657)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(92,[92]),(450,[450]),(657,[657])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c46 : Sol (es ++ triple (92, 4115, 4928)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(92,[92]),(4115,[4115]),(4928,[4928])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c47 : Sol (es ++ triple (92, 4163, 4880)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(92,[92]),(4163,[4163]),(4880,[4880])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c48 : Sol (es ++ triple (92, 4370, 4673)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(92,[92]),(4370,[4370]),(4673,[4673])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c49 : Sol (es ++ triple (92, 4418, 4625)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(92,[92]),(4418,[4418]),(4625,[4625])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c50 : Sol (es ++ triple (99, 172, 960)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[99, 1028]),(1212,[172, 1040]),(4044,[960, 1032, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c51 : Sol (es ++ triple (99, 204, 928)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[99, 1028]),(1244,[204, 1040]),(4012,[928, 1032, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c52 : Sol (es ++ triple (99, 308, 600)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(99,[99]),(308,[308]),(600,[600])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c53 : Sol (es ++ triple (99, 312, 596)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(99,[99]),(312,[312]),(596,[596])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c54 : Sol (es ++ triple (99, 340, 568)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(99,[99]),(340,[340]),(568,[568])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c55 : Sol (es ++ triple (99, 344, 564)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(99,[99]),(344,[344]),(564,[564])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c56 : Sol (es ++ triple (99, 420, 712)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[99, 1028]),(1452,[420, 1032]),(3804,[712, 1040, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c57 : Sol (es ++ triple (99, 424, 708)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[99, 1028]),(3516,[424, 1040, 2052]),(1740,[708, 1032])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c58 : Sol (es ++ triple (99, 452, 680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[99, 1028]),(1484,[452, 1032]),(3772,[680, 1040, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c59 : Sol (es ++ triple (99, 456, 676)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[99, 1028]),(3548,[456, 1040, 2052]),(1708,[676, 1032])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c60 : Sol (es ++ triple (101, 170, 960)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(101,[101]),(1198,[170, 1028]),(960,[960])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c61 : Sol (es ++ triple (101, 202, 928)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(101,[101]),(1230,[202, 1028]),(928,[928])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c62 : Sol (es ++ triple (101, 306, 600)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(101,[101]),(306,[306]),(600,[600])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c63 : Sol (es ++ triple (101, 338, 568)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(101,[101]),(338,[338]),(568,[568])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c64 : Sol (es ++ triple (101, 418, 712)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1133,[101, 1032]),(1446,[418, 1028]),(3804,[712, 1040, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c65 : Sol (es ++ triple (101, 450, 680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1133,[101, 1032]),(1478,[450, 1028]),(3772,[680, 1040, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c66 : Sol (es ++ triple (102, 169, 960)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(1197,[169, 1028]),(960,[960])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c67 : Sol (es ++ triple (102, 201, 928)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(1229,[201, 1028]),(928,[928])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c68 : Sol (es ++ triple (102, 312, 593)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(312,[312]),(593,[593])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c69 : Sol (es ++ triple (102, 344, 561)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(344,[344]),(561,[561])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c70 : Sol (es ++ triple (102, 424, 705)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(1452,[424, 1028]),(705,[705])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c71 : Sol (es ++ triple (102, 456, 673)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(1484,[456, 1028]),(673,[673])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c72 : Sol (es ++ triple (105, 166, 960)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1133,[105, 1028]),(166,[166]),(960,[960])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c73 : Sol (es ++ triple (105, 198, 928)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1133,[105, 1028]),(198,[198]),(928,[928])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c74 : Sol (es ++ triple (105, 306, 596)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(105,[105]),(306,[306]),(596,[596])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c75 : Sol (es ++ triple (105, 338, 564)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(105,[105]),(338,[338]),(564,[564])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c76 : Sol (es ++ triple (105, 418, 708)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1133,[105, 1028]),(418,[418]),(708,[708])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c77 : Sol (es ++ triple (105, 450, 676)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1133,[105, 1028]),(450,[450]),(676,[676])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c78 : Sol (es ++ triple (106, 165, 960)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1134,[106, 1028]),(165,[165]),(960,[960])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c79 : Sol (es ++ triple (106, 197, 928)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1134,[106, 1028]),(197,[197]),(928,[928])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c80 : Sol (es ++ triple (106, 308, 593)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(106,[106]),(308,[308]),(593,[593])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c81 : Sol (es ++ triple (106, 340, 561)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(106,[106]),(340,[340]),(561,[561])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c82 : Sol (es ++ triple (106, 420, 705)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1134,[106, 1028]),(420,[420]),(705,[705])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c83 : Sol (es ++ triple (106, 452, 673)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1134,[106, 1028]),(452,[452]),(673,[673])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c84 : Sol (es ++ triple (108, 163, 960)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1148,[108, 1040]),(1191,[163, 1028]),(4044,[960, 1032, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c85 : Sol (es ++ triple (108, 195, 928)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1148,[108, 1040]),(1223,[195, 1028]),(4012,[928, 1032, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c86 : Sol (es ++ triple (108, 306, 593)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(108,[108]),(306,[306]),(593,[593])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c87 : Sol (es ++ triple (108, 338, 561)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(108,[108]),(338,[338]),(561,[561])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c88 : Sol (es ++ triple (108, 418, 705)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1148,[108, 1040]),(1446,[418, 1028]),(3789,[705, 1032, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c89 : Sol (es ++ triple (108, 450, 673)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1148,[108, 1040]),(1478,[450, 1028]),(3757,[673, 1032, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c90 : Sol (es ++ triple (108, 1059, 1856)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(108,[108]),(1059,[1059]),(1856,[1856])],[(0, 8), (1, 9), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c91 : Sol (es ++ triple (108, 1091, 1824)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(108,[108]),(1091,[1091]),(1824,[1824])],[(0, 8), (1, 9), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c92 : Sol (es ++ triple (108, 1314, 1601)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(108,[108]),(1314,[1314]),(1601,[1601])],[(0, 8), (1, 9), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c93 : Sol (es ++ triple (108, 1346, 1569)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(108,[108]),(1346,[1346]),(1569,[1569])],[(0, 8), (1, 9), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c94 : Sol (es ++ triple (108, 2083, 2880)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(108,[108]),(2083,[2083]),(2880,[2880])],[(0, 8), (1, 9), (2, 11), (2, 10), (3, 10), (4, 10), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c95 : Sol (es ++ triple (108, 2115, 2848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(108,[108]),(2115,[2115]),(2848,[2848])],[(0, 8), (1, 9), (2, 11), (2, 10), (3, 10), (4, 10), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c96 : Sol (es ++ triple (108, 2338, 2625)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(108,[108]),(2338,[2338]),(2625,[2625])],[(0, 8), (1, 9), (2, 11), (2, 10), (3, 10), (4, 10), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c97 : Sol (es ++ triple (108, 2370, 2593)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(108,[108]),(2370,[2370]),(2593,[2593])],[(0, 8), (1, 9), (2, 11), (2, 10), (3, 10), (4, 10), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c98 : Sol (es ++ triple (108, 4131, 4928)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(108,[108]),(4131,[4131]),(4928,[4928])],[(0, 8), (1, 9), (2, 12), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c99 : Sol (es ++ triple (108, 4163, 4896)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(108,[108]),(4163,[4163]),(4896,[4896])],[(0, 8), (1, 9), (2, 12), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c100 : Sol (es ++ triple (108, 4386, 4673)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(108,[108]),(4386,[4386]),(4673,[4673])],[(0, 8), (1, 9), (2, 12), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c101 : Sol (es ++ triple (108, 4418, 4641)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(108,[108]),(4418,[4418]),(4641,[4641])],[(0, 8), (1, 9), (2, 12), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  apply cons_all (P := fun t => Sol (es ++ triple t)) c0; apply cons_all (P := fun t => Sol (es ++ triple t)) c1; apply cons_all (P := fun t => Sol (es ++ triple t)) c2; apply cons_all (P := fun t => Sol (es ++ triple t)) c3; apply cons_all (P := fun t => Sol (es ++ triple t)) c4; apply cons_all (P := fun t => Sol (es ++ triple t)) c5; apply cons_all (P := fun t => Sol (es ++ triple t)) c6; apply cons_all (P := fun t => Sol (es ++ triple t)) c7; apply cons_all (P := fun t => Sol (es ++ triple t)) c8; apply cons_all (P := fun t => Sol (es ++ triple t)) c9; apply cons_all (P := fun t => Sol (es ++ triple t)) c10; apply cons_all (P := fun t => Sol (es ++ triple t)) c11; apply cons_all (P := fun t => Sol (es ++ triple t)) c12; apply cons_all (P := fun t => Sol (es ++ triple t)) c13; apply cons_all (P := fun t => Sol (es ++ triple t)) c14; apply cons_all (P := fun t => Sol (es ++ triple t)) c15; apply cons_all (P := fun t => Sol (es ++ triple t)) c16; apply cons_all (P := fun t => Sol (es ++ triple t)) c17; apply cons_all (P := fun t => Sol (es ++ triple t)) c18; apply cons_all (P := fun t => Sol (es ++ triple t)) c19; apply cons_all (P := fun t => Sol (es ++ triple t)) c20; apply cons_all (P := fun t => Sol (es ++ triple t)) c21; apply cons_all (P := fun t => Sol (es ++ triple t)) c22; apply cons_all (P := fun t => Sol (es ++ triple t)) c23; apply cons_all (P := fun t => Sol (es ++ triple t)) c24; apply cons_all (P := fun t => Sol (es ++ triple t)) c25; apply cons_all (P := fun t => Sol (es ++ triple t)) c26; apply cons_all (P := fun t => Sol (es ++ triple t)) c27; apply cons_all (P := fun t => Sol (es ++ triple t)) c28; apply cons_all (P := fun t => Sol (es ++ triple t)) c29; apply cons_all (P := fun t => Sol (es ++ triple t)) c30; apply cons_all (P := fun t => Sol (es ++ triple t)) c31; apply cons_all (P := fun t => Sol (es ++ triple t)) c32; apply cons_all (P := fun t => Sol (es ++ triple t)) c33; apply cons_all (P := fun t => Sol (es ++ triple t)) c34; apply cons_all (P := fun t => Sol (es ++ triple t)) c35; apply cons_all (P := fun t => Sol (es ++ triple t)) c36; apply cons_all (P := fun t => Sol (es ++ triple t)) c37; apply cons_all (P := fun t => Sol (es ++ triple t)) c38; apply cons_all (P := fun t => Sol (es ++ triple t)) c39; apply cons_all (P := fun t => Sol (es ++ triple t)) c40; apply cons_all (P := fun t => Sol (es ++ triple t)) c41; apply cons_all (P := fun t => Sol (es ++ triple t)) c42; apply cons_all (P := fun t => Sol (es ++ triple t)) c43; apply cons_all (P := fun t => Sol (es ++ triple t)) c44; apply cons_all (P := fun t => Sol (es ++ triple t)) c45; apply cons_all (P := fun t => Sol (es ++ triple t)) c46; apply cons_all (P := fun t => Sol (es ++ triple t)) c47; apply cons_all (P := fun t => Sol (es ++ triple t)) c48; apply cons_all (P := fun t => Sol (es ++ triple t)) c49; apply cons_all (P := fun t => Sol (es ++ triple t)) c50; apply cons_all (P := fun t => Sol (es ++ triple t)) c51; apply cons_all (P := fun t => Sol (es ++ triple t)) c52; apply cons_all (P := fun t => Sol (es ++ triple t)) c53; apply cons_all (P := fun t => Sol (es ++ triple t)) c54; apply cons_all (P := fun t => Sol (es ++ triple t)) c55; apply cons_all (P := fun t => Sol (es ++ triple t)) c56; apply cons_all (P := fun t => Sol (es ++ triple t)) c57; apply cons_all (P := fun t => Sol (es ++ triple t)) c58; apply cons_all (P := fun t => Sol (es ++ triple t)) c59; apply cons_all (P := fun t => Sol (es ++ triple t)) c60; apply cons_all (P := fun t => Sol (es ++ triple t)) c61; apply cons_all (P := fun t => Sol (es ++ triple t)) c62; apply cons_all (P := fun t => Sol (es ++ triple t)) c63; apply cons_all (P := fun t => Sol (es ++ triple t)) c64; apply cons_all (P := fun t => Sol (es ++ triple t)) c65; apply cons_all (P := fun t => Sol (es ++ triple t)) c66; apply cons_all (P := fun t => Sol (es ++ triple t)) c67; apply cons_all (P := fun t => Sol (es ++ triple t)) c68; apply cons_all (P := fun t => Sol (es ++ triple t)) c69; apply cons_all (P := fun t => Sol (es ++ triple t)) c70; apply cons_all (P := fun t => Sol (es ++ triple t)) c71; apply cons_all (P := fun t => Sol (es ++ triple t)) c72; apply cons_all (P := fun t => Sol (es ++ triple t)) c73; apply cons_all (P := fun t => Sol (es ++ triple t)) c74; apply cons_all (P := fun t => Sol (es ++ triple t)) c75; apply cons_all (P := fun t => Sol (es ++ triple t)) c76; apply cons_all (P := fun t => Sol (es ++ triple t)) c77; apply cons_all (P := fun t => Sol (es ++ triple t)) c78; apply cons_all (P := fun t => Sol (es ++ triple t)) c79; apply cons_all (P := fun t => Sol (es ++ triple t)) c80; apply cons_all (P := fun t => Sol (es ++ triple t)) c81; apply cons_all (P := fun t => Sol (es ++ triple t)) c82; apply cons_all (P := fun t => Sol (es ++ triple t)) c83; apply cons_all (P := fun t => Sol (es ++ triple t)) c84; apply cons_all (P := fun t => Sol (es ++ triple t)) c85; apply cons_all (P := fun t => Sol (es ++ triple t)) c86; apply cons_all (P := fun t => Sol (es ++ triple t)) c87; apply cons_all (P := fun t => Sol (es ++ triple t)) c88; apply cons_all (P := fun t => Sol (es ++ triple t)) c89; apply cons_all (P := fun t => Sol (es ++ triple t)) c90; apply cons_all (P := fun t => Sol (es ++ triple t)) c91; apply cons_all (P := fun t => Sol (es ++ triple t)) c92; apply cons_all (P := fun t => Sol (es ++ triple t)) c93; apply cons_all (P := fun t => Sol (es ++ triple t)) c94; apply cons_all (P := fun t => Sol (es ++ triple t)) c95; apply cons_all (P := fun t => Sol (es ++ triple t)) c96; apply cons_all (P := fun t => Sol (es ++ triple t)) c97; apply cons_all (P := fun t => Sol (es ++ triple t)) c98; apply cons_all (P := fun t => Sol (es ++ triple t)) c99; apply cons_all (P := fun t => Sol (es ++ triple t)) c100; apply cons_all (P := fun t => Sol (es ++ triple t)) c101; simp
end EFLM31Three.Case15585P016
