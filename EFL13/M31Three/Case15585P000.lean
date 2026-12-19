module
public import EFL13.M31Three.Case15585
@[expose] public section
namespace EFLM31Three.Case15585P000
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case15585
def sources : List Nat := [15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60, 71]
def cases : List (Nat × Nat × Nat) := [(51, 92, 864), (51, 108, 848), (51, 156, 928), (51, 172, 912), (51, 340, 616), (51, 344, 612), (51, 356, 600), (51, 360, 596), (51, 404, 680), (51, 408, 676), (51, 420, 664), (51, 424, 660), (53, 90, 864), (53, 106, 848), (53, 154, 928), (53, 170, 912), (53, 338, 616), (53, 354, 600), (53, 402, 680), (53, 418, 664), (54, 89, 864), (54, 105, 848), (54, 153, 928), (54, 169, 912), (54, 344, 609), (54, 360, 593), (54, 408, 673), (54, 424, 657), (57, 86, 864), (57, 102, 848), (57, 150, 928), (57, 166, 912), (57, 338, 612), (57, 354, 596), (57, 402, 676), (57, 418, 660), (58, 85, 864), (58, 101, 848), (58, 149, 928), (58, 165, 912), (58, 340, 609), (58, 356, 593), (58, 404, 673), (58, 420, 657), (60, 83, 864), (60, 99, 848), (60, 147, 928), (60, 163, 912), (60, 338, 609), (60, 354, 593), (60, 402, 673), (60, 418, 657), (60, 4115, 4896), (60, 4131, 4880), (60, 4370, 4641), (60, 4386, 4625)]
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem c0 : Sol (es ++ triple (51, 92, 864)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(51,[51]),(92,[92]),(864,[864])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c1 : Sol (es ++ triple (51, 108, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(51,[51]),(108,[108]),(848,[848])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c2 : Sol (es ++ triple (51, 156, 928)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(51,[51]),(156,[156]),(928,[928])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c3 : Sol (es ++ triple (51, 172, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(51,[51]),(172,[172]),(912,[912])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c4 : Sol (es ++ triple (51, 340, 616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(51,[51]),(340,[340]),(616,[616])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c5 : Sol (es ++ triple (51, 344, 612)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(51,[51]),(344,[344]),(612,[612])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c6 : Sol (es ++ triple (51, 356, 600)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(51,[51]),(356,[356]),(600,[600])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c7 : Sol (es ++ triple (51, 360, 596)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(51,[51]),(360,[360]),(596,[596])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c8 : Sol (es ++ triple (51, 404, 680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(51,[51]),(404,[404]),(680,[680])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c9 : Sol (es ++ triple (51, 408, 676)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(51,[51]),(408,[408]),(676,[676])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c10 : Sol (es ++ triple (51, 420, 664)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(51,[51]),(420,[420]),(664,[664])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c11 : Sol (es ++ triple (51, 424, 660)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(51,[51]),(424,[424]),(660,[660])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c12 : Sol (es ++ triple (53, 90, 864)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53,[53]),(90,[90]),(864,[864])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c13 : Sol (es ++ triple (53, 106, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53,[53]),(106,[106]),(848,[848])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c14 : Sol (es ++ triple (53, 154, 928)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53,[53]),(154,[154]),(928,[928])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c15 : Sol (es ++ triple (53, 170, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53,[53]),(170,[170]),(912,[912])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c16 : Sol (es ++ triple (53, 338, 616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53,[53]),(338,[338]),(616,[616])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c17 : Sol (es ++ triple (53, 354, 600)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53,[53]),(354,[354]),(600,[600])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c18 : Sol (es ++ triple (53, 402, 680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53,[53]),(402,[402]),(680,[680])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c19 : Sol (es ++ triple (53, 418, 664)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(53,[53]),(418,[418]),(664,[664])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c20 : Sol (es ++ triple (54, 89, 864)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54,[54]),(89,[89]),(864,[864])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c21 : Sol (es ++ triple (54, 105, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54,[54]),(105,[105]),(848,[848])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c22 : Sol (es ++ triple (54, 153, 928)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54,[54]),(153,[153]),(928,[928])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c23 : Sol (es ++ triple (54, 169, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54,[54]),(169,[169]),(912,[912])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c24 : Sol (es ++ triple (54, 344, 609)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54,[54]),(344,[344]),(609,[609])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c25 : Sol (es ++ triple (54, 360, 593)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54,[54]),(360,[360]),(593,[593])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c26 : Sol (es ++ triple (54, 408, 673)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54,[54]),(408,[408]),(673,[673])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c27 : Sol (es ++ triple (54, 424, 657)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(54,[54]),(424,[424]),(657,[657])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c28 : Sol (es ++ triple (57, 86, 864)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57,[57]),(86,[86]),(864,[864])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c29 : Sol (es ++ triple (57, 102, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57,[57]),(102,[102]),(848,[848])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c30 : Sol (es ++ triple (57, 150, 928)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57,[57]),(150,[150]),(928,[928])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c31 : Sol (es ++ triple (57, 166, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57,[57]),(166,[166]),(912,[912])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c32 : Sol (es ++ triple (57, 338, 612)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57,[57]),(338,[338]),(612,[612])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c33 : Sol (es ++ triple (57, 354, 596)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57,[57]),(354,[354]),(596,[596])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c34 : Sol (es ++ triple (57, 402, 676)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57,[57]),(402,[402]),(676,[676])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c35 : Sol (es ++ triple (57, 418, 660)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(57,[57]),(418,[418]),(660,[660])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c36 : Sol (es ++ triple (58, 85, 864)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58,[58]),(85,[85]),(864,[864])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c37 : Sol (es ++ triple (58, 101, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58,[58]),(101,[101]),(848,[848])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c38 : Sol (es ++ triple (58, 149, 928)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58,[58]),(149,[149]),(928,[928])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c39 : Sol (es ++ triple (58, 165, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58,[58]),(165,[165]),(912,[912])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c40 : Sol (es ++ triple (58, 340, 609)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58,[58]),(340,[340]),(609,[609])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c41 : Sol (es ++ triple (58, 356, 593)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58,[58]),(356,[356]),(593,[593])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c42 : Sol (es ++ triple (58, 404, 673)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58,[58]),(404,[404]),(673,[673])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c43 : Sol (es ++ triple (58, 420, 657)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(58,[58]),(420,[420]),(657,[657])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c44 : Sol (es ++ triple (60, 83, 864)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60,[60]),(83,[83]),(864,[864])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c45 : Sol (es ++ triple (60, 99, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60,[60]),(99,[99]),(848,[848])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c46 : Sol (es ++ triple (60, 147, 928)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60,[60]),(147,[147]),(928,[928])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c47 : Sol (es ++ triple (60, 163, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60,[60]),(163,[163]),(912,[912])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c48 : Sol (es ++ triple (60, 338, 609)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60,[60]),(338,[338]),(609,[609])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c49 : Sol (es ++ triple (60, 354, 593)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60,[60]),(354,[354]),(593,[593])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c50 : Sol (es ++ triple (60, 402, 673)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60,[60]),(402,[402]),(673,[673])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c51 : Sol (es ++ triple (60, 418, 657)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60,[60]),(418,[418]),(657,[657])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c52 : Sol (es ++ triple (60, 4115, 4896)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60,[60]),(4115,[4115]),(4896,[4896])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c53 : Sol (es ++ triple (60, 4131, 4880)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60,[60]),(4131,[4131]),(4880,[4880])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c54 : Sol (es ++ triple (60, 4370, 4641)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60,[60]),(4370,[4370]),(4641,[4641])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c55 : Sol (es ++ triple (60, 4386, 4625)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(60,[60]),(4386,[4386]),(4625,[4625])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  apply cons_all (P := fun t => Sol (es ++ triple t)) c0; apply cons_all (P := fun t => Sol (es ++ triple t)) c1; apply cons_all (P := fun t => Sol (es ++ triple t)) c2; apply cons_all (P := fun t => Sol (es ++ triple t)) c3; apply cons_all (P := fun t => Sol (es ++ triple t)) c4; apply cons_all (P := fun t => Sol (es ++ triple t)) c5; apply cons_all (P := fun t => Sol (es ++ triple t)) c6; apply cons_all (P := fun t => Sol (es ++ triple t)) c7; apply cons_all (P := fun t => Sol (es ++ triple t)) c8; apply cons_all (P := fun t => Sol (es ++ triple t)) c9; apply cons_all (P := fun t => Sol (es ++ triple t)) c10; apply cons_all (P := fun t => Sol (es ++ triple t)) c11; apply cons_all (P := fun t => Sol (es ++ triple t)) c12; apply cons_all (P := fun t => Sol (es ++ triple t)) c13; apply cons_all (P := fun t => Sol (es ++ triple t)) c14; apply cons_all (P := fun t => Sol (es ++ triple t)) c15; apply cons_all (P := fun t => Sol (es ++ triple t)) c16; apply cons_all (P := fun t => Sol (es ++ triple t)) c17; apply cons_all (P := fun t => Sol (es ++ triple t)) c18; apply cons_all (P := fun t => Sol (es ++ triple t)) c19; apply cons_all (P := fun t => Sol (es ++ triple t)) c20; apply cons_all (P := fun t => Sol (es ++ triple t)) c21; apply cons_all (P := fun t => Sol (es ++ triple t)) c22; apply cons_all (P := fun t => Sol (es ++ triple t)) c23; apply cons_all (P := fun t => Sol (es ++ triple t)) c24; apply cons_all (P := fun t => Sol (es ++ triple t)) c25; apply cons_all (P := fun t => Sol (es ++ triple t)) c26; apply cons_all (P := fun t => Sol (es ++ triple t)) c27; apply cons_all (P := fun t => Sol (es ++ triple t)) c28; apply cons_all (P := fun t => Sol (es ++ triple t)) c29; apply cons_all (P := fun t => Sol (es ++ triple t)) c30; apply cons_all (P := fun t => Sol (es ++ triple t)) c31; apply cons_all (P := fun t => Sol (es ++ triple t)) c32; apply cons_all (P := fun t => Sol (es ++ triple t)) c33; apply cons_all (P := fun t => Sol (es ++ triple t)) c34; apply cons_all (P := fun t => Sol (es ++ triple t)) c35; apply cons_all (P := fun t => Sol (es ++ triple t)) c36; apply cons_all (P := fun t => Sol (es ++ triple t)) c37; apply cons_all (P := fun t => Sol (es ++ triple t)) c38; apply cons_all (P := fun t => Sol (es ++ triple t)) c39; apply cons_all (P := fun t => Sol (es ++ triple t)) c40; apply cons_all (P := fun t => Sol (es ++ triple t)) c41; apply cons_all (P := fun t => Sol (es ++ triple t)) c42; apply cons_all (P := fun t => Sol (es ++ triple t)) c43; apply cons_all (P := fun t => Sol (es ++ triple t)) c44; apply cons_all (P := fun t => Sol (es ++ triple t)) c45; apply cons_all (P := fun t => Sol (es ++ triple t)) c46; apply cons_all (P := fun t => Sol (es ++ triple t)) c47; apply cons_all (P := fun t => Sol (es ++ triple t)) c48; apply cons_all (P := fun t => Sol (es ++ triple t)) c49; apply cons_all (P := fun t => Sol (es ++ triple t)) c50; apply cons_all (P := fun t => Sol (es ++ triple t)) c51; apply cons_all (P := fun t => Sol (es ++ triple t)) c52; apply cons_all (P := fun t => Sol (es ++ triple t)) c53; apply cons_all (P := fun t => Sol (es ++ triple t)) c54; apply cons_all (P := fun t => Sol (es ++ triple t)) c55; simp
end EFLM31Three.Case15585P000
