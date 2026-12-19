module
public import EFL13.M31Three.Case15585
@[expose] public section
namespace EFLM31Three.Case15585P048
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case15585
def sources : List Nat := [169, 170, 172, 177, 178, 180, 184, 195, 197, 198, 201, 202, 204, 209, 210, 212]
def cases : List (Nat × Nat × Nat) := [(169, 198, 864), (169, 306, 660), (169, 354, 708), (169, 402, 564), (169, 450, 612), (170, 197, 864), (170, 308, 657), (170, 356, 705), (170, 404, 561), (170, 452, 609), (172, 195, 864), (172, 306, 657), (172, 354, 705), (172, 402, 561), (172, 450, 609), (172, 1059, 1920), (172, 1155, 1824), (172, 1314, 1665), (172, 1410, 1569), (172, 2083, 2944), (172, 2179, 2848), (172, 2338, 2689), (172, 2434, 2593), (172, 4131, 4992), (172, 4227, 4896), (172, 4386, 4737), (172, 4482, 4641), (195, 340, 664), (195, 344, 660), (195, 356, 680), (195, 360, 676), (195, 404, 600), (195, 408, 596), (195, 420, 616), (195, 424, 612), (197, 338, 664), (197, 354, 680), (197, 402, 600), (197, 418, 616), (198, 344, 657), (198, 360, 673), (198, 408, 593), (198, 424, 609), (201, 338, 660), (201, 354, 676), (201, 402, 596), (201, 418, 612), (202, 340, 657), (202, 356, 673), (202, 404, 593), (202, 420, 609), (204, 338, 657), (204, 354, 673), (204, 402, 593), (204, 418, 609), (204, 1091, 1920), (204, 1155, 1856), (204, 1346, 1665), (204, 1410, 1601), (204, 2115, 2944), (204, 2179, 2880), (204, 2370, 2689), (204, 2434, 2625), (204, 4163, 4992), (204, 4227, 4928), (204, 4418, 4737), (204, 4482, 4673)]
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem c0 : Sol (es ++ triple (169, 198, 864)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1197,[169, 1028]),(198,[198]),(864,[864])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c1 : Sol (es ++ triple (169, 306, 660)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(169,[169]),(306,[306]),(660,[660])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c2 : Sol (es ++ triple (169, 354, 708)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1197,[169, 1028]),(354,[354]),(708,[708])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c3 : Sol (es ++ triple (169, 402, 564)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(169,[169]),(402,[402]),(564,[564])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c4 : Sol (es ++ triple (169, 450, 612)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1197,[169, 1028]),(450,[450]),(612,[612])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c5 : Sol (es ++ triple (170, 197, 864)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1198,[170, 1028]),(197,[197]),(864,[864])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c6 : Sol (es ++ triple (170, 308, 657)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(170,[170]),(308,[308]),(657,[657])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c7 : Sol (es ++ triple (170, 356, 705)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1198,[170, 1028]),(356,[356]),(705,[705])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c8 : Sol (es ++ triple (170, 404, 561)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(170,[170]),(404,[404]),(561,[561])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c9 : Sol (es ++ triple (170, 452, 609)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1198,[170, 1028]),(452,[452]),(609,[609])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c10 : Sol (es ++ triple (172, 195, 864)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1212,[172, 1040]),(1223,[195, 1028]),(3948,[864, 1032, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c11 : Sol (es ++ triple (172, 306, 657)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(172,[172]),(306,[306]),(657,[657])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c12 : Sol (es ++ triple (172, 354, 705)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1212,[172, 1040]),(1382,[354, 1028]),(3789,[705, 1032, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c13 : Sol (es ++ triple (172, 402, 561)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(172,[172]),(402,[402]),(561,[561])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c14 : Sol (es ++ triple (172, 450, 609)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1212,[172, 1040]),(1478,[450, 1028]),(3693,[609, 1032, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c15 : Sol (es ++ triple (172, 1059, 1920)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(172,[172]),(1059,[1059]),(1920,[1920])],[(0, 8), (1, 9), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c16 : Sol (es ++ triple (172, 1155, 1824)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(172,[172]),(1155,[1155]),(1824,[1824])],[(0, 8), (1, 9), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c17 : Sol (es ++ triple (172, 1314, 1665)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(172,[172]),(1314,[1314]),(1665,[1665])],[(0, 8), (1, 9), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c18 : Sol (es ++ triple (172, 1410, 1569)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(172,[172]),(1410,[1410]),(1569,[1569])],[(0, 8), (1, 9), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c19 : Sol (es ++ triple (172, 2083, 2944)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(172,[172]),(2083,[2083]),(2944,[2944])],[(0, 8), (1, 9), (2, 11), (2, 10), (3, 10), (4, 10), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c20 : Sol (es ++ triple (172, 2179, 2848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(172,[172]),(2179,[2179]),(2848,[2848])],[(0, 8), (1, 9), (2, 11), (2, 10), (3, 10), (4, 10), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c21 : Sol (es ++ triple (172, 2338, 2689)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(172,[172]),(2338,[2338]),(2689,[2689])],[(0, 8), (1, 9), (2, 11), (2, 10), (3, 10), (4, 10), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c22 : Sol (es ++ triple (172, 2434, 2593)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(172,[172]),(2434,[2434]),(2593,[2593])],[(0, 8), (1, 9), (2, 11), (2, 10), (3, 10), (4, 10), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c23 : Sol (es ++ triple (172, 4131, 4992)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(172,[172]),(4131,[4131]),(4992,[4992])],[(0, 8), (1, 9), (2, 12), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c24 : Sol (es ++ triple (172, 4227, 4896)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(172,[172]),(4227,[4227]),(4896,[4896])],[(0, 8), (1, 9), (2, 12), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c25 : Sol (es ++ triple (172, 4386, 4737)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(172,[172]),(4386,[4386]),(4737,[4737])],[(0, 8), (1, 9), (2, 12), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c26 : Sol (es ++ triple (172, 4482, 4641)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(172,[172]),(4482,[4482]),(4641,[4641])],[(0, 8), (1, 9), (2, 12), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c27 : Sol (es ++ triple (195, 340, 664)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(195,[195]),(340,[340]),(664,[664])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c28 : Sol (es ++ triple (195, 344, 660)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(195,[195]),(344,[344]),(660,[660])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c29 : Sol (es ++ triple (195, 356, 680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1223,[195, 1028]),(1388,[356, 1032]),(3772,[680, 1040, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c30 : Sol (es ++ triple (195, 360, 676)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1223,[195, 1028]),(3452,[360, 1040, 2052]),(1708,[676, 1032])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c31 : Sol (es ++ triple (195, 404, 600)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(195,[195]),(404,[404]),(600,[600])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c32 : Sol (es ++ triple (195, 408, 596)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(195,[195]),(408,[408]),(596,[596])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c33 : Sol (es ++ triple (195, 420, 616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1223,[195, 1028]),(1452,[420, 1032]),(3708,[616, 1040, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c34 : Sol (es ++ triple (195, 424, 612)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1223,[195, 1028]),(3516,[424, 1040, 2052]),(1644,[612, 1032])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c35 : Sol (es ++ triple (197, 338, 664)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(197,[197]),(338,[338]),(664,[664])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c36 : Sol (es ++ triple (197, 354, 680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1229,[197, 1032]),(1382,[354, 1028]),(3772,[680, 1040, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c37 : Sol (es ++ triple (197, 402, 600)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(197,[197]),(402,[402]),(600,[600])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c38 : Sol (es ++ triple (197, 418, 616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1229,[197, 1032]),(1446,[418, 1028]),(3708,[616, 1040, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c39 : Sol (es ++ triple (198, 344, 657)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(198,[198]),(344,[344]),(657,[657])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c40 : Sol (es ++ triple (198, 360, 673)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(198,[198]),(1388,[360, 1028]),(673,[673])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c41 : Sol (es ++ triple (198, 408, 593)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(198,[198]),(408,[408]),(593,[593])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c42 : Sol (es ++ triple (198, 424, 609)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(198,[198]),(1452,[424, 1028]),(609,[609])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c43 : Sol (es ++ triple (201, 338, 660)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(201,[201]),(338,[338]),(660,[660])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c44 : Sol (es ++ triple (201, 354, 676)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1229,[201, 1028]),(354,[354]),(676,[676])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c45 : Sol (es ++ triple (201, 402, 596)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(201,[201]),(402,[402]),(596,[596])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c46 : Sol (es ++ triple (201, 418, 612)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1229,[201, 1028]),(418,[418]),(612,[612])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c47 : Sol (es ++ triple (202, 340, 657)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(202,[202]),(340,[340]),(657,[657])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c48 : Sol (es ++ triple (202, 356, 673)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1230,[202, 1028]),(356,[356]),(673,[673])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c49 : Sol (es ++ triple (202, 404, 593)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(202,[202]),(404,[404]),(593,[593])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c50 : Sol (es ++ triple (202, 420, 609)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1230,[202, 1028]),(420,[420]),(609,[609])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c51 : Sol (es ++ triple (204, 338, 657)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(204,[204]),(338,[338]),(657,[657])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c52 : Sol (es ++ triple (204, 354, 673)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1244,[204, 1040]),(1382,[354, 1028]),(3757,[673, 1032, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c53 : Sol (es ++ triple (204, 402, 593)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(204,[204]),(402,[402]),(593,[593])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c54 : Sol (es ++ triple (204, 418, 609)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1244,[204, 1040]),(1446,[418, 1028]),(3693,[609, 1032, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c55 : Sol (es ++ triple (204, 1091, 1920)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(204,[204]),(1091,[1091]),(1920,[1920])],[(0, 8), (1, 9), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c56 : Sol (es ++ triple (204, 1155, 1856)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(204,[204]),(1155,[1155]),(1856,[1856])],[(0, 8), (1, 9), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c57 : Sol (es ++ triple (204, 1346, 1665)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(204,[204]),(1346,[1346]),(1665,[1665])],[(0, 8), (1, 9), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c58 : Sol (es ++ triple (204, 1410, 1601)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(204,[204]),(1410,[1410]),(1601,[1601])],[(0, 8), (1, 9), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c59 : Sol (es ++ triple (204, 2115, 2944)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(204,[204]),(2115,[2115]),(2944,[2944])],[(0, 8), (1, 9), (2, 11), (2, 10), (3, 10), (4, 10), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c60 : Sol (es ++ triple (204, 2179, 2880)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(204,[204]),(2179,[2179]),(2880,[2880])],[(0, 8), (1, 9), (2, 11), (2, 10), (3, 10), (4, 10), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c61 : Sol (es ++ triple (204, 2370, 2689)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(204,[204]),(2370,[2370]),(2689,[2689])],[(0, 8), (1, 9), (2, 11), (2, 10), (3, 10), (4, 10), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c62 : Sol (es ++ triple (204, 2434, 2625)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(204,[204]),(2434,[2434]),(2625,[2625])],[(0, 8), (1, 9), (2, 11), (2, 10), (3, 10), (4, 10), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c63 : Sol (es ++ triple (204, 4163, 4992)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(204,[204]),(4163,[4163]),(4992,[4992])],[(0, 8), (1, 9), (2, 12), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c64 : Sol (es ++ triple (204, 4227, 4928)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(204,[204]),(4227,[4227]),(4928,[4928])],[(0, 8), (1, 9), (2, 12), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c65 : Sol (es ++ triple (204, 4418, 4737)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(204,[204]),(4418,[4418]),(4737,[4737])],[(0, 8), (1, 9), (2, 12), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c66 : Sol (es ++ triple (204, 4482, 4673)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(204,[204]),(4482,[4482]),(4673,[4673])],[(0, 8), (1, 9), (2, 12), (2, 10), (3, 10), (4, 10), (2, 11), (3, 11), (4, 11), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  apply cons_all (P := fun t => Sol (es ++ triple t)) c0; apply cons_all (P := fun t => Sol (es ++ triple t)) c1; apply cons_all (P := fun t => Sol (es ++ triple t)) c2; apply cons_all (P := fun t => Sol (es ++ triple t)) c3; apply cons_all (P := fun t => Sol (es ++ triple t)) c4; apply cons_all (P := fun t => Sol (es ++ triple t)) c5; apply cons_all (P := fun t => Sol (es ++ triple t)) c6; apply cons_all (P := fun t => Sol (es ++ triple t)) c7; apply cons_all (P := fun t => Sol (es ++ triple t)) c8; apply cons_all (P := fun t => Sol (es ++ triple t)) c9; apply cons_all (P := fun t => Sol (es ++ triple t)) c10; apply cons_all (P := fun t => Sol (es ++ triple t)) c11; apply cons_all (P := fun t => Sol (es ++ triple t)) c12; apply cons_all (P := fun t => Sol (es ++ triple t)) c13; apply cons_all (P := fun t => Sol (es ++ triple t)) c14; apply cons_all (P := fun t => Sol (es ++ triple t)) c15; apply cons_all (P := fun t => Sol (es ++ triple t)) c16; apply cons_all (P := fun t => Sol (es ++ triple t)) c17; apply cons_all (P := fun t => Sol (es ++ triple t)) c18; apply cons_all (P := fun t => Sol (es ++ triple t)) c19; apply cons_all (P := fun t => Sol (es ++ triple t)) c20; apply cons_all (P := fun t => Sol (es ++ triple t)) c21; apply cons_all (P := fun t => Sol (es ++ triple t)) c22; apply cons_all (P := fun t => Sol (es ++ triple t)) c23; apply cons_all (P := fun t => Sol (es ++ triple t)) c24; apply cons_all (P := fun t => Sol (es ++ triple t)) c25; apply cons_all (P := fun t => Sol (es ++ triple t)) c26; apply cons_all (P := fun t => Sol (es ++ triple t)) c27; apply cons_all (P := fun t => Sol (es ++ triple t)) c28; apply cons_all (P := fun t => Sol (es ++ triple t)) c29; apply cons_all (P := fun t => Sol (es ++ triple t)) c30; apply cons_all (P := fun t => Sol (es ++ triple t)) c31; apply cons_all (P := fun t => Sol (es ++ triple t)) c32; apply cons_all (P := fun t => Sol (es ++ triple t)) c33; apply cons_all (P := fun t => Sol (es ++ triple t)) c34; apply cons_all (P := fun t => Sol (es ++ triple t)) c35; apply cons_all (P := fun t => Sol (es ++ triple t)) c36; apply cons_all (P := fun t => Sol (es ++ triple t)) c37; apply cons_all (P := fun t => Sol (es ++ triple t)) c38; apply cons_all (P := fun t => Sol (es ++ triple t)) c39; apply cons_all (P := fun t => Sol (es ++ triple t)) c40; apply cons_all (P := fun t => Sol (es ++ triple t)) c41; apply cons_all (P := fun t => Sol (es ++ triple t)) c42; apply cons_all (P := fun t => Sol (es ++ triple t)) c43; apply cons_all (P := fun t => Sol (es ++ triple t)) c44; apply cons_all (P := fun t => Sol (es ++ triple t)) c45; apply cons_all (P := fun t => Sol (es ++ triple t)) c46; apply cons_all (P := fun t => Sol (es ++ triple t)) c47; apply cons_all (P := fun t => Sol (es ++ triple t)) c48; apply cons_all (P := fun t => Sol (es ++ triple t)) c49; apply cons_all (P := fun t => Sol (es ++ triple t)) c50; apply cons_all (P := fun t => Sol (es ++ triple t)) c51; apply cons_all (P := fun t => Sol (es ++ triple t)) c52; apply cons_all (P := fun t => Sol (es ++ triple t)) c53; apply cons_all (P := fun t => Sol (es ++ triple t)) c54; apply cons_all (P := fun t => Sol (es ++ triple t)) c55; apply cons_all (P := fun t => Sol (es ++ triple t)) c56; apply cons_all (P := fun t => Sol (es ++ triple t)) c57; apply cons_all (P := fun t => Sol (es ++ triple t)) c58; apply cons_all (P := fun t => Sol (es ++ triple t)) c59; apply cons_all (P := fun t => Sol (es ++ triple t)) c60; apply cons_all (P := fun t => Sol (es ++ triple t)) c61; apply cons_all (P := fun t => Sol (es ++ triple t)) c62; apply cons_all (P := fun t => Sol (es ++ triple t)) c63; apply cons_all (P := fun t => Sol (es ++ triple t)) c64; apply cons_all (P := fun t => Sol (es ++ triple t)) c65; apply cons_all (P := fun t => Sol (es ++ triple t)) c66; simp
end EFLM31Three.Case15585P048
