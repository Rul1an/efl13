module
public import EFL13.M31Three.Case15585
@[expose] public section
namespace EFLM31Three.Case15585P032
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case15585
def sources : List Nat := [114, 116, 120, 135, 139, 141, 142, 147, 149, 150, 153, 154, 156, 163, 165, 166]
def cases : List (Nat × Nat × Nat) := [(147, 172, 816), (147, 204, 848), (147, 308, 680), (147, 312, 676), (147, 340, 712), (147, 344, 708), (147, 420, 568), (147, 424, 564), (147, 452, 600), (147, 456, 596), (149, 170, 816), (149, 202, 848), (149, 306, 680), (149, 338, 712), (149, 418, 568), (149, 450, 600), (150, 169, 816), (150, 201, 848), (150, 312, 673), (150, 344, 705), (150, 424, 561), (150, 456, 593), (153, 166, 816), (153, 198, 848), (153, 306, 676), (153, 338, 708), (153, 418, 564), (153, 450, 596), (154, 165, 816), (154, 197, 848), (154, 308, 673), (154, 340, 705), (154, 420, 561), (154, 452, 593), (156, 163, 816), (156, 195, 848), (156, 306, 673), (156, 338, 705), (156, 418, 561), (156, 450, 593), (156, 4115, 4992), (156, 4227, 4880), (156, 4370, 4737), (156, 4482, 4625), (163, 204, 864), (163, 308, 664), (163, 312, 660), (163, 356, 712), (163, 360, 708), (163, 404, 568), (163, 408, 564), (163, 452, 616), (163, 456, 612), (165, 202, 864), (165, 306, 664), (165, 354, 712), (165, 402, 568), (165, 450, 616), (166, 201, 864), (166, 312, 657), (166, 360, 705), (166, 408, 561), (166, 456, 609)]
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem c0 : Sol (es ++ triple (147, 172, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(147,[147]),(172,[172]),(816,[816])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c1 : Sol (es ++ triple (147, 204, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(147,[147]),(204,[204]),(848,[848])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c2 : Sol (es ++ triple (147, 308, 680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(147,[147]),(308,[308]),(680,[680])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c3 : Sol (es ++ triple (147, 312, 676)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(147,[147]),(312,[312]),(676,[676])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c4 : Sol (es ++ triple (147, 340, 712)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(147,[147]),(340,[340]),(712,[712])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c5 : Sol (es ++ triple (147, 344, 708)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(147,[147]),(344,[344]),(708,[708])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c6 : Sol (es ++ triple (147, 420, 568)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(147,[147]),(420,[420]),(568,[568])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c7 : Sol (es ++ triple (147, 424, 564)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(147,[147]),(424,[424]),(564,[564])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c8 : Sol (es ++ triple (147, 452, 600)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(147,[147]),(452,[452]),(600,[600])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c9 : Sol (es ++ triple (147, 456, 596)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(147,[147]),(456,[456]),(596,[596])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c10 : Sol (es ++ triple (149, 170, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(149,[149]),(170,[170]),(816,[816])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c11 : Sol (es ++ triple (149, 202, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(149,[149]),(202,[202]),(848,[848])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c12 : Sol (es ++ triple (149, 306, 680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(149,[149]),(306,[306]),(680,[680])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c13 : Sol (es ++ triple (149, 338, 712)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(149,[149]),(338,[338]),(712,[712])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c14 : Sol (es ++ triple (149, 418, 568)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(149,[149]),(418,[418]),(568,[568])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c15 : Sol (es ++ triple (149, 450, 600)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(149,[149]),(450,[450]),(600,[600])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c16 : Sol (es ++ triple (150, 169, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(150,[150]),(169,[169]),(816,[816])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c17 : Sol (es ++ triple (150, 201, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(150,[150]),(201,[201]),(848,[848])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c18 : Sol (es ++ triple (150, 312, 673)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(150,[150]),(312,[312]),(673,[673])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c19 : Sol (es ++ triple (150, 344, 705)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(150,[150]),(344,[344]),(705,[705])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c20 : Sol (es ++ triple (150, 424, 561)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(150,[150]),(424,[424]),(561,[561])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c21 : Sol (es ++ triple (150, 456, 593)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(150,[150]),(456,[456]),(593,[593])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c22 : Sol (es ++ triple (153, 166, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(153,[153]),(166,[166]),(816,[816])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c23 : Sol (es ++ triple (153, 198, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(153,[153]),(198,[198]),(848,[848])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c24 : Sol (es ++ triple (153, 306, 676)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(153,[153]),(306,[306]),(676,[676])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c25 : Sol (es ++ triple (153, 338, 708)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(153,[153]),(338,[338]),(708,[708])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c26 : Sol (es ++ triple (153, 418, 564)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(153,[153]),(418,[418]),(564,[564])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c27 : Sol (es ++ triple (153, 450, 596)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(153,[153]),(450,[450]),(596,[596])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c28 : Sol (es ++ triple (154, 165, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(154,[154]),(165,[165]),(816,[816])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c29 : Sol (es ++ triple (154, 197, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(154,[154]),(197,[197]),(848,[848])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c30 : Sol (es ++ triple (154, 308, 673)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(154,[154]),(308,[308]),(673,[673])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c31 : Sol (es ++ triple (154, 340, 705)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(154,[154]),(340,[340]),(705,[705])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c32 : Sol (es ++ triple (154, 420, 561)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(154,[154]),(420,[420]),(561,[561])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c33 : Sol (es ++ triple (154, 452, 593)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(154,[154]),(452,[452]),(593,[593])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c34 : Sol (es ++ triple (156, 163, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(156,[156]),(163,[163]),(816,[816])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c35 : Sol (es ++ triple (156, 195, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(156,[156]),(195,[195]),(848,[848])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c36 : Sol (es ++ triple (156, 306, 673)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(156,[156]),(306,[306]),(673,[673])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c37 : Sol (es ++ triple (156, 338, 705)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(156,[156]),(338,[338]),(705,[705])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c38 : Sol (es ++ triple (156, 418, 561)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(156,[156]),(418,[418]),(561,[561])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c39 : Sol (es ++ triple (156, 450, 593)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(156,[156]),(450,[450]),(593,[593])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c40 : Sol (es ++ triple (156, 4115, 4992)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(156,[156]),(4115,[4115]),(4992,[4992])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c41 : Sol (es ++ triple (156, 4227, 4880)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(156,[156]),(4227,[4227]),(4880,[4880])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c42 : Sol (es ++ triple (156, 4370, 4737)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(156,[156]),(4370,[4370]),(4737,[4737])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c43 : Sol (es ++ triple (156, 4482, 4625)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(156,[156]),(4482,[4482]),(4625,[4625])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c44 : Sol (es ++ triple (163, 204, 864)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1191,[163, 1028]),(1244,[204, 1040]),(3948,[864, 1032, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c45 : Sol (es ++ triple (163, 308, 664)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(163,[163]),(308,[308]),(664,[664])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c46 : Sol (es ++ triple (163, 312, 660)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(163,[163]),(312,[312]),(660,[660])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c47 : Sol (es ++ triple (163, 356, 712)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1191,[163, 1028]),(1388,[356, 1032]),(3804,[712, 1040, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c48 : Sol (es ++ triple (163, 360, 708)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1191,[163, 1028]),(3452,[360, 1040, 2052]),(1740,[708, 1032])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c49 : Sol (es ++ triple (163, 404, 568)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(163,[163]),(404,[404]),(568,[568])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c50 : Sol (es ++ triple (163, 408, 564)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(163,[163]),(408,[408]),(564,[564])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c51 : Sol (es ++ triple (163, 452, 616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1191,[163, 1028]),(1484,[452, 1032]),(3708,[616, 1040, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c52 : Sol (es ++ triple (163, 456, 612)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1191,[163, 1028]),(3548,[456, 1040, 2052]),(1644,[612, 1032])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c53 : Sol (es ++ triple (165, 202, 864)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(165,[165]),(1230,[202, 1028]),(864,[864])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c54 : Sol (es ++ triple (165, 306, 664)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(165,[165]),(306,[306]),(664,[664])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c55 : Sol (es ++ triple (165, 354, 712)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1197,[165, 1032]),(1382,[354, 1028]),(3804,[712, 1040, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c56 : Sol (es ++ triple (165, 402, 568)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(165,[165]),(402,[402]),(568,[568])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c57 : Sol (es ++ triple (165, 450, 616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1197,[165, 1032]),(1478,[450, 1028]),(3708,[616, 1040, 2052])],[(0, 8), (1, 9), (3, 11), (4, 11), (3, 12), (2, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c58 : Sol (es ++ triple (166, 201, 864)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(166,[166]),(1229,[201, 1028]),(864,[864])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c59 : Sol (es ++ triple (166, 312, 657)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(166,[166]),(312,[312]),(657,[657])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c60 : Sol (es ++ triple (166, 360, 705)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(166,[166]),(1388,[360, 1028]),(705,[705])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c61 : Sol (es ++ triple (166, 408, 561)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(166,[166]),(408,[408]),(561,[561])],[(0, 8), (1, 9), (4, 10), (2, 10), (3, 10), (2, 11), (3, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c62 : Sol (es ++ triple (166, 456, 609)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(166,[166]),(1484,[456, 1028]),(609,[609])],[(0, 8), (1, 9), (3, 10), (4, 10), (3, 11), (2, 11), (4, 11), (2, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  apply cons_all (P := fun t => Sol (es ++ triple t)) c0; apply cons_all (P := fun t => Sol (es ++ triple t)) c1; apply cons_all (P := fun t => Sol (es ++ triple t)) c2; apply cons_all (P := fun t => Sol (es ++ triple t)) c3; apply cons_all (P := fun t => Sol (es ++ triple t)) c4; apply cons_all (P := fun t => Sol (es ++ triple t)) c5; apply cons_all (P := fun t => Sol (es ++ triple t)) c6; apply cons_all (P := fun t => Sol (es ++ triple t)) c7; apply cons_all (P := fun t => Sol (es ++ triple t)) c8; apply cons_all (P := fun t => Sol (es ++ triple t)) c9; apply cons_all (P := fun t => Sol (es ++ triple t)) c10; apply cons_all (P := fun t => Sol (es ++ triple t)) c11; apply cons_all (P := fun t => Sol (es ++ triple t)) c12; apply cons_all (P := fun t => Sol (es ++ triple t)) c13; apply cons_all (P := fun t => Sol (es ++ triple t)) c14; apply cons_all (P := fun t => Sol (es ++ triple t)) c15; apply cons_all (P := fun t => Sol (es ++ triple t)) c16; apply cons_all (P := fun t => Sol (es ++ triple t)) c17; apply cons_all (P := fun t => Sol (es ++ triple t)) c18; apply cons_all (P := fun t => Sol (es ++ triple t)) c19; apply cons_all (P := fun t => Sol (es ++ triple t)) c20; apply cons_all (P := fun t => Sol (es ++ triple t)) c21; apply cons_all (P := fun t => Sol (es ++ triple t)) c22; apply cons_all (P := fun t => Sol (es ++ triple t)) c23; apply cons_all (P := fun t => Sol (es ++ triple t)) c24; apply cons_all (P := fun t => Sol (es ++ triple t)) c25; apply cons_all (P := fun t => Sol (es ++ triple t)) c26; apply cons_all (P := fun t => Sol (es ++ triple t)) c27; apply cons_all (P := fun t => Sol (es ++ triple t)) c28; apply cons_all (P := fun t => Sol (es ++ triple t)) c29; apply cons_all (P := fun t => Sol (es ++ triple t)) c30; apply cons_all (P := fun t => Sol (es ++ triple t)) c31; apply cons_all (P := fun t => Sol (es ++ triple t)) c32; apply cons_all (P := fun t => Sol (es ++ triple t)) c33; apply cons_all (P := fun t => Sol (es ++ triple t)) c34; apply cons_all (P := fun t => Sol (es ++ triple t)) c35; apply cons_all (P := fun t => Sol (es ++ triple t)) c36; apply cons_all (P := fun t => Sol (es ++ triple t)) c37; apply cons_all (P := fun t => Sol (es ++ triple t)) c38; apply cons_all (P := fun t => Sol (es ++ triple t)) c39; apply cons_all (P := fun t => Sol (es ++ triple t)) c40; apply cons_all (P := fun t => Sol (es ++ triple t)) c41; apply cons_all (P := fun t => Sol (es ++ triple t)) c42; apply cons_all (P := fun t => Sol (es ++ triple t)) c43; apply cons_all (P := fun t => Sol (es ++ triple t)) c44; apply cons_all (P := fun t => Sol (es ++ triple t)) c45; apply cons_all (P := fun t => Sol (es ++ triple t)) c46; apply cons_all (P := fun t => Sol (es ++ triple t)) c47; apply cons_all (P := fun t => Sol (es ++ triple t)) c48; apply cons_all (P := fun t => Sol (es ++ triple t)) c49; apply cons_all (P := fun t => Sol (es ++ triple t)) c50; apply cons_all (P := fun t => Sol (es ++ triple t)) c51; apply cons_all (P := fun t => Sol (es ++ triple t)) c52; apply cons_all (P := fun t => Sol (es ++ triple t)) c53; apply cons_all (P := fun t => Sol (es ++ triple t)) c54; apply cons_all (P := fun t => Sol (es ++ triple t)) c55; apply cons_all (P := fun t => Sol (es ++ triple t)) c56; apply cons_all (P := fun t => Sol (es ++ triple t)) c57; apply cons_all (P := fun t => Sol (es ++ triple t)) c58; apply cons_all (P := fun t => Sol (es ++ triple t)) c59; apply cons_all (P := fun t => Sol (es ++ triple t)) c60; apply cons_all (P := fun t => Sol (es ++ triple t)) c61; apply cons_all (P := fun t => Sol (es ++ triple t)) c62; simp
end EFLM31Three.Case15585P032
