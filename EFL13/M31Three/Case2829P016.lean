module
public import EFL13.M31Three.Case2829
@[expose] public section
namespace EFLM31Three.Case2829P016
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case2829
def sources : List Nat := [75, 77, 78, 83, 85, 86, 89, 90, 92, 99, 101, 102, 105, 106, 108, 113]
def cases : List (Nat × Nat × Nat) := [(99, 172, 720), (99, 180, 712), (99, 184, 708), (99, 204, 688), (99, 212, 680), (99, 216, 676), (99, 300, 848), (99, 308, 840), (99, 312, 836), (99, 332, 816), (99, 340, 808), (99, 344, 804), (101, 170, 720), (101, 178, 712), (101, 184, 706), (101, 202, 688), (101, 210, 680), (101, 216, 674), (101, 298, 848), (101, 306, 840), (101, 312, 834), (101, 330, 816), (101, 338, 808), (101, 344, 802), (102, 169, 720), (102, 177, 712), (102, 201, 688), (102, 209, 680), (102, 297, 848), (102, 305, 840), (102, 329, 816), (102, 337, 808), (102, 1065, 1616), (102, 1073, 1608), (102, 1097, 1584), (102, 1105, 1576), (102, 2089, 2640), (102, 2097, 2632), (102, 2121, 2608), (102, 2129, 2600), (105, 166, 720), (105, 178, 708), (105, 180, 706), (105, 198, 688), (105, 210, 676), (105, 212, 674), (105, 294, 848), (105, 306, 836), (105, 308, 834), (105, 326, 816), (105, 338, 804), (105, 340, 802), (106, 165, 720), (106, 177, 708), (106, 197, 688), (106, 209, 676), (106, 293, 848), (106, 305, 836), (106, 325, 816), (106, 337, 804), (108, 163, 720), (108, 177, 706), (108, 195, 688), (108, 209, 674), (108, 291, 848), (108, 305, 834), (108, 323, 816), (108, 337, 802), (113, 166, 712), (113, 170, 708), (113, 172, 706), (113, 198, 680), (113, 202, 676), (113, 204, 674), (113, 294, 840), (113, 298, 836), (113, 300, 834), (113, 326, 808), (113, 330, 804), (113, 332, 802)]
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem c0 : Sol (es ++ triple (99, 172, 720)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(99,[99]),(1198,[172, 1026]),(720,[720])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c1 : Sol (es ++ triple (99, 180, 712)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(99,[99]),(1206,[180, 1026]),(712,[712])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c2 : Sol (es ++ triple (99, 184, 708)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[99, 1028]),(5310,[184, 1026, 4100]),(2758,[708, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c3 : Sol (es ++ triple (99, 204, 688)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(99,[99]),(1230,[204, 1026]),(688,[688])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c4 : Sol (es ++ triple (99, 212, 680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(99,[99]),(1238,[212, 1026]),(680,[680])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c5 : Sol (es ++ triple (99, 216, 676)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[99, 1028]),(5342,[216, 1026, 4100]),(2726,[676, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c6 : Sol (es ++ triple (99, 300, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(99,[99]),(1326,[300, 1026]),(848,[848])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c7 : Sol (es ++ triple (99, 308, 840)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(99,[99]),(1334,[308, 1026]),(840,[840])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c8 : Sol (es ++ triple (99, 312, 836)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[99, 1028]),(5438,[312, 1026, 4100]),(2886,[836, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c9 : Sol (es ++ triple (99, 332, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(99,[99]),(1358,[332, 1026]),(816,[816])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c10 : Sol (es ++ triple (99, 340, 808)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(99,[99]),(1366,[340, 1026]),(808,[808])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c11 : Sol (es ++ triple (99, 344, 804)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[99, 1028]),(5470,[344, 1026, 4100]),(2854,[804, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c12 : Sol (es ++ triple (101, 170, 720)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[101, 1026]),(170,[170]),(720,[720])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c13 : Sol (es ++ triple (101, 178, 712)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[101, 1026]),(178,[178]),(712,[712])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c14 : Sol (es ++ triple (101, 184, 706)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[101, 1026]),(184,[184]),(706,[706])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c15 : Sol (es ++ triple (101, 202, 688)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[101, 1026]),(202,[202]),(688,[688])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c16 : Sol (es ++ triple (101, 210, 680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[101, 1026]),(210,[210]),(680,[680])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c17 : Sol (es ++ triple (101, 216, 674)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[101, 1026]),(216,[216]),(674,[674])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c18 : Sol (es ++ triple (101, 298, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[101, 1026]),(298,[298]),(848,[848])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c19 : Sol (es ++ triple (101, 306, 840)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[101, 1026]),(306,[306]),(840,[840])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c20 : Sol (es ++ triple (101, 312, 834)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[101, 1026]),(312,[312]),(834,[834])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c21 : Sol (es ++ triple (101, 330, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[101, 1026]),(330,[330]),(816,[816])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c22 : Sol (es ++ triple (101, 338, 808)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[101, 1026]),(338,[338]),(808,[808])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c23 : Sol (es ++ triple (101, 344, 802)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1127,[101, 1026]),(344,[344]),(802,[802])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c24 : Sol (es ++ triple (102, 169, 720)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(5295,[169, 1026, 4100]),(3798,[720, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c25 : Sol (es ++ triple (102, 177, 712)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(5303,[177, 1026, 4100]),(3790,[712, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c26 : Sol (es ++ triple (102, 201, 688)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(5327,[201, 1026, 4100]),(3766,[688, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c27 : Sol (es ++ triple (102, 209, 680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(5335,[209, 1026, 4100]),(3758,[680, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c28 : Sol (es ++ triple (102, 297, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(5423,[297, 1026, 4100]),(3926,[848, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c29 : Sol (es ++ triple (102, 305, 840)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(5431,[305, 1026, 4100]),(3918,[840, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c30 : Sol (es ++ triple (102, 329, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(5455,[329, 1026, 4100]),(3894,[816, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c31 : Sol (es ++ triple (102, 337, 808)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(5463,[337, 1026, 4100]),(3886,[808, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c32 : Sol (es ++ triple (102, 1065, 1616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(1065,[1065]),(1616,[1616])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c33 : Sol (es ++ triple (102, 1073, 1608)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(1073,[1073]),(1608,[1608])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c34 : Sol (es ++ triple (102, 1097, 1584)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(1097,[1097]),(1584,[1584])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c35 : Sol (es ++ triple (102, 1105, 1576)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(1105,[1105]),(1576,[1576])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c36 : Sol (es ++ triple (102, 2089, 2640)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(2089,[2089]),(2640,[2640])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c37 : Sol (es ++ triple (102, 2097, 2632)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(2097,[2097]),(2632,[2632])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c38 : Sol (es ++ triple (102, 2121, 2608)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(2121,[2121]),(2608,[2608])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c39 : Sol (es ++ triple (102, 2129, 2600)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(102,[102]),(2129,[2129]),(2600,[2600])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c40 : Sol (es ++ triple (105, 166, 720)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5231,[105, 1026, 4100]),(166,[166]),(3798,[720, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c41 : Sol (es ++ triple (105, 178, 708)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5231,[105, 1026, 4100]),(1206,[178, 1028]),(2758,[708, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c42 : Sol (es ++ triple (105, 180, 706)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5231,[105, 1026, 4100]),(2230,[180, 2050]),(1734,[706, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c43 : Sol (es ++ triple (105, 198, 688)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5231,[105, 1026, 4100]),(198,[198]),(3766,[688, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c44 : Sol (es ++ triple (105, 210, 676)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5231,[105, 1026, 4100]),(1238,[210, 1028]),(2726,[676, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c45 : Sol (es ++ triple (105, 212, 674)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5231,[105, 1026, 4100]),(2262,[212, 2050]),(1702,[674, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c46 : Sol (es ++ triple (105, 294, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5231,[105, 1026, 4100]),(294,[294]),(3926,[848, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c47 : Sol (es ++ triple (105, 306, 836)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5231,[105, 1026, 4100]),(1334,[306, 1028]),(2886,[836, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c48 : Sol (es ++ triple (105, 308, 834)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5231,[105, 1026, 4100]),(2358,[308, 2050]),(1862,[834, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c49 : Sol (es ++ triple (105, 326, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5231,[105, 1026, 4100]),(326,[326]),(3894,[816, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c50 : Sol (es ++ triple (105, 338, 804)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5231,[105, 1026, 4100]),(1366,[338, 1028]),(2854,[804, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c51 : Sol (es ++ triple (105, 340, 802)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5231,[105, 1026, 4100]),(2390,[340, 2050]),(1830,[802, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c52 : Sol (es ++ triple (106, 165, 720)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(106,[106]),(1191,[165, 1026]),(720,[720])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c53 : Sol (es ++ triple (106, 177, 708)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1134,[106, 1028]),(5303,[177, 1026, 4100]),(2758,[708, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c54 : Sol (es ++ triple (106, 197, 688)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(106,[106]),(1223,[197, 1026]),(688,[688])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c55 : Sol (es ++ triple (106, 209, 676)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1134,[106, 1028]),(5335,[209, 1026, 4100]),(2726,[676, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c56 : Sol (es ++ triple (106, 293, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(106,[106]),(1319,[293, 1026]),(848,[848])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c57 : Sol (es ++ triple (106, 305, 836)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1134,[106, 1028]),(5431,[305, 1026, 4100]),(2886,[836, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c58 : Sol (es ++ triple (106, 325, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(106,[106]),(1351,[325, 1026]),(816,[816])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c59 : Sol (es ++ triple (106, 337, 804)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1134,[106, 1028]),(5463,[337, 1026, 4100]),(2854,[804, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c60 : Sol (es ++ triple (108, 163, 720)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1134,[108, 1026]),(163,[163]),(720,[720])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c61 : Sol (es ++ triple (108, 177, 706)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1134,[108, 1026]),(177,[177]),(706,[706])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c62 : Sol (es ++ triple (108, 195, 688)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1134,[108, 1026]),(195,[195]),(688,[688])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c63 : Sol (es ++ triple (108, 209, 674)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1134,[108, 1026]),(209,[209]),(674,[674])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c64 : Sol (es ++ triple (108, 291, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1134,[108, 1026]),(291,[291]),(848,[848])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c65 : Sol (es ++ triple (108, 305, 834)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1134,[108, 1026]),(305,[305]),(834,[834])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c66 : Sol (es ++ triple (108, 323, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1134,[108, 1026]),(323,[323]),(816,[816])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c67 : Sol (es ++ triple (108, 337, 802)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1134,[108, 1026]),(337,[337]),(802,[802])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c68 : Sol (es ++ triple (113, 166, 712)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5239,[113, 1026, 4100]),(166,[166]),(3790,[712, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c69 : Sol (es ++ triple (113, 170, 708)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5239,[113, 1026, 4100]),(1198,[170, 1028]),(2758,[708, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c70 : Sol (es ++ triple (113, 172, 706)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5239,[113, 1026, 4100]),(2222,[172, 2050]),(1734,[706, 1028])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c71 : Sol (es ++ triple (113, 198, 680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5239,[113, 1026, 4100]),(198,[198]),(3758,[680, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c72 : Sol (es ++ triple (113, 202, 676)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5239,[113, 1026, 4100]),(1230,[202, 1028]),(2726,[676, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c73 : Sol (es ++ triple (113, 204, 674)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5239,[113, 1026, 4100]),(2254,[204, 2050]),(1702,[674, 1028])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c74 : Sol (es ++ triple (113, 294, 840)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5239,[113, 1026, 4100]),(294,[294]),(3918,[840, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c75 : Sol (es ++ triple (113, 298, 836)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5239,[113, 1026, 4100]),(1326,[298, 1028]),(2886,[836, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c76 : Sol (es ++ triple (113, 300, 834)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5239,[113, 1026, 4100]),(2350,[300, 2050]),(1862,[834, 1028])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c77 : Sol (es ++ triple (113, 326, 808)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5239,[113, 1026, 4100]),(326,[326]),(3886,[808, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c78 : Sol (es ++ triple (113, 330, 804)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5239,[113, 1026, 4100]),(1358,[330, 1028]),(2854,[804, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c79 : Sol (es ++ triple (113, 332, 802)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5239,[113, 1026, 4100]),(2382,[332, 2050]),(1830,[802, 1028])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  apply cons_all (P := fun t => Sol (es ++ triple t)) c0; apply cons_all (P := fun t => Sol (es ++ triple t)) c1; apply cons_all (P := fun t => Sol (es ++ triple t)) c2; apply cons_all (P := fun t => Sol (es ++ triple t)) c3; apply cons_all (P := fun t => Sol (es ++ triple t)) c4; apply cons_all (P := fun t => Sol (es ++ triple t)) c5; apply cons_all (P := fun t => Sol (es ++ triple t)) c6; apply cons_all (P := fun t => Sol (es ++ triple t)) c7; apply cons_all (P := fun t => Sol (es ++ triple t)) c8; apply cons_all (P := fun t => Sol (es ++ triple t)) c9; apply cons_all (P := fun t => Sol (es ++ triple t)) c10; apply cons_all (P := fun t => Sol (es ++ triple t)) c11; apply cons_all (P := fun t => Sol (es ++ triple t)) c12; apply cons_all (P := fun t => Sol (es ++ triple t)) c13; apply cons_all (P := fun t => Sol (es ++ triple t)) c14; apply cons_all (P := fun t => Sol (es ++ triple t)) c15; apply cons_all (P := fun t => Sol (es ++ triple t)) c16; apply cons_all (P := fun t => Sol (es ++ triple t)) c17; apply cons_all (P := fun t => Sol (es ++ triple t)) c18; apply cons_all (P := fun t => Sol (es ++ triple t)) c19; apply cons_all (P := fun t => Sol (es ++ triple t)) c20; apply cons_all (P := fun t => Sol (es ++ triple t)) c21; apply cons_all (P := fun t => Sol (es ++ triple t)) c22; apply cons_all (P := fun t => Sol (es ++ triple t)) c23; apply cons_all (P := fun t => Sol (es ++ triple t)) c24; apply cons_all (P := fun t => Sol (es ++ triple t)) c25; apply cons_all (P := fun t => Sol (es ++ triple t)) c26; apply cons_all (P := fun t => Sol (es ++ triple t)) c27; apply cons_all (P := fun t => Sol (es ++ triple t)) c28; apply cons_all (P := fun t => Sol (es ++ triple t)) c29; apply cons_all (P := fun t => Sol (es ++ triple t)) c30; apply cons_all (P := fun t => Sol (es ++ triple t)) c31; apply cons_all (P := fun t => Sol (es ++ triple t)) c32; apply cons_all (P := fun t => Sol (es ++ triple t)) c33; apply cons_all (P := fun t => Sol (es ++ triple t)) c34; apply cons_all (P := fun t => Sol (es ++ triple t)) c35; apply cons_all (P := fun t => Sol (es ++ triple t)) c36; apply cons_all (P := fun t => Sol (es ++ triple t)) c37; apply cons_all (P := fun t => Sol (es ++ triple t)) c38; apply cons_all (P := fun t => Sol (es ++ triple t)) c39; apply cons_all (P := fun t => Sol (es ++ triple t)) c40; apply cons_all (P := fun t => Sol (es ++ triple t)) c41; apply cons_all (P := fun t => Sol (es ++ triple t)) c42; apply cons_all (P := fun t => Sol (es ++ triple t)) c43; apply cons_all (P := fun t => Sol (es ++ triple t)) c44; apply cons_all (P := fun t => Sol (es ++ triple t)) c45; apply cons_all (P := fun t => Sol (es ++ triple t)) c46; apply cons_all (P := fun t => Sol (es ++ triple t)) c47; apply cons_all (P := fun t => Sol (es ++ triple t)) c48; apply cons_all (P := fun t => Sol (es ++ triple t)) c49; apply cons_all (P := fun t => Sol (es ++ triple t)) c50; apply cons_all (P := fun t => Sol (es ++ triple t)) c51; apply cons_all (P := fun t => Sol (es ++ triple t)) c52; apply cons_all (P := fun t => Sol (es ++ triple t)) c53; apply cons_all (P := fun t => Sol (es ++ triple t)) c54; apply cons_all (P := fun t => Sol (es ++ triple t)) c55; apply cons_all (P := fun t => Sol (es ++ triple t)) c56; apply cons_all (P := fun t => Sol (es ++ triple t)) c57; apply cons_all (P := fun t => Sol (es ++ triple t)) c58; apply cons_all (P := fun t => Sol (es ++ triple t)) c59; apply cons_all (P := fun t => Sol (es ++ triple t)) c60; apply cons_all (P := fun t => Sol (es ++ triple t)) c61; apply cons_all (P := fun t => Sol (es ++ triple t)) c62; apply cons_all (P := fun t => Sol (es ++ triple t)) c63; apply cons_all (P := fun t => Sol (es ++ triple t)) c64; apply cons_all (P := fun t => Sol (es ++ triple t)) c65; apply cons_all (P := fun t => Sol (es ++ triple t)) c66; apply cons_all (P := fun t => Sol (es ++ triple t)) c67; apply cons_all (P := fun t => Sol (es ++ triple t)) c68; apply cons_all (P := fun t => Sol (es ++ triple t)) c69; apply cons_all (P := fun t => Sol (es ++ triple t)) c70; apply cons_all (P := fun t => Sol (es ++ triple t)) c71; apply cons_all (P := fun t => Sol (es ++ triple t)) c72; apply cons_all (P := fun t => Sol (es ++ triple t)) c73; apply cons_all (P := fun t => Sol (es ++ triple t)) c74; apply cons_all (P := fun t => Sol (es ++ triple t)) c75; apply cons_all (P := fun t => Sol (es ++ triple t)) c76; apply cons_all (P := fun t => Sol (es ++ triple t)) c77; apply cons_all (P := fun t => Sol (es ++ triple t)) c78; apply cons_all (P := fun t => Sol (es ++ triple t)) c79; simp
end EFLM31Three.Case2829P016
