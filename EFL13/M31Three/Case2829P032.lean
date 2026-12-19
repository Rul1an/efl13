module
public import EFL13.M31Three.Case2829
@[expose] public section
namespace EFLM31Three.Case2829P032
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case2829
def sources : List Nat := [114, 116, 120, 135, 139, 141, 142, 147, 149, 150, 153, 154, 156, 163, 165, 166]
def cases : List (Nat × Nat × Nat) := [(114, 165, 712), (114, 169, 708), (114, 197, 680), (114, 201, 676), (114, 293, 840), (114, 297, 836), (114, 325, 808), (114, 329, 804), (116, 163, 712), (116, 169, 706), (116, 195, 680), (116, 201, 674), (116, 291, 840), (116, 297, 834), (116, 323, 808), (116, 329, 802), (120, 163, 708), (120, 165, 706), (120, 195, 676), (120, 197, 674), (120, 291, 836), (120, 293, 834), (120, 323, 804), (120, 325, 802), (163, 204, 624), (163, 212, 616), (163, 216, 612), (163, 300, 912), (163, 308, 904), (163, 312, 900), (163, 396, 816), (163, 404, 808), (163, 408, 804), (165, 202, 624), (165, 210, 616), (165, 216, 610), (165, 298, 912), (165, 306, 904), (165, 312, 898), (165, 394, 816), (165, 402, 808), (165, 408, 802), (166, 201, 624), (166, 209, 616), (166, 297, 912), (166, 305, 904), (166, 393, 816), (166, 401, 808), (166, 1065, 1680), (166, 1073, 1672), (166, 1161, 1584), (166, 1169, 1576), (166, 2089, 2704), (166, 2097, 2696), (166, 2185, 2608), (166, 2193, 2600)]
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem c0 : Sol (es ++ triple (114, 165, 712)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114,[114]),(1191,[165, 1026]),(712,[712])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c1 : Sol (es ++ triple (114, 169, 708)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1142,[114, 1028]),(5295,[169, 1026, 4100]),(2758,[708, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c2 : Sol (es ++ triple (114, 197, 680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114,[114]),(1223,[197, 1026]),(680,[680])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c3 : Sol (es ++ triple (114, 201, 676)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1142,[114, 1028]),(5327,[201, 1026, 4100]),(2726,[676, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c4 : Sol (es ++ triple (114, 293, 840)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114,[114]),(1319,[293, 1026]),(840,[840])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c5 : Sol (es ++ triple (114, 297, 836)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1142,[114, 1028]),(5423,[297, 1026, 4100]),(2886,[836, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c6 : Sol (es ++ triple (114, 325, 808)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(114,[114]),(1351,[325, 1026]),(808,[808])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c7 : Sol (es ++ triple (114, 329, 804)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1142,[114, 1028]),(5455,[329, 1026, 4100]),(2854,[804, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c8 : Sol (es ++ triple (116, 163, 712)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1142,[116, 1026]),(163,[163]),(712,[712])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c9 : Sol (es ++ triple (116, 169, 706)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1142,[116, 1026]),(169,[169]),(706,[706])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c10 : Sol (es ++ triple (116, 195, 680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1142,[116, 1026]),(195,[195]),(680,[680])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c11 : Sol (es ++ triple (116, 201, 674)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1142,[116, 1026]),(201,[201]),(674,[674])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c12 : Sol (es ++ triple (116, 291, 840)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1142,[116, 1026]),(291,[291]),(840,[840])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c13 : Sol (es ++ triple (116, 297, 834)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1142,[116, 1026]),(297,[297]),(834,[834])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c14 : Sol (es ++ triple (116, 323, 808)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1142,[116, 1026]),(323,[323]),(808,[808])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c15 : Sol (es ++ triple (116, 329, 802)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1142,[116, 1026]),(329,[329]),(802,[802])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c16 : Sol (es ++ triple (120, 163, 708)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5246,[120, 1026, 4100]),(1191,[163, 1028]),(2758,[708, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c17 : Sol (es ++ triple (120, 165, 706)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5246,[120, 1026, 4100]),(2215,[165, 2050]),(1734,[706, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c18 : Sol (es ++ triple (120, 195, 676)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5246,[120, 1026, 4100]),(1223,[195, 1028]),(2726,[676, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c19 : Sol (es ++ triple (120, 197, 674)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5246,[120, 1026, 4100]),(2247,[197, 2050]),(1702,[674, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c20 : Sol (es ++ triple (120, 291, 836)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5246,[120, 1026, 4100]),(1319,[291, 1028]),(2886,[836, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c21 : Sol (es ++ triple (120, 293, 834)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5246,[120, 1026, 4100]),(2343,[293, 2050]),(1862,[834, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c22 : Sol (es ++ triple (120, 323, 804)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5246,[120, 1026, 4100]),(1351,[323, 1028]),(2854,[804, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c23 : Sol (es ++ triple (120, 325, 802)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5246,[120, 1026, 4100]),(2375,[325, 2050]),(1830,[802, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c24 : Sol (es ++ triple (163, 204, 624)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(163,[163]),(1230,[204, 1026]),(624,[624])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c25 : Sol (es ++ triple (163, 212, 616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(163,[163]),(1238,[212, 1026]),(616,[616])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c26 : Sol (es ++ triple (163, 216, 612)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1191,[163, 1028]),(5342,[216, 1026, 4100]),(2662,[612, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c27 : Sol (es ++ triple (163, 300, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(163,[163]),(1326,[300, 1026]),(912,[912])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c28 : Sol (es ++ triple (163, 308, 904)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(163,[163]),(1334,[308, 1026]),(904,[904])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c29 : Sol (es ++ triple (163, 312, 900)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1191,[163, 1028]),(5438,[312, 1026, 4100]),(2950,[900, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c30 : Sol (es ++ triple (163, 396, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(163,[163]),(1422,[396, 1026]),(816,[816])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c31 : Sol (es ++ triple (163, 404, 808)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(163,[163]),(1430,[404, 1026]),(808,[808])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c32 : Sol (es ++ triple (163, 408, 804)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1191,[163, 1028]),(5534,[408, 1026, 4100]),(2854,[804, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c33 : Sol (es ++ triple (165, 202, 624)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1191,[165, 1026]),(202,[202]),(624,[624])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c34 : Sol (es ++ triple (165, 210, 616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1191,[165, 1026]),(210,[210]),(616,[616])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c35 : Sol (es ++ triple (165, 216, 610)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1191,[165, 1026]),(216,[216]),(610,[610])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c36 : Sol (es ++ triple (165, 298, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1191,[165, 1026]),(298,[298]),(912,[912])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c37 : Sol (es ++ triple (165, 306, 904)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1191,[165, 1026]),(306,[306]),(904,[904])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c38 : Sol (es ++ triple (165, 312, 898)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1191,[165, 1026]),(312,[312]),(898,[898])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c39 : Sol (es ++ triple (165, 394, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1191,[165, 1026]),(394,[394]),(816,[816])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c40 : Sol (es ++ triple (165, 402, 808)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1191,[165, 1026]),(402,[402]),(808,[808])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c41 : Sol (es ++ triple (165, 408, 802)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1191,[165, 1026]),(408,[408]),(802,[802])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c42 : Sol (es ++ triple (166, 201, 624)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(166,[166]),(5327,[201, 1026, 4100]),(3702,[624, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c43 : Sol (es ++ triple (166, 209, 616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(166,[166]),(5335,[209, 1026, 4100]),(3694,[616, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c44 : Sol (es ++ triple (166, 297, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(166,[166]),(5423,[297, 1026, 4100]),(3990,[912, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c45 : Sol (es ++ triple (166, 305, 904)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(166,[166]),(5431,[305, 1026, 4100]),(3982,[904, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c46 : Sol (es ++ triple (166, 393, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(166,[166]),(5519,[393, 1026, 4100]),(3894,[816, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c47 : Sol (es ++ triple (166, 401, 808)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(166,[166]),(5527,[401, 1026, 4100]),(3886,[808, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c48 : Sol (es ++ triple (166, 1065, 1680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(166,[166]),(1065,[1065]),(1680,[1680])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c49 : Sol (es ++ triple (166, 1073, 1672)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(166,[166]),(1073,[1073]),(1672,[1672])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c50 : Sol (es ++ triple (166, 1161, 1584)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(166,[166]),(1161,[1161]),(1584,[1584])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c51 : Sol (es ++ triple (166, 1169, 1576)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(166,[166]),(1169,[1169]),(1576,[1576])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c52 : Sol (es ++ triple (166, 2089, 2704)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(166,[166]),(2089,[2089]),(2704,[2704])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c53 : Sol (es ++ triple (166, 2097, 2696)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(166,[166]),(2097,[2097]),(2696,[2696])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c54 : Sol (es ++ triple (166, 2185, 2608)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(166,[166]),(2185,[2185]),(2608,[2608])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c55 : Sol (es ++ triple (166, 2193, 2600)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(166,[166]),(2193,[2193]),(2600,[2600])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  apply cons_all (P := fun t => Sol (es ++ triple t)) c0; apply cons_all (P := fun t => Sol (es ++ triple t)) c1; apply cons_all (P := fun t => Sol (es ++ triple t)) c2; apply cons_all (P := fun t => Sol (es ++ triple t)) c3; apply cons_all (P := fun t => Sol (es ++ triple t)) c4; apply cons_all (P := fun t => Sol (es ++ triple t)) c5; apply cons_all (P := fun t => Sol (es ++ triple t)) c6; apply cons_all (P := fun t => Sol (es ++ triple t)) c7; apply cons_all (P := fun t => Sol (es ++ triple t)) c8; apply cons_all (P := fun t => Sol (es ++ triple t)) c9; apply cons_all (P := fun t => Sol (es ++ triple t)) c10; apply cons_all (P := fun t => Sol (es ++ triple t)) c11; apply cons_all (P := fun t => Sol (es ++ triple t)) c12; apply cons_all (P := fun t => Sol (es ++ triple t)) c13; apply cons_all (P := fun t => Sol (es ++ triple t)) c14; apply cons_all (P := fun t => Sol (es ++ triple t)) c15; apply cons_all (P := fun t => Sol (es ++ triple t)) c16; apply cons_all (P := fun t => Sol (es ++ triple t)) c17; apply cons_all (P := fun t => Sol (es ++ triple t)) c18; apply cons_all (P := fun t => Sol (es ++ triple t)) c19; apply cons_all (P := fun t => Sol (es ++ triple t)) c20; apply cons_all (P := fun t => Sol (es ++ triple t)) c21; apply cons_all (P := fun t => Sol (es ++ triple t)) c22; apply cons_all (P := fun t => Sol (es ++ triple t)) c23; apply cons_all (P := fun t => Sol (es ++ triple t)) c24; apply cons_all (P := fun t => Sol (es ++ triple t)) c25; apply cons_all (P := fun t => Sol (es ++ triple t)) c26; apply cons_all (P := fun t => Sol (es ++ triple t)) c27; apply cons_all (P := fun t => Sol (es ++ triple t)) c28; apply cons_all (P := fun t => Sol (es ++ triple t)) c29; apply cons_all (P := fun t => Sol (es ++ triple t)) c30; apply cons_all (P := fun t => Sol (es ++ triple t)) c31; apply cons_all (P := fun t => Sol (es ++ triple t)) c32; apply cons_all (P := fun t => Sol (es ++ triple t)) c33; apply cons_all (P := fun t => Sol (es ++ triple t)) c34; apply cons_all (P := fun t => Sol (es ++ triple t)) c35; apply cons_all (P := fun t => Sol (es ++ triple t)) c36; apply cons_all (P := fun t => Sol (es ++ triple t)) c37; apply cons_all (P := fun t => Sol (es ++ triple t)) c38; apply cons_all (P := fun t => Sol (es ++ triple t)) c39; apply cons_all (P := fun t => Sol (es ++ triple t)) c40; apply cons_all (P := fun t => Sol (es ++ triple t)) c41; apply cons_all (P := fun t => Sol (es ++ triple t)) c42; apply cons_all (P := fun t => Sol (es ++ triple t)) c43; apply cons_all (P := fun t => Sol (es ++ triple t)) c44; apply cons_all (P := fun t => Sol (es ++ triple t)) c45; apply cons_all (P := fun t => Sol (es ++ triple t)) c46; apply cons_all (P := fun t => Sol (es ++ triple t)) c47; apply cons_all (P := fun t => Sol (es ++ triple t)) c48; apply cons_all (P := fun t => Sol (es ++ triple t)) c49; apply cons_all (P := fun t => Sol (es ++ triple t)) c50; apply cons_all (P := fun t => Sol (es ++ triple t)) c51; apply cons_all (P := fun t => Sol (es ++ triple t)) c52; apply cons_all (P := fun t => Sol (es ++ triple t)) c53; apply cons_all (P := fun t => Sol (es ++ triple t)) c54; apply cons_all (P := fun t => Sol (es ++ triple t)) c55; simp
end EFLM31Three.Case2829P032
