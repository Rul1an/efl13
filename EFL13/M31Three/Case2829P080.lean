module
public import EFL13.M31Three.Case2829
@[expose] public section
namespace EFLM31Three.Case2829P080
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case2829
def sources : List Nat := [291, 293, 294, 297, 298, 300, 305, 306, 308, 312, 323, 325, 326, 329, 330, 332]
def cases : List (Nat × Nat × Nat) := [(291, 332, 624), (291, 340, 616), (291, 344, 612), (291, 396, 688), (291, 404, 680), (291, 408, 676), (293, 330, 624), (293, 338, 616), (293, 344, 610), (293, 394, 688), (293, 402, 680), (293, 408, 674), (294, 329, 624), (294, 337, 616), (294, 393, 688), (294, 401, 680), (294, 1065, 1808), (294, 1073, 1800), (294, 1289, 1584), (294, 1297, 1576), (294, 2089, 2832), (294, 2097, 2824), (294, 2313, 2608), (294, 2321, 2600), (297, 326, 624), (297, 338, 612), (297, 340, 610), (297, 390, 688), (297, 402, 676), (297, 404, 674), (298, 325, 624), (298, 337, 612), (298, 389, 688), (298, 401, 676), (300, 323, 624), (300, 337, 610), (300, 387, 688), (300, 401, 674), (305, 326, 616), (305, 330, 612), (305, 332, 610), (305, 390, 680), (305, 394, 676), (305, 396, 674), (306, 325, 616), (306, 329, 612), (306, 389, 680), (306, 393, 676), (308, 323, 616), (308, 329, 610), (308, 387, 680), (308, 393, 674), (312, 323, 612), (312, 325, 610), (312, 387, 676), (312, 389, 674), (323, 396, 720), (323, 404, 712), (323, 408, 708), (325, 394, 720), (325, 402, 712), (325, 408, 706), (326, 393, 720), (326, 401, 712), (326, 1097, 1808), (326, 1105, 1800), (326, 1289, 1616), (326, 1297, 1608), (326, 2121, 2832), (326, 2129, 2824), (326, 2313, 2640), (326, 2321, 2632), (329, 390, 720), (329, 402, 708), (329, 404, 706), (330, 389, 720), (330, 401, 708), (332, 387, 720), (332, 401, 706)]
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem c0 : Sol (es ++ triple (291, 332, 624)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(291,[291]),(1358,[332, 1026]),(624,[624])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c1 : Sol (es ++ triple (291, 340, 616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(291,[291]),(1366,[340, 1026]),(616,[616])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c2 : Sol (es ++ triple (291, 344, 612)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1319,[291, 1028]),(5470,[344, 1026, 4100]),(2662,[612, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c3 : Sol (es ++ triple (291, 396, 688)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(291,[291]),(1422,[396, 1026]),(688,[688])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c4 : Sol (es ++ triple (291, 404, 680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(291,[291]),(1430,[404, 1026]),(680,[680])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c5 : Sol (es ++ triple (291, 408, 676)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1319,[291, 1028]),(5534,[408, 1026, 4100]),(2726,[676, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c6 : Sol (es ++ triple (293, 330, 624)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1319,[293, 1026]),(330,[330]),(624,[624])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c7 : Sol (es ++ triple (293, 338, 616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1319,[293, 1026]),(338,[338]),(616,[616])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c8 : Sol (es ++ triple (293, 344, 610)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1319,[293, 1026]),(344,[344]),(610,[610])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c9 : Sol (es ++ triple (293, 394, 688)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1319,[293, 1026]),(394,[394]),(688,[688])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c10 : Sol (es ++ triple (293, 402, 680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1319,[293, 1026]),(402,[402]),(680,[680])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c11 : Sol (es ++ triple (293, 408, 674)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1319,[293, 1026]),(408,[408]),(674,[674])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c12 : Sol (es ++ triple (294, 329, 624)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(294,[294]),(5455,[329, 1026, 4100]),(3702,[624, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c13 : Sol (es ++ triple (294, 337, 616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(294,[294]),(5463,[337, 1026, 4100]),(3694,[616, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c14 : Sol (es ++ triple (294, 393, 688)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(294,[294]),(5519,[393, 1026, 4100]),(3766,[688, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c15 : Sol (es ++ triple (294, 401, 680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(294,[294]),(5527,[401, 1026, 4100]),(3758,[680, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c16 : Sol (es ++ triple (294, 1065, 1808)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(294,[294]),(1065,[1065]),(1808,[1808])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c17 : Sol (es ++ triple (294, 1073, 1800)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(294,[294]),(1073,[1073]),(1800,[1800])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c18 : Sol (es ++ triple (294, 1289, 1584)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(294,[294]),(1289,[1289]),(1584,[1584])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c19 : Sol (es ++ triple (294, 1297, 1576)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(294,[294]),(1297,[1297]),(1576,[1576])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c20 : Sol (es ++ triple (294, 2089, 2832)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(294,[294]),(2089,[2089]),(2832,[2832])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c21 : Sol (es ++ triple (294, 2097, 2824)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(294,[294]),(2097,[2097]),(2824,[2824])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c22 : Sol (es ++ triple (294, 2313, 2608)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(294,[294]),(2313,[2313]),(2608,[2608])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c23 : Sol (es ++ triple (294, 2321, 2600)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(294,[294]),(2321,[2321]),(2600,[2600])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c24 : Sol (es ++ triple (297, 326, 624)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5423,[297, 1026, 4100]),(326,[326]),(3702,[624, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c25 : Sol (es ++ triple (297, 338, 612)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5423,[297, 1026, 4100]),(1366,[338, 1028]),(2662,[612, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c26 : Sol (es ++ triple (297, 340, 610)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5423,[297, 1026, 4100]),(2390,[340, 2050]),(1638,[610, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c27 : Sol (es ++ triple (297, 390, 688)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5423,[297, 1026, 4100]),(390,[390]),(3766,[688, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c28 : Sol (es ++ triple (297, 402, 676)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5423,[297, 1026, 4100]),(1430,[402, 1028]),(2726,[676, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c29 : Sol (es ++ triple (297, 404, 674)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5423,[297, 1026, 4100]),(2454,[404, 2050]),(1702,[674, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c30 : Sol (es ++ triple (298, 325, 624)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(298,[298]),(1351,[325, 1026]),(624,[624])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c31 : Sol (es ++ triple (298, 337, 612)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1326,[298, 1028]),(5463,[337, 1026, 4100]),(2662,[612, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c32 : Sol (es ++ triple (298, 389, 688)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(298,[298]),(1415,[389, 1026]),(688,[688])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c33 : Sol (es ++ triple (298, 401, 676)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1326,[298, 1028]),(5527,[401, 1026, 4100]),(2726,[676, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c34 : Sol (es ++ triple (300, 323, 624)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1326,[300, 1026]),(323,[323]),(624,[624])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c35 : Sol (es ++ triple (300, 337, 610)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1326,[300, 1026]),(337,[337]),(610,[610])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c36 : Sol (es ++ triple (300, 387, 688)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1326,[300, 1026]),(387,[387]),(688,[688])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c37 : Sol (es ++ triple (300, 401, 674)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1326,[300, 1026]),(401,[401]),(674,[674])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c38 : Sol (es ++ triple (305, 326, 616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5431,[305, 1026, 4100]),(326,[326]),(3694,[616, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c39 : Sol (es ++ triple (305, 330, 612)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5431,[305, 1026, 4100]),(1358,[330, 1028]),(2662,[612, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c40 : Sol (es ++ triple (305, 332, 610)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5431,[305, 1026, 4100]),(2382,[332, 2050]),(1638,[610, 1028])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c41 : Sol (es ++ triple (305, 390, 680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5431,[305, 1026, 4100]),(390,[390]),(3758,[680, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c42 : Sol (es ++ triple (305, 394, 676)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5431,[305, 1026, 4100]),(1422,[394, 1028]),(2726,[676, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c43 : Sol (es ++ triple (305, 396, 674)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5431,[305, 1026, 4100]),(2446,[396, 2050]),(1702,[674, 1028])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c44 : Sol (es ++ triple (306, 325, 616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(306,[306]),(1351,[325, 1026]),(616,[616])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c45 : Sol (es ++ triple (306, 329, 612)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1334,[306, 1028]),(5455,[329, 1026, 4100]),(2662,[612, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c46 : Sol (es ++ triple (306, 389, 680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(306,[306]),(1415,[389, 1026]),(680,[680])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c47 : Sol (es ++ triple (306, 393, 676)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1334,[306, 1028]),(5519,[393, 1026, 4100]),(2726,[676, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c48 : Sol (es ++ triple (308, 323, 616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1334,[308, 1026]),(323,[323]),(616,[616])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c49 : Sol (es ++ triple (308, 329, 610)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1334,[308, 1026]),(329,[329]),(610,[610])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c50 : Sol (es ++ triple (308, 387, 680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1334,[308, 1026]),(387,[387]),(680,[680])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c51 : Sol (es ++ triple (308, 393, 674)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1334,[308, 1026]),(393,[393]),(674,[674])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c52 : Sol (es ++ triple (312, 323, 612)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5438,[312, 1026, 4100]),(1351,[323, 1028]),(2662,[612, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c53 : Sol (es ++ triple (312, 325, 610)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5438,[312, 1026, 4100]),(2375,[325, 2050]),(1638,[610, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c54 : Sol (es ++ triple (312, 387, 676)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5438,[312, 1026, 4100]),(1415,[387, 1028]),(2726,[676, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c55 : Sol (es ++ triple (312, 389, 674)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5438,[312, 1026, 4100]),(2439,[389, 2050]),(1702,[674, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c56 : Sol (es ++ triple (323, 396, 720)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(323,[323]),(1422,[396, 1026]),(720,[720])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c57 : Sol (es ++ triple (323, 404, 712)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(323,[323]),(1430,[404, 1026]),(712,[712])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c58 : Sol (es ++ triple (323, 408, 708)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1351,[323, 1028]),(5534,[408, 1026, 4100]),(2758,[708, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c59 : Sol (es ++ triple (325, 394, 720)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1351,[325, 1026]),(394,[394]),(720,[720])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c60 : Sol (es ++ triple (325, 402, 712)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1351,[325, 1026]),(402,[402]),(712,[712])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c61 : Sol (es ++ triple (325, 408, 706)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1351,[325, 1026]),(408,[408]),(706,[706])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c62 : Sol (es ++ triple (326, 393, 720)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(326,[326]),(5519,[393, 1026, 4100]),(3798,[720, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c63 : Sol (es ++ triple (326, 401, 712)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(326,[326]),(5527,[401, 1026, 4100]),(3790,[712, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c64 : Sol (es ++ triple (326, 1097, 1808)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(326,[326]),(1097,[1097]),(1808,[1808])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c65 : Sol (es ++ triple (326, 1105, 1800)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(326,[326]),(1105,[1105]),(1800,[1800])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c66 : Sol (es ++ triple (326, 1289, 1616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(326,[326]),(1289,[1289]),(1616,[1616])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c67 : Sol (es ++ triple (326, 1297, 1608)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(326,[326]),(1297,[1297]),(1608,[1608])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c68 : Sol (es ++ triple (326, 2121, 2832)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(326,[326]),(2121,[2121]),(2832,[2832])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c69 : Sol (es ++ triple (326, 2129, 2824)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(326,[326]),(2129,[2129]),(2824,[2824])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c70 : Sol (es ++ triple (326, 2313, 2640)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(326,[326]),(2313,[2313]),(2640,[2640])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c71 : Sol (es ++ triple (326, 2321, 2632)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(326,[326]),(2321,[2321]),(2632,[2632])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c72 : Sol (es ++ triple (329, 390, 720)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5455,[329, 1026, 4100]),(390,[390]),(3798,[720, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c73 : Sol (es ++ triple (329, 402, 708)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5455,[329, 1026, 4100]),(1430,[402, 1028]),(2758,[708, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c74 : Sol (es ++ triple (329, 404, 706)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5455,[329, 1026, 4100]),(2454,[404, 2050]),(1734,[706, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c75 : Sol (es ++ triple (330, 389, 720)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(330,[330]),(1415,[389, 1026]),(720,[720])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c76 : Sol (es ++ triple (330, 401, 708)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1358,[330, 1028]),(5527,[401, 1026, 4100]),(2758,[708, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c77 : Sol (es ++ triple (332, 387, 720)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1358,[332, 1026]),(387,[387]),(720,[720])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c78 : Sol (es ++ triple (332, 401, 706)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1358,[332, 1026]),(401,[401]),(706,[706])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  apply cons_all (P := fun t => Sol (es ++ triple t)) c0; apply cons_all (P := fun t => Sol (es ++ triple t)) c1; apply cons_all (P := fun t => Sol (es ++ triple t)) c2; apply cons_all (P := fun t => Sol (es ++ triple t)) c3; apply cons_all (P := fun t => Sol (es ++ triple t)) c4; apply cons_all (P := fun t => Sol (es ++ triple t)) c5; apply cons_all (P := fun t => Sol (es ++ triple t)) c6; apply cons_all (P := fun t => Sol (es ++ triple t)) c7; apply cons_all (P := fun t => Sol (es ++ triple t)) c8; apply cons_all (P := fun t => Sol (es ++ triple t)) c9; apply cons_all (P := fun t => Sol (es ++ triple t)) c10; apply cons_all (P := fun t => Sol (es ++ triple t)) c11; apply cons_all (P := fun t => Sol (es ++ triple t)) c12; apply cons_all (P := fun t => Sol (es ++ triple t)) c13; apply cons_all (P := fun t => Sol (es ++ triple t)) c14; apply cons_all (P := fun t => Sol (es ++ triple t)) c15; apply cons_all (P := fun t => Sol (es ++ triple t)) c16; apply cons_all (P := fun t => Sol (es ++ triple t)) c17; apply cons_all (P := fun t => Sol (es ++ triple t)) c18; apply cons_all (P := fun t => Sol (es ++ triple t)) c19; apply cons_all (P := fun t => Sol (es ++ triple t)) c20; apply cons_all (P := fun t => Sol (es ++ triple t)) c21; apply cons_all (P := fun t => Sol (es ++ triple t)) c22; apply cons_all (P := fun t => Sol (es ++ triple t)) c23; apply cons_all (P := fun t => Sol (es ++ triple t)) c24; apply cons_all (P := fun t => Sol (es ++ triple t)) c25; apply cons_all (P := fun t => Sol (es ++ triple t)) c26; apply cons_all (P := fun t => Sol (es ++ triple t)) c27; apply cons_all (P := fun t => Sol (es ++ triple t)) c28; apply cons_all (P := fun t => Sol (es ++ triple t)) c29; apply cons_all (P := fun t => Sol (es ++ triple t)) c30; apply cons_all (P := fun t => Sol (es ++ triple t)) c31; apply cons_all (P := fun t => Sol (es ++ triple t)) c32; apply cons_all (P := fun t => Sol (es ++ triple t)) c33; apply cons_all (P := fun t => Sol (es ++ triple t)) c34; apply cons_all (P := fun t => Sol (es ++ triple t)) c35; apply cons_all (P := fun t => Sol (es ++ triple t)) c36; apply cons_all (P := fun t => Sol (es ++ triple t)) c37; apply cons_all (P := fun t => Sol (es ++ triple t)) c38; apply cons_all (P := fun t => Sol (es ++ triple t)) c39; apply cons_all (P := fun t => Sol (es ++ triple t)) c40; apply cons_all (P := fun t => Sol (es ++ triple t)) c41; apply cons_all (P := fun t => Sol (es ++ triple t)) c42; apply cons_all (P := fun t => Sol (es ++ triple t)) c43; apply cons_all (P := fun t => Sol (es ++ triple t)) c44; apply cons_all (P := fun t => Sol (es ++ triple t)) c45; apply cons_all (P := fun t => Sol (es ++ triple t)) c46; apply cons_all (P := fun t => Sol (es ++ triple t)) c47; apply cons_all (P := fun t => Sol (es ++ triple t)) c48; apply cons_all (P := fun t => Sol (es ++ triple t)) c49; apply cons_all (P := fun t => Sol (es ++ triple t)) c50; apply cons_all (P := fun t => Sol (es ++ triple t)) c51; apply cons_all (P := fun t => Sol (es ++ triple t)) c52; apply cons_all (P := fun t => Sol (es ++ triple t)) c53; apply cons_all (P := fun t => Sol (es ++ triple t)) c54; apply cons_all (P := fun t => Sol (es ++ triple t)) c55; apply cons_all (P := fun t => Sol (es ++ triple t)) c56; apply cons_all (P := fun t => Sol (es ++ triple t)) c57; apply cons_all (P := fun t => Sol (es ++ triple t)) c58; apply cons_all (P := fun t => Sol (es ++ triple t)) c59; apply cons_all (P := fun t => Sol (es ++ triple t)) c60; apply cons_all (P := fun t => Sol (es ++ triple t)) c61; apply cons_all (P := fun t => Sol (es ++ triple t)) c62; apply cons_all (P := fun t => Sol (es ++ triple t)) c63; apply cons_all (P := fun t => Sol (es ++ triple t)) c64; apply cons_all (P := fun t => Sol (es ++ triple t)) c65; apply cons_all (P := fun t => Sol (es ++ triple t)) c66; apply cons_all (P := fun t => Sol (es ++ triple t)) c67; apply cons_all (P := fun t => Sol (es ++ triple t)) c68; apply cons_all (P := fun t => Sol (es ++ triple t)) c69; apply cons_all (P := fun t => Sol (es ++ triple t)) c70; apply cons_all (P := fun t => Sol (es ++ triple t)) c71; apply cons_all (P := fun t => Sol (es ++ triple t)) c72; apply cons_all (P := fun t => Sol (es ++ triple t)) c73; apply cons_all (P := fun t => Sol (es ++ triple t)) c74; apply cons_all (P := fun t => Sol (es ++ triple t)) c75; apply cons_all (P := fun t => Sol (es ++ triple t)) c76; apply cons_all (P := fun t => Sol (es ++ triple t)) c77; apply cons_all (P := fun t => Sol (es ++ triple t)) c78; simp
end EFLM31Three.Case2829P080
