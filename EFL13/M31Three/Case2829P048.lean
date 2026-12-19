module
public import EFL13.M31Three.Case2829
@[expose] public section
namespace EFLM31Three.Case2829P048
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case2829
def sources : List Nat := [169, 170, 172, 177, 178, 180, 184, 195, 197, 198, 201, 202, 204, 209, 210, 212]
def cases : List (Nat × Nat × Nat) := [(169, 198, 624), (169, 210, 612), (169, 212, 610), (169, 294, 912), (169, 306, 900), (169, 308, 898), (169, 390, 816), (169, 402, 804), (169, 404, 802), (170, 197, 624), (170, 209, 612), (170, 293, 912), (170, 305, 900), (170, 389, 816), (170, 401, 804), (172, 195, 624), (172, 209, 610), (172, 291, 912), (172, 305, 898), (172, 387, 816), (172, 401, 802), (177, 198, 616), (177, 202, 612), (177, 204, 610), (177, 294, 904), (177, 298, 900), (177, 300, 898), (177, 390, 808), (177, 394, 804), (177, 396, 802), (178, 197, 616), (178, 201, 612), (178, 293, 904), (178, 297, 900), (178, 389, 808), (178, 393, 804), (180, 195, 616), (180, 201, 610), (180, 291, 904), (180, 297, 898), (180, 387, 808), (180, 393, 802), (184, 195, 612), (184, 197, 610), (184, 291, 900), (184, 293, 898), (184, 387, 804), (184, 389, 802), (195, 332, 912), (195, 340, 904), (195, 344, 900), (195, 396, 848), (195, 404, 840), (195, 408, 836), (197, 330, 912), (197, 338, 904), (197, 344, 898), (197, 394, 848), (197, 402, 840), (197, 408, 834), (198, 329, 912), (198, 337, 904), (198, 393, 848), (198, 401, 840), (198, 1097, 1680), (198, 1105, 1672), (198, 1161, 1616), (198, 1169, 1608), (198, 2121, 2704), (198, 2129, 2696), (198, 2185, 2640), (198, 2193, 2632), (201, 326, 912), (201, 338, 900), (201, 340, 898), (201, 390, 848), (201, 402, 836), (201, 404, 834), (202, 325, 912), (202, 337, 900), (202, 389, 848), (202, 401, 836), (204, 323, 912), (204, 337, 898), (204, 387, 848), (204, 401, 834), (209, 326, 904), (209, 330, 900), (209, 332, 898), (209, 390, 840), (209, 394, 836), (209, 396, 834), (210, 325, 904), (210, 329, 900), (210, 389, 840), (210, 393, 836), (212, 323, 904), (212, 329, 898), (212, 387, 840), (212, 393, 834)]
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem c0 : Sol (es ++ triple (169, 198, 624)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5295,[169, 1026, 4100]),(198,[198]),(3702,[624, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c1 : Sol (es ++ triple (169, 210, 612)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5295,[169, 1026, 4100]),(1238,[210, 1028]),(2662,[612, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c2 : Sol (es ++ triple (169, 212, 610)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5295,[169, 1026, 4100]),(2262,[212, 2050]),(1638,[610, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c3 : Sol (es ++ triple (169, 294, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5295,[169, 1026, 4100]),(294,[294]),(3990,[912, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c4 : Sol (es ++ triple (169, 306, 900)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5295,[169, 1026, 4100]),(1334,[306, 1028]),(2950,[900, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c5 : Sol (es ++ triple (169, 308, 898)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5295,[169, 1026, 4100]),(2358,[308, 2050]),(1926,[898, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c6 : Sol (es ++ triple (169, 390, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5295,[169, 1026, 4100]),(390,[390]),(3894,[816, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c7 : Sol (es ++ triple (169, 402, 804)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5295,[169, 1026, 4100]),(1430,[402, 1028]),(2854,[804, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c8 : Sol (es ++ triple (169, 404, 802)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5295,[169, 1026, 4100]),(2454,[404, 2050]),(1830,[802, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c9 : Sol (es ++ triple (170, 197, 624)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(170,[170]),(1223,[197, 1026]),(624,[624])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c10 : Sol (es ++ triple (170, 209, 612)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1198,[170, 1028]),(5335,[209, 1026, 4100]),(2662,[612, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c11 : Sol (es ++ triple (170, 293, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(170,[170]),(1319,[293, 1026]),(912,[912])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c12 : Sol (es ++ triple (170, 305, 900)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1198,[170, 1028]),(5431,[305, 1026, 4100]),(2950,[900, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c13 : Sol (es ++ triple (170, 389, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(170,[170]),(1415,[389, 1026]),(816,[816])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c14 : Sol (es ++ triple (170, 401, 804)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1198,[170, 1028]),(5527,[401, 1026, 4100]),(2854,[804, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c15 : Sol (es ++ triple (172, 195, 624)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1198,[172, 1026]),(195,[195]),(624,[624])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c16 : Sol (es ++ triple (172, 209, 610)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1198,[172, 1026]),(209,[209]),(610,[610])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c17 : Sol (es ++ triple (172, 291, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1198,[172, 1026]),(291,[291]),(912,[912])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c18 : Sol (es ++ triple (172, 305, 898)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1198,[172, 1026]),(305,[305]),(898,[898])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c19 : Sol (es ++ triple (172, 387, 816)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1198,[172, 1026]),(387,[387]),(816,[816])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c20 : Sol (es ++ triple (172, 401, 802)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1198,[172, 1026]),(401,[401]),(802,[802])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c21 : Sol (es ++ triple (177, 198, 616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5303,[177, 1026, 4100]),(198,[198]),(3694,[616, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c22 : Sol (es ++ triple (177, 202, 612)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5303,[177, 1026, 4100]),(1230,[202, 1028]),(2662,[612, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c23 : Sol (es ++ triple (177, 204, 610)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5303,[177, 1026, 4100]),(2254,[204, 2050]),(1638,[610, 1028])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c24 : Sol (es ++ triple (177, 294, 904)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5303,[177, 1026, 4100]),(294,[294]),(3982,[904, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c25 : Sol (es ++ triple (177, 298, 900)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5303,[177, 1026, 4100]),(1326,[298, 1028]),(2950,[900, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c26 : Sol (es ++ triple (177, 300, 898)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5303,[177, 1026, 4100]),(2350,[300, 2050]),(1926,[898, 1028])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c27 : Sol (es ++ triple (177, 390, 808)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5303,[177, 1026, 4100]),(390,[390]),(3886,[808, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c28 : Sol (es ++ triple (177, 394, 804)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5303,[177, 1026, 4100]),(1422,[394, 1028]),(2854,[804, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c29 : Sol (es ++ triple (177, 396, 802)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5303,[177, 1026, 4100]),(2446,[396, 2050]),(1830,[802, 1028])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c30 : Sol (es ++ triple (178, 197, 616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(178,[178]),(1223,[197, 1026]),(616,[616])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c31 : Sol (es ++ triple (178, 201, 612)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1206,[178, 1028]),(5327,[201, 1026, 4100]),(2662,[612, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c32 : Sol (es ++ triple (178, 293, 904)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(178,[178]),(1319,[293, 1026]),(904,[904])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c33 : Sol (es ++ triple (178, 297, 900)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1206,[178, 1028]),(5423,[297, 1026, 4100]),(2950,[900, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c34 : Sol (es ++ triple (178, 389, 808)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(178,[178]),(1415,[389, 1026]),(808,[808])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c35 : Sol (es ++ triple (178, 393, 804)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1206,[178, 1028]),(5519,[393, 1026, 4100]),(2854,[804, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c36 : Sol (es ++ triple (180, 195, 616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1206,[180, 1026]),(195,[195]),(616,[616])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c37 : Sol (es ++ triple (180, 201, 610)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1206,[180, 1026]),(201,[201]),(610,[610])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c38 : Sol (es ++ triple (180, 291, 904)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1206,[180, 1026]),(291,[291]),(904,[904])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c39 : Sol (es ++ triple (180, 297, 898)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1206,[180, 1026]),(297,[297]),(898,[898])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c40 : Sol (es ++ triple (180, 387, 808)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1206,[180, 1026]),(387,[387]),(808,[808])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c41 : Sol (es ++ triple (180, 393, 802)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1206,[180, 1026]),(393,[393]),(802,[802])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c42 : Sol (es ++ triple (184, 195, 612)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5310,[184, 1026, 4100]),(1223,[195, 1028]),(2662,[612, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c43 : Sol (es ++ triple (184, 197, 610)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5310,[184, 1026, 4100]),(2247,[197, 2050]),(1638,[610, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c44 : Sol (es ++ triple (184, 291, 900)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5310,[184, 1026, 4100]),(1319,[291, 1028]),(2950,[900, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c45 : Sol (es ++ triple (184, 293, 898)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5310,[184, 1026, 4100]),(2343,[293, 2050]),(1926,[898, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c46 : Sol (es ++ triple (184, 387, 804)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5310,[184, 1026, 4100]),(1415,[387, 1028]),(2854,[804, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c47 : Sol (es ++ triple (184, 389, 802)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5310,[184, 1026, 4100]),(2439,[389, 2050]),(1830,[802, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c48 : Sol (es ++ triple (195, 332, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(195,[195]),(1358,[332, 1026]),(912,[912])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c49 : Sol (es ++ triple (195, 340, 904)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(195,[195]),(1366,[340, 1026]),(904,[904])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c50 : Sol (es ++ triple (195, 344, 900)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1223,[195, 1028]),(5470,[344, 1026, 4100]),(2950,[900, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c51 : Sol (es ++ triple (195, 396, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(195,[195]),(1422,[396, 1026]),(848,[848])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c52 : Sol (es ++ triple (195, 404, 840)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(195,[195]),(1430,[404, 1026]),(840,[840])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c53 : Sol (es ++ triple (195, 408, 836)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1223,[195, 1028]),(5534,[408, 1026, 4100]),(2886,[836, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c54 : Sol (es ++ triple (197, 330, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1223,[197, 1026]),(330,[330]),(912,[912])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c55 : Sol (es ++ triple (197, 338, 904)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1223,[197, 1026]),(338,[338]),(904,[904])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c56 : Sol (es ++ triple (197, 344, 898)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1223,[197, 1026]),(344,[344]),(898,[898])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c57 : Sol (es ++ triple (197, 394, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1223,[197, 1026]),(394,[394]),(848,[848])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c58 : Sol (es ++ triple (197, 402, 840)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1223,[197, 1026]),(402,[402]),(840,[840])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c59 : Sol (es ++ triple (197, 408, 834)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1223,[197, 1026]),(408,[408]),(834,[834])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c60 : Sol (es ++ triple (198, 329, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(198,[198]),(5455,[329, 1026, 4100]),(3990,[912, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c61 : Sol (es ++ triple (198, 337, 904)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(198,[198]),(5463,[337, 1026, 4100]),(3982,[904, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c62 : Sol (es ++ triple (198, 393, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(198,[198]),(5519,[393, 1026, 4100]),(3926,[848, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c63 : Sol (es ++ triple (198, 401, 840)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(198,[198]),(5527,[401, 1026, 4100]),(3918,[840, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c64 : Sol (es ++ triple (198, 1097, 1680)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(198,[198]),(1097,[1097]),(1680,[1680])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c65 : Sol (es ++ triple (198, 1105, 1672)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(198,[198]),(1105,[1105]),(1672,[1672])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c66 : Sol (es ++ triple (198, 1161, 1616)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(198,[198]),(1161,[1161]),(1616,[1616])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c67 : Sol (es ++ triple (198, 1169, 1608)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(198,[198]),(1169,[1169]),(1608,[1608])],[(0, 9), (1, 10), (2, 10), (1, 11), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c68 : Sol (es ++ triple (198, 2121, 2704)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(198,[198]),(2121,[2121]),(2704,[2704])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c69 : Sol (es ++ triple (198, 2129, 2696)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(198,[198]),(2129,[2129]),(2696,[2696])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c70 : Sol (es ++ triple (198, 2185, 2640)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(198,[198]),(2185,[2185]),(2640,[2640])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c71 : Sol (es ++ triple (198, 2193, 2632)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(198,[198]),(2193,[2193]),(2632,[2632])],[(0, 9), (1, 11), (1, 10), (2, 10), (2, 11), (10, 11), (1, 12), (2, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c72 : Sol (es ++ triple (201, 326, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5327,[201, 1026, 4100]),(326,[326]),(3990,[912, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c73 : Sol (es ++ triple (201, 338, 900)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5327,[201, 1026, 4100]),(1366,[338, 1028]),(2950,[900, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c74 : Sol (es ++ triple (201, 340, 898)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5327,[201, 1026, 4100]),(2390,[340, 2050]),(1926,[898, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c75 : Sol (es ++ triple (201, 390, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5327,[201, 1026, 4100]),(390,[390]),(3926,[848, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (3, 12), (1, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c76 : Sol (es ++ triple (201, 402, 836)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5327,[201, 1026, 4100]),(1430,[402, 1028]),(2886,[836, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c77 : Sol (es ++ triple (201, 404, 834)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5327,[201, 1026, 4100]),(2454,[404, 2050]),(1862,[834, 1028])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c78 : Sol (es ++ triple (202, 325, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(202,[202]),(1351,[325, 1026]),(912,[912])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c79 : Sol (es ++ triple (202, 337, 900)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1230,[202, 1028]),(5463,[337, 1026, 4100]),(2950,[900, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c80 : Sol (es ++ triple (202, 389, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(202,[202]),(1415,[389, 1026]),(848,[848])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c81 : Sol (es ++ triple (202, 401, 836)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1230,[202, 1028]),(5527,[401, 1026, 4100]),(2886,[836, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c82 : Sol (es ++ triple (204, 323, 912)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1230,[204, 1026]),(323,[323]),(912,[912])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c83 : Sol (es ++ triple (204, 337, 898)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1230,[204, 1026]),(337,[337]),(898,[898])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c84 : Sol (es ++ triple (204, 387, 848)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1230,[204, 1026]),(387,[387]),(848,[848])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c85 : Sol (es ++ triple (204, 401, 834)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1230,[204, 1026]),(401,[401]),(834,[834])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c86 : Sol (es ++ triple (209, 326, 904)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5335,[209, 1026, 4100]),(326,[326]),(3982,[904, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c87 : Sol (es ++ triple (209, 330, 900)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5335,[209, 1026, 4100]),(1358,[330, 1028]),(2950,[900, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c88 : Sol (es ++ triple (209, 332, 898)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5335,[209, 1026, 4100]),(2382,[332, 2050]),(1926,[898, 1028])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c89 : Sol (es ++ triple (209, 390, 840)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5335,[209, 1026, 4100]),(390,[390]),(3918,[840, 1028, 2050])],[(0, 9), (2, 11), (10, 11), (4, 12), (1, 12), (3, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c90 : Sol (es ++ triple (209, 394, 836)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5335,[209, 1026, 4100]),(1422,[394, 1028]),(2886,[836, 2050])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c91 : Sol (es ++ triple (209, 396, 834)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(5335,[209, 1026, 4100]),(2446,[396, 2050]),(1862,[834, 1028])],[(0, 9), (2, 11), (4, 12), (1, 12), (3, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c92 : Sol (es ++ triple (210, 325, 904)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(210,[210]),(1351,[325, 1026]),(904,[904])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c93 : Sol (es ++ triple (210, 329, 900)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1238,[210, 1028]),(5455,[329, 1026, 4100]),(2950,[900, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c94 : Sol (es ++ triple (210, 389, 840)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(210,[210]),(1415,[389, 1026]),(840,[840])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c95 : Sol (es ++ triple (210, 393, 836)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1238,[210, 1028]),(5519,[393, 1026, 4100]),(2886,[836, 2050])],[(0, 9), (2, 11), (3, 12), (1, 12), (4, 12), (10, 12), (10, 11), (11, 12)]⟩ (by decide +kernel)
theorem c96 : Sol (es ++ triple (212, 323, 904)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1238,[212, 1026]),(323,[323]),(904,[904])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c97 : Sol (es ++ triple (212, 329, 898)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1238,[212, 1026]),(329,[329]),(898,[898])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c98 : Sol (es ++ triple (212, 387, 840)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1238,[212, 1026]),(387,[387]),(840,[840])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem c99 : Sol (es ++ triple (212, 393, 834)) := fun _ g sk few =>
  Plan.sound g sk few ⟨[(1238,[212, 1026]),(393,[393]),(834,[834])],[(0, 9), (2, 10), (2, 11), (1, 11), (10, 11), (2, 12), (1, 12), (3, 12), (4, 12), (10, 12), (11, 12)]⟩ (by decide +kernel)
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  apply cons_all (P := fun t => Sol (es ++ triple t)) c0; apply cons_all (P := fun t => Sol (es ++ triple t)) c1; apply cons_all (P := fun t => Sol (es ++ triple t)) c2; apply cons_all (P := fun t => Sol (es ++ triple t)) c3; apply cons_all (P := fun t => Sol (es ++ triple t)) c4; apply cons_all (P := fun t => Sol (es ++ triple t)) c5; apply cons_all (P := fun t => Sol (es ++ triple t)) c6; apply cons_all (P := fun t => Sol (es ++ triple t)) c7; apply cons_all (P := fun t => Sol (es ++ triple t)) c8; apply cons_all (P := fun t => Sol (es ++ triple t)) c9; apply cons_all (P := fun t => Sol (es ++ triple t)) c10; apply cons_all (P := fun t => Sol (es ++ triple t)) c11; apply cons_all (P := fun t => Sol (es ++ triple t)) c12; apply cons_all (P := fun t => Sol (es ++ triple t)) c13; apply cons_all (P := fun t => Sol (es ++ triple t)) c14; apply cons_all (P := fun t => Sol (es ++ triple t)) c15; apply cons_all (P := fun t => Sol (es ++ triple t)) c16; apply cons_all (P := fun t => Sol (es ++ triple t)) c17; apply cons_all (P := fun t => Sol (es ++ triple t)) c18; apply cons_all (P := fun t => Sol (es ++ triple t)) c19; apply cons_all (P := fun t => Sol (es ++ triple t)) c20; apply cons_all (P := fun t => Sol (es ++ triple t)) c21; apply cons_all (P := fun t => Sol (es ++ triple t)) c22; apply cons_all (P := fun t => Sol (es ++ triple t)) c23; apply cons_all (P := fun t => Sol (es ++ triple t)) c24; apply cons_all (P := fun t => Sol (es ++ triple t)) c25; apply cons_all (P := fun t => Sol (es ++ triple t)) c26; apply cons_all (P := fun t => Sol (es ++ triple t)) c27; apply cons_all (P := fun t => Sol (es ++ triple t)) c28; apply cons_all (P := fun t => Sol (es ++ triple t)) c29; apply cons_all (P := fun t => Sol (es ++ triple t)) c30; apply cons_all (P := fun t => Sol (es ++ triple t)) c31; apply cons_all (P := fun t => Sol (es ++ triple t)) c32; apply cons_all (P := fun t => Sol (es ++ triple t)) c33; apply cons_all (P := fun t => Sol (es ++ triple t)) c34; apply cons_all (P := fun t => Sol (es ++ triple t)) c35; apply cons_all (P := fun t => Sol (es ++ triple t)) c36; apply cons_all (P := fun t => Sol (es ++ triple t)) c37; apply cons_all (P := fun t => Sol (es ++ triple t)) c38; apply cons_all (P := fun t => Sol (es ++ triple t)) c39; apply cons_all (P := fun t => Sol (es ++ triple t)) c40; apply cons_all (P := fun t => Sol (es ++ triple t)) c41; apply cons_all (P := fun t => Sol (es ++ triple t)) c42; apply cons_all (P := fun t => Sol (es ++ triple t)) c43; apply cons_all (P := fun t => Sol (es ++ triple t)) c44; apply cons_all (P := fun t => Sol (es ++ triple t)) c45; apply cons_all (P := fun t => Sol (es ++ triple t)) c46; apply cons_all (P := fun t => Sol (es ++ triple t)) c47; apply cons_all (P := fun t => Sol (es ++ triple t)) c48; apply cons_all (P := fun t => Sol (es ++ triple t)) c49; apply cons_all (P := fun t => Sol (es ++ triple t)) c50; apply cons_all (P := fun t => Sol (es ++ triple t)) c51; apply cons_all (P := fun t => Sol (es ++ triple t)) c52; apply cons_all (P := fun t => Sol (es ++ triple t)) c53; apply cons_all (P := fun t => Sol (es ++ triple t)) c54; apply cons_all (P := fun t => Sol (es ++ triple t)) c55; apply cons_all (P := fun t => Sol (es ++ triple t)) c56; apply cons_all (P := fun t => Sol (es ++ triple t)) c57; apply cons_all (P := fun t => Sol (es ++ triple t)) c58; apply cons_all (P := fun t => Sol (es ++ triple t)) c59; apply cons_all (P := fun t => Sol (es ++ triple t)) c60; apply cons_all (P := fun t => Sol (es ++ triple t)) c61; apply cons_all (P := fun t => Sol (es ++ triple t)) c62; apply cons_all (P := fun t => Sol (es ++ triple t)) c63; apply cons_all (P := fun t => Sol (es ++ triple t)) c64; apply cons_all (P := fun t => Sol (es ++ triple t)) c65; apply cons_all (P := fun t => Sol (es ++ triple t)) c66; apply cons_all (P := fun t => Sol (es ++ triple t)) c67; apply cons_all (P := fun t => Sol (es ++ triple t)) c68; apply cons_all (P := fun t => Sol (es ++ triple t)) c69; apply cons_all (P := fun t => Sol (es ++ triple t)) c70; apply cons_all (P := fun t => Sol (es ++ triple t)) c71; apply cons_all (P := fun t => Sol (es ++ triple t)) c72; apply cons_all (P := fun t => Sol (es ++ triple t)) c73; apply cons_all (P := fun t => Sol (es ++ triple t)) c74; apply cons_all (P := fun t => Sol (es ++ triple t)) c75; apply cons_all (P := fun t => Sol (es ++ triple t)) c76; apply cons_all (P := fun t => Sol (es ++ triple t)) c77; apply cons_all (P := fun t => Sol (es ++ triple t)) c78; apply cons_all (P := fun t => Sol (es ++ triple t)) c79; apply cons_all (P := fun t => Sol (es ++ triple t)) c80; apply cons_all (P := fun t => Sol (es ++ triple t)) c81; apply cons_all (P := fun t => Sol (es ++ triple t)) c82; apply cons_all (P := fun t => Sol (es ++ triple t)) c83; apply cons_all (P := fun t => Sol (es ++ triple t)) c84; apply cons_all (P := fun t => Sol (es ++ triple t)) c85; apply cons_all (P := fun t => Sol (es ++ triple t)) c86; apply cons_all (P := fun t => Sol (es ++ triple t)) c87; apply cons_all (P := fun t => Sol (es ++ triple t)) c88; apply cons_all (P := fun t => Sol (es ++ triple t)) c89; apply cons_all (P := fun t => Sol (es ++ triple t)) c90; apply cons_all (P := fun t => Sol (es ++ triple t)) c91; apply cons_all (P := fun t => Sol (es ++ triple t)) c92; apply cons_all (P := fun t => Sol (es ++ triple t)) c93; apply cons_all (P := fun t => Sol (es ++ triple t)) c94; apply cons_all (P := fun t => Sol (es ++ triple t)) c95; apply cons_all (P := fun t => Sol (es ++ triple t)) c96; apply cons_all (P := fun t => Sol (es ++ triple t)) c97; apply cons_all (P := fun t => Sol (es ++ triple t)) c98; apply cons_all (P := fun t => Sol (es ++ triple t)) c99; simp
end EFLM31Three.Case2829P048
