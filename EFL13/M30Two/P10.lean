module
public import EFL13.M30Two.Reserve
public import EFL13.M30Two.Transport
@[expose] public section
namespace EFLM30Two.P10
open EFLM30Two.Reserve EFL13Geometry EFL13Completion EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def k0 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 30, 226]
private def plan0 : Plan := ⟨226,30,[30],[(0,7),(1,8),(2,8),(1,9),(0,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c0 : EFLM30Two.Reserve.Sol k0 := by
  intro Q g sk few; exact Plan.sound g sk few plan0 (by decide +kernel)
def k1 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 46, 210]
private def plan1 : Plan := ⟨210,46,[46],[(0,7),(1,8),(2,8),(1,9),(0,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c1 : EFLM30Two.Reserve.Sol k1 := by
  intro Q g sk few; exact Plan.sound g sk few plan1 (by decide +kernel)
def k2 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 78, 178]
private def plan2 : Plan := ⟨178,78,[78],[(0,7),(1,8),(2,8),(1,9),(0,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c2 : EFLM30Two.Reserve.Sol k2 := by
  intro Q g sk few; exact Plan.sound g sk few plan2 (by decide +kernel)
def k3 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 142, 114]
private def plan3 : Plan := ⟨114,142,[142],[(0,7),(1,8),(2,8),(1,9),(0,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c3 : EFLM30Two.Reserve.Sol k3 := by
  intro Q g sk few; exact Plan.sound g sk few plan3 (by decide +kernel)
def k4 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 54, 202]
private def plan4 : Plan := ⟨202,54,[54],[(0,7),(1,8),(2,8),(1,9),(0,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c4 : EFLM30Two.Reserve.Sol k4 := by
  intro Q g sk few; exact Plan.sound g sk few plan4 (by decide +kernel)
def k5 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 86, 170]
private def plan5 : Plan := ⟨170,86,[86],[(0,7),(1,8),(2,8),(1,9),(0,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c5 : EFLM30Two.Reserve.Sol k5 := by
  intro Q g sk few; exact Plan.sound g sk few plan5 (by decide +kernel)
def k6 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 150, 106]
private def plan6 : Plan := ⟨106,150,[150],[(0,7),(1,8),(2,8),(1,9),(0,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c6 : EFLM30Two.Reserve.Sol k6 := by
  intro Q g sk few; exact Plan.sound g sk few plan6 (by decide +kernel)
def k7 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 102, 154]
private def plan7 : Plan := ⟨154,102,[102],[(0,7),(1,8),(2,8),(1,9),(0,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c7 : EFLM30Two.Reserve.Sol k7 := by
  intro Q g sk few; exact Plan.sound g sk few plan7 (by decide +kernel)
def k8 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 166, 90]
private def plan8 : Plan := ⟨90,166,[166],[(0,7),(1,8),(2,8),(1,9),(0,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c8 : EFLM30Two.Reserve.Sol k8 := by
  intro Q g sk few; exact Plan.sound g sk few plan8 (by decide +kernel)
def k9 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 198, 58]
private def plan9 : Plan := ⟨58,198,[198],[(0,7),(1,8),(2,8),(1,9),(0,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c9 : EFLM30Two.Reserve.Sol k9 := by
  intro Q g sk few; exact Plan.sound g sk few plan9 (by decide +kernel)
def k10 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 1052, 1248]
private def plan10 : Plan := ⟨1248,1565,[1052, 513],[(0,7),(1,8),(2,8),(3,9),(1,9),(4,9),(5,9),(6,9)]⟩
theorem c10 : EFLM30Two.Reserve.Sol k10 := by
  intro Q g sk few; exact Plan.sound g sk few plan10 (by decide +kernel)
def k11 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 2076, 2272]
private def plan11 : Plan := ⟨2272,2589,[2076, 513],[(0,7),(1,8),(2,8),(3,9),(1,9),(4,9),(5,9),(6,9)]⟩
theorem c11 : EFLM30Two.Reserve.Sol k11 := by
  intro Q g sk few; exact Plan.sound g sk few plan11 (by decide +kernel)
def k12 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 4124, 4320]
private def plan12 : Plan := ⟨4320,4637,[4124, 513],[(0,7),(1,8),(2,8),(3,9),(1,9),(4,9),(5,9),(6,9)]⟩
theorem c12 : EFLM30Two.Reserve.Sol k12 := by
  intro Q g sk few; exact Plan.sound g sk few plan12 (by decide +kernel)
def k13 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 1068, 1232]
private def plan13 : Plan := ⟨1232,1581,[1068, 513],[(0,7),(1,8),(2,8),(3,9),(1,9),(4,9),(5,9),(6,9)]⟩
theorem c13 : EFLM30Two.Reserve.Sol k13 := by
  intro Q g sk few; exact Plan.sound g sk few plan13 (by decide +kernel)
def k14 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 2092, 2256]
private def plan14 : Plan := ⟨2256,2605,[2092, 513],[(0,7),(1,8),(2,8),(3,9),(1,9),(4,9),(5,9),(6,9)]⟩
theorem c14 : EFLM30Two.Reserve.Sol k14 := by
  intro Q g sk few; exact Plan.sound g sk few plan14 (by decide +kernel)
def k15 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 4140, 4304]
private def plan15 : Plan := ⟨4304,4653,[4140, 513],[(0,7),(1,8),(2,8),(3,9),(1,9),(4,9),(5,9),(6,9)]⟩
theorem c15 : EFLM30Two.Reserve.Sol k15 := by
  intro Q g sk few; exact Plan.sound g sk few plan15 (by decide +kernel)
def k16 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 1100, 1200]
private def plan16 : Plan := ⟨1200,1613,[1100, 513],[(0,7),(1,8),(2,8),(3,9),(1,9),(4,9),(5,9),(6,9)]⟩
theorem c16 : EFLM30Two.Reserve.Sol k16 := by
  intro Q g sk few; exact Plan.sound g sk few plan16 (by decide +kernel)
def k17 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 2124, 2224]
private def plan17 : Plan := ⟨2224,2637,[2124, 513],[(0,7),(1,8),(2,8),(3,9),(1,9),(4,9),(5,9),(6,9)]⟩
theorem c17 : EFLM30Two.Reserve.Sol k17 := by
  intro Q g sk few; exact Plan.sound g sk few plan17 (by decide +kernel)
def k18 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 4172, 4272]
private def plan18 : Plan := ⟨4272,4685,[4172, 513],[(0,7),(1,8),(2,8),(3,9),(1,9),(4,9),(5,9),(6,9)]⟩
theorem c18 : EFLM30Two.Reserve.Sol k18 := by
  intro Q g sk few; exact Plan.sound g sk few plan18 (by decide +kernel)
def k19 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 1164, 1136]
private def plan19 : Plan := ⟨1136,1677,[1164, 513],[(0,7),(1,8),(2,8),(3,9),(1,9),(4,9),(5,9),(6,9)]⟩
theorem c19 : EFLM30Two.Reserve.Sol k19 := by
  intro Q g sk few; exact Plan.sound g sk few plan19 (by decide +kernel)
def k20 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 2188, 2160]
private def plan20 : Plan := ⟨2160,2701,[2188, 513],[(0,7),(1,8),(2,8),(3,9),(1,9),(4,9),(5,9),(6,9)]⟩
theorem c20 : EFLM30Two.Reserve.Sol k20 := by
  intro Q g sk few; exact Plan.sound g sk few plan20 (by decide +kernel)
def k21 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 4236, 4208]
private def plan21 : Plan := ⟨4208,4749,[4236, 513],[(0,7),(1,8),(2,8),(3,9),(1,9),(4,9),(5,9),(6,9)]⟩
theorem c21 : EFLM30Two.Reserve.Sol k21 := by
  intro Q g sk few; exact Plan.sound g sk few plan21 (by decide +kernel)
def k22 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 1076, 1224]
private def plan22 : Plan := ⟨1224,1589,[1076, 513],[(0,7),(1,8),(2,8),(4,9),(1,9),(3,9),(5,9),(6,9)]⟩
theorem c22 : EFLM30Two.Reserve.Sol k22 := by
  intro Q g sk few; exact Plan.sound g sk few plan22 (by decide +kernel)
def k23 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 2100, 2248]
private def plan23 : Plan := ⟨2248,2613,[2100, 513],[(0,7),(1,8),(2,8),(4,9),(1,9),(3,9),(5,9),(6,9)]⟩
theorem c23 : EFLM30Two.Reserve.Sol k23 := by
  intro Q g sk few; exact Plan.sound g sk few plan23 (by decide +kernel)
def k24 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 4148, 4296]
private def plan24 : Plan := ⟨4296,4661,[4148, 513],[(0,7),(1,8),(2,8),(4,9),(1,9),(3,9),(5,9),(6,9)]⟩
theorem c24 : EFLM30Two.Reserve.Sol k24 := by
  intro Q g sk few; exact Plan.sound g sk few plan24 (by decide +kernel)
def k25 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 1108, 1192]
private def plan25 : Plan := ⟨1192,1621,[1108, 513],[(0,7),(1,8),(2,8),(4,9),(1,9),(3,9),(5,9),(6,9)]⟩
theorem c25 : EFLM30Two.Reserve.Sol k25 := by
  intro Q g sk few; exact Plan.sound g sk few plan25 (by decide +kernel)
def k26 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 2132, 2216]
private def plan26 : Plan := ⟨2216,2645,[2132, 513],[(0,7),(1,8),(2,8),(4,9),(1,9),(3,9),(5,9),(6,9)]⟩
theorem c26 : EFLM30Two.Reserve.Sol k26 := by
  intro Q g sk few; exact Plan.sound g sk few plan26 (by decide +kernel)
def k27 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 4180, 4264]
private def plan27 : Plan := ⟨4264,4693,[4180, 513],[(0,7),(1,8),(2,8),(4,9),(1,9),(3,9),(5,9),(6,9)]⟩
theorem c27 : EFLM30Two.Reserve.Sol k27 := by
  intro Q g sk few; exact Plan.sound g sk few plan27 (by decide +kernel)
def k28 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 1172, 1128]
private def plan28 : Plan := ⟨1128,1685,[1172, 513],[(0,7),(1,8),(2,8),(4,9),(1,9),(3,9),(5,9),(6,9)]⟩
theorem c28 : EFLM30Two.Reserve.Sol k28 := by
  intro Q g sk few; exact Plan.sound g sk few plan28 (by decide +kernel)
def k29 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 2196, 2152]
private def plan29 : Plan := ⟨2152,2709,[2196, 513],[(0,7),(1,8),(2,8),(4,9),(1,9),(3,9),(5,9),(6,9)]⟩
theorem c29 : EFLM30Two.Reserve.Sol k29 := by
  intro Q g sk few; exact Plan.sound g sk few plan29 (by decide +kernel)
def k30 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 4244, 4200]
private def plan30 : Plan := ⟨4200,4757,[4244, 513],[(0,7),(1,8),(2,8),(4,9),(1,9),(3,9),(5,9),(6,9)]⟩
theorem c30 : EFLM30Two.Reserve.Sol k30 := by
  intro Q g sk few; exact Plan.sound g sk few plan30 (by decide +kernel)
def k31 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 1124, 1176]
private def plan31 : Plan := ⟨1176,1637,[1124, 513],[(0,7),(1,8),(2,8),(5,9),(1,9),(3,9),(4,9),(6,9)]⟩
theorem c31 : EFLM30Two.Reserve.Sol k31 := by
  intro Q g sk few; exact Plan.sound g sk few plan31 (by decide +kernel)
def k32 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 2148, 2200]
private def plan32 : Plan := ⟨2200,2661,[2148, 513],[(0,7),(1,8),(2,8),(5,9),(1,9),(3,9),(4,9),(6,9)]⟩
theorem c32 : EFLM30Two.Reserve.Sol k32 := by
  intro Q g sk few; exact Plan.sound g sk few plan32 (by decide +kernel)
def k33 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 4196, 4248]
private def plan33 : Plan := ⟨4248,4709,[4196, 513],[(0,7),(1,8),(2,8),(5,9),(1,9),(3,9),(4,9),(6,9)]⟩
theorem c33 : EFLM30Two.Reserve.Sol k33 := by
  intro Q g sk few; exact Plan.sound g sk few plan33 (by decide +kernel)
def k34 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 1188, 1112]
private def plan34 : Plan := ⟨1112,1701,[1188, 513],[(0,7),(1,8),(2,8),(5,9),(1,9),(3,9),(4,9),(6,9)]⟩
theorem c34 : EFLM30Two.Reserve.Sol k34 := by
  intro Q g sk few; exact Plan.sound g sk few plan34 (by decide +kernel)
def k35 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 2212, 2136]
private def plan35 : Plan := ⟨2136,2725,[2212, 513],[(0,7),(1,8),(2,8),(5,9),(1,9),(3,9),(4,9),(6,9)]⟩
theorem c35 : EFLM30Two.Reserve.Sol k35 := by
  intro Q g sk few; exact Plan.sound g sk few plan35 (by decide +kernel)
def k36 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 4260, 4184]
private def plan36 : Plan := ⟨4184,4773,[4260, 513],[(0,7),(1,8),(2,8),(5,9),(1,9),(3,9),(4,9),(6,9)]⟩
theorem c36 : EFLM30Two.Reserve.Sol k36 := by
  intro Q g sk few; exact Plan.sound g sk few plan36 (by decide +kernel)
def k37 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 1220, 1080]
private def plan37 : Plan := ⟨1080,1733,[1220, 513],[(0,7),(1,8),(2,8),(6,9),(1,9),(3,9),(4,9),(5,9)]⟩
theorem c37 : EFLM30Two.Reserve.Sol k37 := by
  intro Q g sk few; exact Plan.sound g sk few plan37 (by decide +kernel)
def k38 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 2244, 2104]
private def plan38 : Plan := ⟨2104,2757,[2244, 513],[(0,7),(1,8),(2,8),(6,9),(1,9),(3,9),(4,9),(5,9)]⟩
theorem c38 : EFLM30Two.Reserve.Sol k38 := by
  intro Q g sk few; exact Plan.sound g sk few plan38 (by decide +kernel)
def k39 : List Nat := [129, 258, 260, 513, 514, 520, 528, 544, 576, 4292, 4152]
private def plan39 : Plan := ⟨4152,4805,[4292, 513],[(0,7),(1,8),(2,8),(6,9),(1,9),(3,9),(4,9),(5,9)]⟩
theorem c39 : EFLM30Two.Reserve.Sol k39 := by
  intro Q g sk few; exact Plan.sound g sk few plan39 (by decide +kernel)
def models : List (List Nat) := [k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12,k13,k14,k15,k16,k17,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27,k28,k29,k30,k31,k32,k33,k34,k35,k36,k37,k38,k39]
theorem all_models : ∀ k ∈ models, EFLM30Two.Reserve.Sol k := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,True.intro⟩
end EFLM30Two.P10
