module
public import EFL13.M30Two.Reserve
public import EFL13.M30Two.Transport
@[expose] public section
namespace EFLM30Two.P15
open EFLM30Two.Reserve EFL13Geometry EFL13Completion EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def k0 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 29, 417]
private def plan0 : Plan := ⟨417,29,[29],[(0,6),(1,7),(2,8),(0,9),(1,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c0 : EFLM30Two.Reserve.Sol k0 := by
  intro Q g sk few; exact Plan.sound g sk few plan0 (by decide +kernel)
def k1 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 45, 401]
private def plan1 : Plan := ⟨401,45,[45],[(0,6),(1,7),(2,8),(0,9),(1,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c1 : EFLM30Two.Reserve.Sol k1 := by
  intro Q g sk few; exact Plan.sound g sk few plan1 (by decide +kernel)
def k2 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 141, 305]
private def plan2 : Plan := ⟨305,141,[141],[(0,6),(1,7),(2,8),(0,9),(1,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c2 : EFLM30Two.Reserve.Sol k2 := by
  intro Q g sk few; exact Plan.sound g sk few plan2 (by decide +kernel)
def k3 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 53, 393]
private def plan3 : Plan := ⟨393,53,[53],[(0,6),(1,7),(2,8),(0,9),(1,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c3 : EFLM30Two.Reserve.Sol k3 := by
  intro Q g sk few; exact Plan.sound g sk few plan3 (by decide +kernel)
def k4 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 149, 297]
private def plan4 : Plan := ⟨297,149,[149],[(0,6),(1,7),(2,8),(0,9),(1,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c4 : EFLM30Two.Reserve.Sol k4 := by
  intro Q g sk few; exact Plan.sound g sk few plan4 (by decide +kernel)
def k5 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 165, 281]
private def plan5 : Plan := ⟨281,165,[165],[(0,6),(1,7),(2,8),(0,9),(1,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c5 : EFLM30Two.Reserve.Sol k5 := by
  intro Q g sk few; exact Plan.sound g sk few plan5 (by decide +kernel)
def k6 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 92, 480]
private def plan6 : Plan := ⟨480,92,[92],[(0,6),(1,7),(2,8),(6,9),(0,9),(1,9),(3,9),(4,9),(5,9)]⟩
theorem c6 : EFLM30Two.Reserve.Sol k6 := by
  intro Q g sk few; exact Plan.sound g sk few plan6 (by decide +kernel)
def k7 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 1052, 1440]
private def plan7 : Plan := ⟨1440,1565,[1052, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(4,9),(5,9),(6,9)]⟩
theorem c7 : EFLM30Two.Reserve.Sol k7 := by
  intro Q g sk few; exact Plan.sound g sk few plan7 (by decide +kernel)
def k8 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 2076, 2464]
private def plan8 : Plan := ⟨2464,2589,[2076, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(4,9),(5,9),(6,9)]⟩
theorem c8 : EFLM30Two.Reserve.Sol k8 := by
  intro Q g sk few; exact Plan.sound g sk few plan8 (by decide +kernel)
def k9 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 4124, 4512]
private def plan9 : Plan := ⟨4512,4637,[4124, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(4,9),(5,9),(6,9)]⟩
theorem c9 : EFLM30Two.Reserve.Sol k9 := by
  intro Q g sk few; exact Plan.sound g sk few plan9 (by decide +kernel)
def k10 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 108, 464]
private def plan10 : Plan := ⟨464,108,[108],[(0,6),(1,7),(2,8),(6,9),(0,9),(1,9),(3,9),(4,9),(5,9)]⟩
theorem c10 : EFLM30Two.Reserve.Sol k10 := by
  intro Q g sk few; exact Plan.sound g sk few plan10 (by decide +kernel)
def k11 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 1068, 1424]
private def plan11 : Plan := ⟨1424,1581,[1068, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(4,9),(5,9),(6,9)]⟩
theorem c11 : EFLM30Two.Reserve.Sol k11 := by
  intro Q g sk few; exact Plan.sound g sk few plan11 (by decide +kernel)
def k12 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 2092, 2448]
private def plan12 : Plan := ⟨2448,2605,[2092, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(4,9),(5,9),(6,9)]⟩
theorem c12 : EFLM30Two.Reserve.Sol k12 := by
  intro Q g sk few; exact Plan.sound g sk few plan12 (by decide +kernel)
def k13 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 4140, 4496]
private def plan13 : Plan := ⟨4496,4653,[4140, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(4,9),(5,9),(6,9)]⟩
theorem c13 : EFLM30Two.Reserve.Sol k13 := by
  intro Q g sk few; exact Plan.sound g sk few plan13 (by decide +kernel)
def k14 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 204, 368]
private def plan14 : Plan := ⟨368,204,[204],[(0,6),(1,7),(2,8),(6,9),(0,9),(1,9),(3,9),(4,9),(5,9)]⟩
theorem c14 : EFLM30Two.Reserve.Sol k14 := by
  intro Q g sk few; exact Plan.sound g sk few plan14 (by decide +kernel)
def k15 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 1164, 1328]
private def plan15 : Plan := ⟨1328,1677,[1164, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(4,9),(5,9),(6,9)]⟩
theorem c15 : EFLM30Two.Reserve.Sol k15 := by
  intro Q g sk few; exact Plan.sound g sk few plan15 (by decide +kernel)
def k16 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 2188, 2352]
private def plan16 : Plan := ⟨2352,2701,[2188, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(4,9),(5,9),(6,9)]⟩
theorem c16 : EFLM30Two.Reserve.Sol k16 := by
  intro Q g sk few; exact Plan.sound g sk few plan16 (by decide +kernel)
def k17 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 4236, 4400]
private def plan17 : Plan := ⟨4400,4749,[4236, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(4,9),(5,9),(6,9)]⟩
theorem c17 : EFLM30Two.Reserve.Sol k17 := by
  intro Q g sk few; exact Plan.sound g sk few plan17 (by decide +kernel)
def k18 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 116, 456]
private def plan18 : Plan := ⟨456,116,[116],[(0,6),(1,7),(2,8),(6,9),(0,9),(1,9),(3,9),(4,9),(5,9)]⟩
theorem c18 : EFLM30Two.Reserve.Sol k18 := by
  intro Q g sk few; exact Plan.sound g sk few plan18 (by decide +kernel)
def k19 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 1076, 1416]
private def plan19 : Plan := ⟨1416,1589,[1076, 513],[(0,6),(1,7),(2,8),(4,9),(1,9),(3,9),(5,9),(6,9)]⟩
theorem c19 : EFLM30Two.Reserve.Sol k19 := by
  intro Q g sk few; exact Plan.sound g sk few plan19 (by decide +kernel)
def k20 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 2100, 2440]
private def plan20 : Plan := ⟨2440,2613,[2100, 513],[(0,6),(1,7),(2,8),(4,9),(1,9),(3,9),(5,9),(6,9)]⟩
theorem c20 : EFLM30Two.Reserve.Sol k20 := by
  intro Q g sk few; exact Plan.sound g sk few plan20 (by decide +kernel)
def k21 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 4148, 4488]
private def plan21 : Plan := ⟨4488,4661,[4148, 513],[(0,6),(1,7),(2,8),(4,9),(1,9),(3,9),(5,9),(6,9)]⟩
theorem c21 : EFLM30Two.Reserve.Sol k21 := by
  intro Q g sk few; exact Plan.sound g sk few plan21 (by decide +kernel)
def k22 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 212, 360]
private def plan22 : Plan := ⟨360,212,[212],[(0,6),(1,7),(2,8),(6,9),(0,9),(1,9),(3,9),(4,9),(5,9)]⟩
theorem c22 : EFLM30Two.Reserve.Sol k22 := by
  intro Q g sk few; exact Plan.sound g sk few plan22 (by decide +kernel)
def k23 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 1172, 1320]
private def plan23 : Plan := ⟨1320,1685,[1172, 513],[(0,6),(1,7),(2,8),(4,9),(1,9),(3,9),(5,9),(6,9)]⟩
theorem c23 : EFLM30Two.Reserve.Sol k23 := by
  intro Q g sk few; exact Plan.sound g sk few plan23 (by decide +kernel)
def k24 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 2196, 2344]
private def plan24 : Plan := ⟨2344,2709,[2196, 513],[(0,6),(1,7),(2,8),(4,9),(1,9),(3,9),(5,9),(6,9)]⟩
theorem c24 : EFLM30Two.Reserve.Sol k24 := by
  intro Q g sk few; exact Plan.sound g sk few plan24 (by decide +kernel)
def k25 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 4244, 4392]
private def plan25 : Plan := ⟨4392,4757,[4244, 513],[(0,6),(1,7),(2,8),(4,9),(1,9),(3,9),(5,9),(6,9)]⟩
theorem c25 : EFLM30Two.Reserve.Sol k25 := by
  intro Q g sk few; exact Plan.sound g sk few plan25 (by decide +kernel)
def k26 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 228, 344]
private def plan26 : Plan := ⟨344,228,[228],[(0,6),(1,7),(2,8),(6,9),(0,9),(1,9),(3,9),(4,9),(5,9)]⟩
theorem c26 : EFLM30Two.Reserve.Sol k26 := by
  intro Q g sk few; exact Plan.sound g sk few plan26 (by decide +kernel)
def k27 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 1188, 1304]
private def plan27 : Plan := ⟨1304,1701,[1188, 513],[(0,6),(1,7),(2,8),(5,9),(1,9),(3,9),(4,9),(6,9)]⟩
theorem c27 : EFLM30Two.Reserve.Sol k27 := by
  intro Q g sk few; exact Plan.sound g sk few plan27 (by decide +kernel)
def k28 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 2212, 2328]
private def plan28 : Plan := ⟨2328,2725,[2212, 513],[(0,6),(1,7),(2,8),(5,9),(1,9),(3,9),(4,9),(6,9)]⟩
theorem c28 : EFLM30Two.Reserve.Sol k28 := by
  intro Q g sk few; exact Plan.sound g sk few plan28 (by decide +kernel)
def k29 : List Nat := [65, 130, 260, 513, 514, 520, 528, 544, 576, 4260, 4376]
private def plan29 : Plan := ⟨4376,4773,[4260, 513],[(0,6),(1,7),(2,8),(5,9),(1,9),(3,9),(4,9),(6,9)]⟩
theorem c29 : EFLM30Two.Reserve.Sol k29 := by
  intro Q g sk few; exact Plan.sound g sk few plan29 (by decide +kernel)
def models : List (List Nat) := [k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12,k13,k14,k15,k16,k17,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27,k28,k29]
theorem all_models : ∀ k ∈ models, EFLM30Two.Reserve.Sol k := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,True.intro⟩
end EFLM30Two.P15
