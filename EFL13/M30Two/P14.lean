module
public import EFL13.M30Two.Reserve
public import EFL13.M30Two.Transport
@[expose] public section
namespace EFLM30Two.P14
open EFLM30Two.Reserve EFL13Geometry EFL13Completion EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def k0 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 1080, 1472]
private def plan0 : Plan := ⟨1472,1593,[1080, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c0 : EFLM30Two.Reserve.Sol k0 := by
  intro Q g sk few; exact Plan.sound g sk few plan0 (by decide +kernel)
def k1 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 2104, 2496]
private def plan1 : Plan := ⟨2496,2617,[2104, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c1 : EFLM30Two.Reserve.Sol k1 := by
  intro Q g sk few; exact Plan.sound g sk few plan1 (by decide +kernel)
def k2 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 4152, 4544]
private def plan2 : Plan := ⟨4544,4665,[4152, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c2 : EFLM30Two.Reserve.Sol k2 := by
  intro Q g sk few; exact Plan.sound g sk few plan2 (by decide +kernel)
def k3 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 1112, 1440]
private def plan3 : Plan := ⟨1440,1625,[1112, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c3 : EFLM30Two.Reserve.Sol k3 := by
  intro Q g sk few; exact Plan.sound g sk few plan3 (by decide +kernel)
def k4 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 2136, 2464]
private def plan4 : Plan := ⟨2464,2649,[2136, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c4 : EFLM30Two.Reserve.Sol k4 := by
  intro Q g sk few; exact Plan.sound g sk few plan4 (by decide +kernel)
def k5 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 4184, 4512]
private def plan5 : Plan := ⟨4512,4697,[4184, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c5 : EFLM30Two.Reserve.Sol k5 := by
  intro Q g sk few; exact Plan.sound g sk few plan5 (by decide +kernel)
def k6 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 1176, 1376]
private def plan6 : Plan := ⟨1376,1689,[1176, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c6 : EFLM30Two.Reserve.Sol k6 := by
  intro Q g sk few; exact Plan.sound g sk few plan6 (by decide +kernel)
def k7 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 2200, 2400]
private def plan7 : Plan := ⟨2400,2713,[2200, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c7 : EFLM30Two.Reserve.Sol k7 := by
  intro Q g sk few; exact Plan.sound g sk few plan7 (by decide +kernel)
def k8 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 4248, 4448]
private def plan8 : Plan := ⟨4448,4761,[4248, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c8 : EFLM30Two.Reserve.Sol k8 := by
  intro Q g sk few; exact Plan.sound g sk few plan8 (by decide +kernel)
def k9 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 1304, 1248]
private def plan9 : Plan := ⟨1248,1817,[1304, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c9 : EFLM30Two.Reserve.Sol k9 := by
  intro Q g sk few; exact Plan.sound g sk few plan9 (by decide +kernel)
def k10 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 2328, 2272]
private def plan10 : Plan := ⟨2272,2841,[2328, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c10 : EFLM30Two.Reserve.Sol k10 := by
  intro Q g sk few; exact Plan.sound g sk few plan10 (by decide +kernel)
def k11 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 4376, 4320]
private def plan11 : Plan := ⟨4320,4889,[4376, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c11 : EFLM30Two.Reserve.Sol k11 := by
  intro Q g sk few; exact Plan.sound g sk few plan11 (by decide +kernel)
def k12 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 1128, 1424]
private def plan12 : Plan := ⟨1424,1641,[1128, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c12 : EFLM30Two.Reserve.Sol k12 := by
  intro Q g sk few; exact Plan.sound g sk few plan12 (by decide +kernel)
def k13 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 2152, 2448]
private def plan13 : Plan := ⟨2448,2665,[2152, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c13 : EFLM30Two.Reserve.Sol k13 := by
  intro Q g sk few; exact Plan.sound g sk few plan13 (by decide +kernel)
def k14 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 4200, 4496]
private def plan14 : Plan := ⟨4496,4713,[4200, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c14 : EFLM30Two.Reserve.Sol k14 := by
  intro Q g sk few; exact Plan.sound g sk few plan14 (by decide +kernel)
def k15 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 1192, 1360]
private def plan15 : Plan := ⟨1360,1705,[1192, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c15 : EFLM30Two.Reserve.Sol k15 := by
  intro Q g sk few; exact Plan.sound g sk few plan15 (by decide +kernel)
def k16 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 2216, 2384]
private def plan16 : Plan := ⟨2384,2729,[2216, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c16 : EFLM30Two.Reserve.Sol k16 := by
  intro Q g sk few; exact Plan.sound g sk few plan16 (by decide +kernel)
def k17 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 4264, 4432]
private def plan17 : Plan := ⟨4432,4777,[4264, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c17 : EFLM30Two.Reserve.Sol k17 := by
  intro Q g sk few; exact Plan.sound g sk few plan17 (by decide +kernel)
def k18 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 1320, 1232]
private def plan18 : Plan := ⟨1232,1833,[1320, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c18 : EFLM30Two.Reserve.Sol k18 := by
  intro Q g sk few; exact Plan.sound g sk few plan18 (by decide +kernel)
def k19 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 2344, 2256]
private def plan19 : Plan := ⟨2256,2857,[2344, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c19 : EFLM30Two.Reserve.Sol k19 := by
  intro Q g sk few; exact Plan.sound g sk few plan19 (by decide +kernel)
def k20 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 4392, 4304]
private def plan20 : Plan := ⟨4304,4905,[4392, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c20 : EFLM30Two.Reserve.Sol k20 := by
  intro Q g sk few; exact Plan.sound g sk few plan20 (by decide +kernel)
def k21 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 1224, 1328]
private def plan21 : Plan := ⟨1328,1737,[1224, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c21 : EFLM30Two.Reserve.Sol k21 := by
  intro Q g sk few; exact Plan.sound g sk few plan21 (by decide +kernel)
def k22 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 2248, 2352]
private def plan22 : Plan := ⟨2352,2761,[2248, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c22 : EFLM30Two.Reserve.Sol k22 := by
  intro Q g sk few; exact Plan.sound g sk few plan22 (by decide +kernel)
def k23 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 4296, 4400]
private def plan23 : Plan := ⟨4400,4809,[4296, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c23 : EFLM30Two.Reserve.Sol k23 := by
  intro Q g sk few; exact Plan.sound g sk few plan23 (by decide +kernel)
def k24 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 1352, 1200]
private def plan24 : Plan := ⟨1200,1865,[1352, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c24 : EFLM30Two.Reserve.Sol k24 := by
  intro Q g sk few; exact Plan.sound g sk few plan24 (by decide +kernel)
def k25 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 2376, 2224]
private def plan25 : Plan := ⟨2224,2889,[2376, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c25 : EFLM30Two.Reserve.Sol k25 := by
  intro Q g sk few; exact Plan.sound g sk few plan25 (by decide +kernel)
def k26 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 4424, 4272]
private def plan26 : Plan := ⟨4272,4937,[4424, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c26 : EFLM30Two.Reserve.Sol k26 := by
  intro Q g sk few; exact Plan.sound g sk few plan26 (by decide +kernel)
def k27 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 1416, 1136]
private def plan27 : Plan := ⟨1136,1929,[1416, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c27 : EFLM30Two.Reserve.Sol k27 := by
  intro Q g sk few; exact Plan.sound g sk few plan27 (by decide +kernel)
def k28 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 2440, 2160]
private def plan28 : Plan := ⟨2160,2953,[2440, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c28 : EFLM30Two.Reserve.Sol k28 := by
  intro Q g sk few; exact Plan.sound g sk few plan28 (by decide +kernel)
def k29 : List Nat := [65, 130, 260, 513, 514, 516, 520, 528, 544, 4488, 4208]
private def plan29 : Plan := ⟨4208,5001,[4488, 513],[(0,6),(1,7),(2,8),(3,9),(1,9),(2,9),(4,9),(5,9)]⟩
theorem c29 : EFLM30Two.Reserve.Sol k29 := by
  intro Q g sk few; exact Plan.sound g sk few plan29 (by decide +kernel)
def models : List (List Nat) := [k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12,k13,k14,k15,k16,k17,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27,k28,k29]
theorem all_models : ∀ k ∈ models, EFLM30Two.Reserve.Sol k := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,True.intro⟩
end EFLM30Two.P14
