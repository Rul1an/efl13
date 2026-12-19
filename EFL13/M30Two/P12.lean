module
public import EFL13.M30Two.Reserve
public import EFL13.M30Two.Transport
@[expose] public section
namespace EFLM30Two.P12
open EFLM30Two.Reserve EFL13Geometry EFL13Completion EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def k0 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 15, 113]
private def plan0 : Plan := ⟨113,15,[15],[(0,7),(1,8),(2,8),(0,9),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c0 : EFLM30Two.Reserve.Sol k0 := by
  intro Q g sk few; exact Plan.sound g sk few plan0 (by decide +kernel)
def k1 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 23, 105]
private def plan1 : Plan := ⟨105,23,[23],[(0,7),(1,8),(2,8),(0,9),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c1 : EFLM30Two.Reserve.Sol k1 := by
  intro Q g sk few; exact Plan.sound g sk few plan1 (by decide +kernel)
def k2 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 39, 89]
private def plan2 : Plan := ⟨89,39,[39],[(0,7),(1,8),(2,8),(0,9),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c2 : EFLM30Two.Reserve.Sol k2 := by
  intro Q g sk few; exact Plan.sound g sk few plan2 (by decide +kernel)
def k3 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 71, 57]
private def plan3 : Plan := ⟨57,71,[71],[(0,7),(1,8),(2,8),(0,9),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c3 : EFLM30Two.Reserve.Sol k3 := by
  intro Q g sk few; exact Plan.sound g sk few plan3 (by decide +kernel)
def k4 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 27, 101]
private def plan4 : Plan := ⟨101,27,[27],[(0,7),(1,8),(2,8),(0,9),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c4 : EFLM30Two.Reserve.Sol k4 := by
  intro Q g sk few; exact Plan.sound g sk few plan4 (by decide +kernel)
def k5 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 43, 85]
private def plan5 : Plan := ⟨85,43,[43],[(0,7),(1,8),(2,8),(0,9),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c5 : EFLM30Two.Reserve.Sol k5 := by
  intro Q g sk few; exact Plan.sound g sk few plan5 (by decide +kernel)
def k6 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 75, 53]
private def plan6 : Plan := ⟨53,75,[75],[(0,7),(1,8),(2,8),(0,9),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c6 : EFLM30Two.Reserve.Sol k6 := by
  intro Q g sk few; exact Plan.sound g sk few plan6 (by decide +kernel)
def k7 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 51, 77]
private def plan7 : Plan := ⟨77,51,[51],[(0,7),(1,8),(2,8),(0,9),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c7 : EFLM30Two.Reserve.Sol k7 := by
  intro Q g sk few; exact Plan.sound g sk few plan7 (by decide +kernel)
def k8 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 83, 45]
private def plan8 : Plan := ⟨45,83,[83],[(0,7),(1,8),(2,8),(0,9),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c8 : EFLM30Two.Reserve.Sol k8 := by
  intro Q g sk few; exact Plan.sound g sk few plan8 (by decide +kernel)
def k9 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 99, 29]
private def plan9 : Plan := ⟨29,99,[99],[(0,7),(1,8),(2,8),(0,9),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c9 : EFLM30Two.Reserve.Sol k9 := by
  intro Q g sk few; exact Plan.sound g sk few plan9 (by decide +kernel)
def k10 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 142, 240]
private def plan10 : Plan := ⟨240,142,[142],[(0,7),(1,8),(2,8),(7,9),(0,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c10 : EFLM30Two.Reserve.Sol k10 := by
  intro Q g sk few; exact Plan.sound g sk few plan10 (by decide +kernel)
def k11 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 1038, 1136]
private def plan11 : Plan := ⟨1136,1551,[1038, 513],[(0,7),(1,8),(2,8),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c11 : EFLM30Two.Reserve.Sol k11 := by
  intro Q g sk few; exact Plan.sound g sk few plan11 (by decide +kernel)
def k12 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 2062, 2160]
private def plan12 : Plan := ⟨2160,2575,[2062, 513],[(0,7),(1,8),(2,8),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c12 : EFLM30Two.Reserve.Sol k12 := by
  intro Q g sk few; exact Plan.sound g sk few plan12 (by decide +kernel)
def k13 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 4110, 4208]
private def plan13 : Plan := ⟨4208,4623,[4110, 513],[(0,7),(1,8),(2,8),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c13 : EFLM30Two.Reserve.Sol k13 := by
  intro Q g sk few; exact Plan.sound g sk few plan13 (by decide +kernel)
def k14 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 150, 232]
private def plan14 : Plan := ⟨232,150,[150],[(0,7),(1,8),(2,8),(7,9),(0,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c14 : EFLM30Two.Reserve.Sol k14 := by
  intro Q g sk few; exact Plan.sound g sk few plan14 (by decide +kernel)
def k15 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 1046, 1128]
private def plan15 : Plan := ⟨1128,1559,[1046, 513],[(0,7),(1,8),(2,8),(4,9),(3,9),(5,9),(6,9),(7,9)]⟩
theorem c15 : EFLM30Two.Reserve.Sol k15 := by
  intro Q g sk few; exact Plan.sound g sk few plan15 (by decide +kernel)
def k16 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 2070, 2152]
private def plan16 : Plan := ⟨2152,2583,[2070, 513],[(0,7),(1,8),(2,8),(4,9),(3,9),(5,9),(6,9),(7,9)]⟩
theorem c16 : EFLM30Two.Reserve.Sol k16 := by
  intro Q g sk few; exact Plan.sound g sk few plan16 (by decide +kernel)
def k17 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 4118, 4200]
private def plan17 : Plan := ⟨4200,4631,[4118, 513],[(0,7),(1,8),(2,8),(4,9),(3,9),(5,9),(6,9),(7,9)]⟩
theorem c17 : EFLM30Two.Reserve.Sol k17 := by
  intro Q g sk few; exact Plan.sound g sk few plan17 (by decide +kernel)
def k18 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 166, 216]
private def plan18 : Plan := ⟨216,166,[166],[(0,7),(1,8),(2,8),(7,9),(0,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c18 : EFLM30Two.Reserve.Sol k18 := by
  intro Q g sk few; exact Plan.sound g sk few plan18 (by decide +kernel)
def k19 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 1062, 1112]
private def plan19 : Plan := ⟨1112,1575,[1062, 513],[(0,7),(1,8),(2,8),(5,9),(3,9),(4,9),(6,9),(7,9)]⟩
theorem c19 : EFLM30Two.Reserve.Sol k19 := by
  intro Q g sk few; exact Plan.sound g sk few plan19 (by decide +kernel)
def k20 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 2086, 2136]
private def plan20 : Plan := ⟨2136,2599,[2086, 513],[(0,7),(1,8),(2,8),(5,9),(3,9),(4,9),(6,9),(7,9)]⟩
theorem c20 : EFLM30Two.Reserve.Sol k20 := by
  intro Q g sk few; exact Plan.sound g sk few plan20 (by decide +kernel)
def k21 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 4134, 4184]
private def plan21 : Plan := ⟨4184,4647,[4134, 513],[(0,7),(1,8),(2,8),(5,9),(3,9),(4,9),(6,9),(7,9)]⟩
theorem c21 : EFLM30Two.Reserve.Sol k21 := by
  intro Q g sk few; exact Plan.sound g sk few plan21 (by decide +kernel)
def k22 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 198, 184]
private def plan22 : Plan := ⟨184,198,[198],[(0,7),(1,8),(2,8),(7,9),(0,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c22 : EFLM30Two.Reserve.Sol k22 := by
  intro Q g sk few; exact Plan.sound g sk few plan22 (by decide +kernel)
def k23 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 1094, 1080]
private def plan23 : Plan := ⟨1080,1607,[1094, 513],[(0,7),(1,8),(2,8),(6,9),(3,9),(4,9),(5,9),(7,9)]⟩
theorem c23 : EFLM30Two.Reserve.Sol k23 := by
  intro Q g sk few; exact Plan.sound g sk few plan23 (by decide +kernel)
def k24 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 2118, 2104]
private def plan24 : Plan := ⟨2104,2631,[2118, 513],[(0,7),(1,8),(2,8),(6,9),(3,9),(4,9),(5,9),(7,9)]⟩
theorem c24 : EFLM30Two.Reserve.Sol k24 := by
  intro Q g sk few; exact Plan.sound g sk few plan24 (by decide +kernel)
def k25 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 4166, 4152]
private def plan25 : Plan := ⟨4152,4679,[4166, 513],[(0,7),(1,8),(2,8),(6,9),(3,9),(4,9),(5,9),(7,9)]⟩
theorem c25 : EFLM30Two.Reserve.Sol k25 := by
  intro Q g sk few; exact Plan.sound g sk few plan25 (by decide +kernel)
def k26 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 154, 228]
private def plan26 : Plan := ⟨228,154,[154],[(0,7),(1,8),(2,8),(7,9),(0,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c26 : EFLM30Two.Reserve.Sol k26 := by
  intro Q g sk few; exact Plan.sound g sk few plan26 (by decide +kernel)
def k27 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 1050, 1124]
private def plan27 : Plan := ⟨1124,1563,[1050, 513],[(0,7),(1,8),(2,8),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c27 : EFLM30Two.Reserve.Sol k27 := by
  intro Q g sk few; exact Plan.sound g sk few plan27 (by decide +kernel)
def k28 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 2074, 2148]
private def plan28 : Plan := ⟨2148,2587,[2074, 513],[(0,7),(1,8),(2,8),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c28 : EFLM30Two.Reserve.Sol k28 := by
  intro Q g sk few; exact Plan.sound g sk few plan28 (by decide +kernel)
def k29 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 4122, 4196]
private def plan29 : Plan := ⟨4196,4635,[4122, 513],[(0,7),(1,8),(2,8),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c29 : EFLM30Two.Reserve.Sol k29 := by
  intro Q g sk few; exact Plan.sound g sk few plan29 (by decide +kernel)
def k30 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 170, 212]
private def plan30 : Plan := ⟨212,170,[170],[(0,7),(1,8),(2,8),(7,9),(0,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c30 : EFLM30Two.Reserve.Sol k30 := by
  intro Q g sk few; exact Plan.sound g sk few plan30 (by decide +kernel)
def k31 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 1066, 1108]
private def plan31 : Plan := ⟨1108,1579,[1066, 513],[(0,7),(1,8),(2,8),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c31 : EFLM30Two.Reserve.Sol k31 := by
  intro Q g sk few; exact Plan.sound g sk few plan31 (by decide +kernel)
def k32 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 2090, 2132]
private def plan32 : Plan := ⟨2132,2603,[2090, 513],[(0,7),(1,8),(2,8),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c32 : EFLM30Two.Reserve.Sol k32 := by
  intro Q g sk few; exact Plan.sound g sk few plan32 (by decide +kernel)
def k33 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 4138, 4180]
private def plan33 : Plan := ⟨4180,4651,[4138, 513],[(0,7),(1,8),(2,8),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c33 : EFLM30Two.Reserve.Sol k33 := by
  intro Q g sk few; exact Plan.sound g sk few plan33 (by decide +kernel)
def k34 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 202, 180]
private def plan34 : Plan := ⟨180,202,[202],[(0,7),(1,8),(2,8),(7,9),(0,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c34 : EFLM30Two.Reserve.Sol k34 := by
  intro Q g sk few; exact Plan.sound g sk few plan34 (by decide +kernel)
def k35 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 1098, 1076]
private def plan35 : Plan := ⟨1076,1611,[1098, 513],[(0,7),(1,8),(2,8),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c35 : EFLM30Two.Reserve.Sol k35 := by
  intro Q g sk few; exact Plan.sound g sk few plan35 (by decide +kernel)
def k36 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 2122, 2100]
private def plan36 : Plan := ⟨2100,2635,[2122, 513],[(0,7),(1,8),(2,8),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c36 : EFLM30Two.Reserve.Sol k36 := by
  intro Q g sk few; exact Plan.sound g sk few plan36 (by decide +kernel)
def k37 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 4170, 4148]
private def plan37 : Plan := ⟨4148,4683,[4170, 513],[(0,7),(1,8),(2,8),(3,9),(4,9),(5,9),(6,9),(7,9)]⟩
theorem c37 : EFLM30Two.Reserve.Sol k37 := by
  intro Q g sk few; exact Plan.sound g sk few plan37 (by decide +kernel)
def k38 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 178, 204]
private def plan38 : Plan := ⟨204,178,[178],[(0,7),(1,8),(2,8),(7,9),(0,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c38 : EFLM30Two.Reserve.Sol k38 := by
  intro Q g sk few; exact Plan.sound g sk few plan38 (by decide +kernel)
def k39 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 1074, 1100]
private def plan39 : Plan := ⟨1100,1587,[1074, 513],[(0,7),(1,8),(2,8),(4,9),(3,9),(5,9),(6,9),(7,9)]⟩
theorem c39 : EFLM30Two.Reserve.Sol k39 := by
  intro Q g sk few; exact Plan.sound g sk few plan39 (by decide +kernel)
def k40 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 2098, 2124]
private def plan40 : Plan := ⟨2124,2611,[2098, 513],[(0,7),(1,8),(2,8),(4,9),(3,9),(5,9),(6,9),(7,9)]⟩
theorem c40 : EFLM30Two.Reserve.Sol k40 := by
  intro Q g sk few; exact Plan.sound g sk few plan40 (by decide +kernel)
def k41 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 4146, 4172]
private def plan41 : Plan := ⟨4172,4659,[4146, 513],[(0,7),(1,8),(2,8),(4,9),(3,9),(5,9),(6,9),(7,9)]⟩
theorem c41 : EFLM30Two.Reserve.Sol k41 := by
  intro Q g sk few; exact Plan.sound g sk few plan41 (by decide +kernel)
def k42 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 210, 172]
private def plan42 : Plan := ⟨172,210,[210],[(0,7),(1,8),(2,8),(7,9),(0,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c42 : EFLM30Two.Reserve.Sol k42 := by
  intro Q g sk few; exact Plan.sound g sk few plan42 (by decide +kernel)
def k43 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 1106, 1068]
private def plan43 : Plan := ⟨1068,1619,[1106, 513],[(0,7),(1,8),(2,8),(4,9),(3,9),(5,9),(6,9),(7,9)]⟩
theorem c43 : EFLM30Two.Reserve.Sol k43 := by
  intro Q g sk few; exact Plan.sound g sk few plan43 (by decide +kernel)
def k44 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 2130, 2092]
private def plan44 : Plan := ⟨2092,2643,[2130, 513],[(0,7),(1,8),(2,8),(4,9),(3,9),(5,9),(6,9),(7,9)]⟩
theorem c44 : EFLM30Two.Reserve.Sol k44 := by
  intro Q g sk few; exact Plan.sound g sk few plan44 (by decide +kernel)
def k45 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 4178, 4140]
private def plan45 : Plan := ⟨4140,4691,[4178, 513],[(0,7),(1,8),(2,8),(4,9),(3,9),(5,9),(6,9),(7,9)]⟩
theorem c45 : EFLM30Two.Reserve.Sol k45 := by
  intro Q g sk few; exact Plan.sound g sk few plan45 (by decide +kernel)
def k46 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 226, 156]
private def plan46 : Plan := ⟨156,226,[226],[(0,7),(1,8),(2,8),(7,9),(0,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c46 : EFLM30Two.Reserve.Sol k46 := by
  intro Q g sk few; exact Plan.sound g sk few plan46 (by decide +kernel)
def k47 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 1122, 1052]
private def plan47 : Plan := ⟨1052,1635,[1122, 513],[(0,7),(1,8),(2,8),(5,9),(3,9),(4,9),(6,9),(7,9)]⟩
theorem c47 : EFLM30Two.Reserve.Sol k47 := by
  intro Q g sk few; exact Plan.sound g sk few plan47 (by decide +kernel)
def k48 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 2146, 2076]
private def plan48 : Plan := ⟨2076,2659,[2146, 513],[(0,7),(1,8),(2,8),(5,9),(3,9),(4,9),(6,9),(7,9)]⟩
theorem c48 : EFLM30Two.Reserve.Sol k48 := by
  intro Q g sk few; exact Plan.sound g sk few plan48 (by decide +kernel)
def k49 : List Nat := [129, 258, 260, 513, 520, 528, 544, 576, 640, 4194, 4124]
private def plan49 : Plan := ⟨4124,4707,[4194, 513],[(0,7),(1,8),(2,8),(5,9),(3,9),(4,9),(6,9),(7,9)]⟩
theorem c49 : EFLM30Two.Reserve.Sol k49 := by
  intro Q g sk few; exact Plan.sound g sk few plan49 (by decide +kernel)
def models : List (List Nat) := [k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12,k13,k14,k15,k16,k17,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27,k28,k29,k30,k31,k32,k33,k34,k35,k36,k37,k38,k39,k40,k41,k42,k43,k44,k45,k46,k47,k48,k49]
theorem all_models : ∀ k ∈ models, EFLM30Two.Reserve.Sol k := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,True.intro⟩
end EFLM30Two.P12
