module
public import EFL13.M30Two.Reserve
public import EFL13.M30Two.Transport
@[expose] public section
namespace EFLM30Two.P11
open EFLM30Two.Reserve EFL13Geometry EFL13Completion EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def k0 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 27, 226]
private def plan0 : Plan := ⟨226,27,[27],[(0,7),(1,8),(2,8),(1,9),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c0 : EFLM30Two.Reserve.Sol k0 := by
  intro Q g sk few; exact Plan.sound g sk few plan0 (by decide +kernel)
def k1 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 43, 210]
private def plan1 : Plan := ⟨210,43,[43],[(0,7),(1,8),(2,8),(1,9),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c1 : EFLM30Two.Reserve.Sol k1 := by
  intro Q g sk few; exact Plan.sound g sk few plan1 (by decide +kernel)
def k2 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 75, 178]
private def plan2 : Plan := ⟨178,75,[75],[(0,7),(1,8),(2,8),(1,9),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c2 : EFLM30Two.Reserve.Sol k2 := by
  intro Q g sk few; exact Plan.sound g sk few plan2 (by decide +kernel)
def k3 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 51, 202]
private def plan3 : Plan := ⟨202,51,[51],[(0,7),(1,8),(2,8),(1,9),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c3 : EFLM30Two.Reserve.Sol k3 := by
  intro Q g sk few; exact Plan.sound g sk few plan3 (by decide +kernel)
def k4 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 83, 170]
private def plan4 : Plan := ⟨170,83,[83],[(0,7),(1,8),(2,8),(1,9),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c4 : EFLM30Two.Reserve.Sol k4 := by
  intro Q g sk few; exact Plan.sound g sk few plan4 (by decide +kernel)
def k5 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 99, 154]
private def plan5 : Plan := ⟨154,99,[99],[(0,7),(1,8),(2,8),(1,9),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c5 : EFLM30Two.Reserve.Sol k5 := by
  intro Q g sk few; exact Plan.sound g sk few plan5 (by decide +kernel)
def k6 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 29, 228]
private def plan6 : Plan := ⟨228,29,[29],[(0,7),(1,8),(2,8),(2,9),(1,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c6 : EFLM30Two.Reserve.Sol k6 := by
  intro Q g sk few; exact Plan.sound g sk few plan6 (by decide +kernel)
def k7 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 45, 212]
private def plan7 : Plan := ⟨212,45,[45],[(0,7),(1,8),(2,8),(2,9),(1,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c7 : EFLM30Two.Reserve.Sol k7 := by
  intro Q g sk few; exact Plan.sound g sk few plan7 (by decide +kernel)
def k8 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 77, 180]
private def plan8 : Plan := ⟨180,77,[77],[(0,7),(1,8),(2,8),(2,9),(1,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c8 : EFLM30Two.Reserve.Sol k8 := by
  intro Q g sk few; exact Plan.sound g sk few plan8 (by decide +kernel)
def k9 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 53, 204]
private def plan9 : Plan := ⟨204,53,[53],[(0,7),(1,8),(2,8),(2,9),(1,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c9 : EFLM30Two.Reserve.Sol k9 := by
  intro Q g sk few; exact Plan.sound g sk few plan9 (by decide +kernel)
def k10 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 85, 172]
private def plan10 : Plan := ⟨172,85,[85],[(0,7),(1,8),(2,8),(2,9),(1,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c10 : EFLM30Two.Reserve.Sol k10 := by
  intro Q g sk few; exact Plan.sound g sk few plan10 (by decide +kernel)
def k11 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 101, 156]
private def plan11 : Plan := ⟨156,101,[101],[(0,7),(1,8),(2,8),(2,9),(1,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c11 : EFLM30Two.Reserve.Sol k11 := by
  intro Q g sk few; exact Plan.sound g sk few plan11 (by decide +kernel)
def k12 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 281, 480]
private def plan12 : Plan := ⟨480,795,[281, 514],[(0,7),(1,8),(2,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c12 : EFLM30Two.Reserve.Sol k12 := by
  intro Q g sk few; exact Plan.sound g sk few plan12 (by decide +kernel)
def k13 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 1049, 1248]
private def plan13 : Plan := ⟨1248,1563,[1049, 514],[(0,7),(1,8),(2,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c13 : EFLM30Two.Reserve.Sol k13 := by
  intro Q g sk few; exact Plan.sound g sk few plan13 (by decide +kernel)
def k14 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 2073, 2272]
private def plan14 : Plan := ⟨2272,2587,[2073, 514],[(0,7),(1,8),(2,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c14 : EFLM30Two.Reserve.Sol k14 := by
  intro Q g sk few; exact Plan.sound g sk few plan14 (by decide +kernel)
def k15 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 4121, 4320]
private def plan15 : Plan := ⟨4320,4635,[4121, 514],[(0,7),(1,8),(2,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c15 : EFLM30Two.Reserve.Sol k15 := by
  intro Q g sk few; exact Plan.sound g sk few plan15 (by decide +kernel)
def k16 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 297, 464]
private def plan16 : Plan := ⟨464,811,[297, 514],[(0,7),(1,8),(2,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c16 : EFLM30Two.Reserve.Sol k16 := by
  intro Q g sk few; exact Plan.sound g sk few plan16 (by decide +kernel)
def k17 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 1065, 1232]
private def plan17 : Plan := ⟨1232,1579,[1065, 514],[(0,7),(1,8),(2,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c17 : EFLM30Two.Reserve.Sol k17 := by
  intro Q g sk few; exact Plan.sound g sk few plan17 (by decide +kernel)
def k18 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 2089, 2256]
private def plan18 : Plan := ⟨2256,2603,[2089, 514],[(0,7),(1,8),(2,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c18 : EFLM30Two.Reserve.Sol k18 := by
  intro Q g sk few; exact Plan.sound g sk few plan18 (by decide +kernel)
def k19 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 4137, 4304]
private def plan19 : Plan := ⟨4304,4651,[4137, 514],[(0,7),(1,8),(2,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c19 : EFLM30Two.Reserve.Sol k19 := by
  intro Q g sk few; exact Plan.sound g sk few plan19 (by decide +kernel)
def k20 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 329, 432]
private def plan20 : Plan := ⟨432,843,[329, 514],[(0,7),(1,8),(2,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c20 : EFLM30Two.Reserve.Sol k20 := by
  intro Q g sk few; exact Plan.sound g sk few plan20 (by decide +kernel)
def k21 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 1097, 1200]
private def plan21 : Plan := ⟨1200,1611,[1097, 514],[(0,7),(1,8),(2,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c21 : EFLM30Two.Reserve.Sol k21 := by
  intro Q g sk few; exact Plan.sound g sk few plan21 (by decide +kernel)
def k22 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 2121, 2224]
private def plan22 : Plan := ⟨2224,2635,[2121, 514],[(0,7),(1,8),(2,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c22 : EFLM30Two.Reserve.Sol k22 := by
  intro Q g sk few; exact Plan.sound g sk few plan22 (by decide +kernel)
def k23 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 4169, 4272]
private def plan23 : Plan := ⟨4272,4683,[4169, 514],[(0,7),(1,8),(2,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c23 : EFLM30Two.Reserve.Sol k23 := by
  intro Q g sk few; exact Plan.sound g sk few plan23 (by decide +kernel)
def k24 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 305, 456]
private def plan24 : Plan := ⟨456,819,[305, 514],[(0,7),(1,8),(2,8),(4,9),(2,9),(3,9),(5,9),(6,9)]⟩
theorem c24 : EFLM30Two.Reserve.Sol k24 := by
  intro Q g sk few; exact Plan.sound g sk few plan24 (by decide +kernel)
def k25 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 1073, 1224]
private def plan25 : Plan := ⟨1224,1587,[1073, 514],[(0,7),(1,8),(2,8),(4,9),(2,9),(3,9),(5,9),(6,9)]⟩
theorem c25 : EFLM30Two.Reserve.Sol k25 := by
  intro Q g sk few; exact Plan.sound g sk few plan25 (by decide +kernel)
def k26 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 2097, 2248]
private def plan26 : Plan := ⟨2248,2611,[2097, 514],[(0,7),(1,8),(2,8),(4,9),(2,9),(3,9),(5,9),(6,9)]⟩
theorem c26 : EFLM30Two.Reserve.Sol k26 := by
  intro Q g sk few; exact Plan.sound g sk few plan26 (by decide +kernel)
def k27 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 4145, 4296]
private def plan27 : Plan := ⟨4296,4659,[4145, 514],[(0,7),(1,8),(2,8),(4,9),(2,9),(3,9),(5,9),(6,9)]⟩
theorem c27 : EFLM30Two.Reserve.Sol k27 := by
  intro Q g sk few; exact Plan.sound g sk few plan27 (by decide +kernel)
def k28 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 337, 424]
private def plan28 : Plan := ⟨424,851,[337, 514],[(0,7),(1,8),(2,8),(4,9),(2,9),(3,9),(5,9),(6,9)]⟩
theorem c28 : EFLM30Two.Reserve.Sol k28 := by
  intro Q g sk few; exact Plan.sound g sk few plan28 (by decide +kernel)
def k29 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 1105, 1192]
private def plan29 : Plan := ⟨1192,1619,[1105, 514],[(0,7),(1,8),(2,8),(4,9),(2,9),(3,9),(5,9),(6,9)]⟩
theorem c29 : EFLM30Two.Reserve.Sol k29 := by
  intro Q g sk few; exact Plan.sound g sk few plan29 (by decide +kernel)
def k30 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 2129, 2216]
private def plan30 : Plan := ⟨2216,2643,[2129, 514],[(0,7),(1,8),(2,8),(4,9),(2,9),(3,9),(5,9),(6,9)]⟩
theorem c30 : EFLM30Two.Reserve.Sol k30 := by
  intro Q g sk few; exact Plan.sound g sk few plan30 (by decide +kernel)
def k31 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 4177, 4264]
private def plan31 : Plan := ⟨4264,4691,[4177, 514],[(0,7),(1,8),(2,8),(4,9),(2,9),(3,9),(5,9),(6,9)]⟩
theorem c31 : EFLM30Two.Reserve.Sol k31 := by
  intro Q g sk few; exact Plan.sound g sk few plan31 (by decide +kernel)
def k32 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 353, 408]
private def plan32 : Plan := ⟨408,867,[353, 514],[(0,7),(1,8),(2,8),(5,9),(2,9),(3,9),(4,9),(6,9)]⟩
theorem c32 : EFLM30Two.Reserve.Sol k32 := by
  intro Q g sk few; exact Plan.sound g sk few plan32 (by decide +kernel)
def k33 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 1121, 1176]
private def plan33 : Plan := ⟨1176,1635,[1121, 514],[(0,7),(1,8),(2,8),(5,9),(2,9),(3,9),(4,9),(6,9)]⟩
theorem c33 : EFLM30Two.Reserve.Sol k33 := by
  intro Q g sk few; exact Plan.sound g sk few plan33 (by decide +kernel)
def k34 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 2145, 2200]
private def plan34 : Plan := ⟨2200,2659,[2145, 514],[(0,7),(1,8),(2,8),(5,9),(2,9),(3,9),(4,9),(6,9)]⟩
theorem c34 : EFLM30Two.Reserve.Sol k34 := by
  intro Q g sk few; exact Plan.sound g sk few plan34 (by decide +kernel)
def k35 : List Nat := [129, 258, 260, 514, 516, 520, 528, 544, 576, 4193, 4248]
private def plan35 : Plan := ⟨4248,4707,[4193, 514],[(0,7),(1,8),(2,8),(5,9),(2,9),(3,9),(4,9),(6,9)]⟩
theorem c35 : EFLM30Two.Reserve.Sol k35 := by
  intro Q g sk few; exact Plan.sound g sk few plan35 (by decide +kernel)
def models : List (List Nat) := [k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12,k13,k14,k15,k16,k17,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27,k28,k29,k30,k31,k32,k33,k34,k35]
theorem all_models : ∀ k ∈ models, EFLM30Two.Reserve.Sol k := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,True.intro⟩
end EFLM30Two.P11
