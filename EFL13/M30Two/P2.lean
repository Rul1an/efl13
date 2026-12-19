module
public import EFL13.M30Two.Reserve
public import EFL13.M30Two.Transport
@[expose] public section
namespace EFLM30Two.P2
open EFLM30Two.Reserve EFL13Geometry EFL13Completion EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def k0 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 540, 736]
private def plan0 : Plan := ⟨736,797,[540, 257],[(0,7),(1,7),(2,7),(3,8),(1,8),(4,8),(5,8),(6,8)]⟩
theorem c0 : EFLM30Two.Reserve.Sol k0 := by
  intro Q g sk few; exact Plan.sound g sk few plan0 (by decide +kernel)
def k1 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 1052, 1248]
private def plan1 : Plan := ⟨1248,1309,[1052, 257],[(0,7),(1,7),(2,7),(3,8),(1,8),(4,8),(5,8),(6,8)]⟩
theorem c1 : EFLM30Two.Reserve.Sol k1 := by
  intro Q g sk few; exact Plan.sound g sk few plan1 (by decide +kernel)
def k2 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 2076, 2272]
private def plan2 : Plan := ⟨2272,2333,[2076, 257],[(0,7),(1,7),(2,7),(3,8),(1,8),(4,8),(5,8),(6,8)]⟩
theorem c2 : EFLM30Two.Reserve.Sol k2 := by
  intro Q g sk few; exact Plan.sound g sk few plan2 (by decide +kernel)
def k3 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 4124, 4320]
private def plan3 : Plan := ⟨4320,4381,[4124, 257],[(0,7),(1,7),(2,7),(3,8),(1,8),(4,8),(5,8),(6,8)]⟩
theorem c3 : EFLM30Two.Reserve.Sol k3 := by
  intro Q g sk few; exact Plan.sound g sk few plan3 (by decide +kernel)
def k4 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 556, 720]
private def plan4 : Plan := ⟨720,813,[556, 257],[(0,7),(1,7),(2,7),(3,8),(1,8),(4,8),(5,8),(6,8)]⟩
theorem c4 : EFLM30Two.Reserve.Sol k4 := by
  intro Q g sk few; exact Plan.sound g sk few plan4 (by decide +kernel)
def k5 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 1068, 1232]
private def plan5 : Plan := ⟨1232,1325,[1068, 257],[(0,7),(1,7),(2,7),(3,8),(1,8),(4,8),(5,8),(6,8)]⟩
theorem c5 : EFLM30Two.Reserve.Sol k5 := by
  intro Q g sk few; exact Plan.sound g sk few plan5 (by decide +kernel)
def k6 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 2092, 2256]
private def plan6 : Plan := ⟨2256,2349,[2092, 257],[(0,7),(1,7),(2,7),(3,8),(1,8),(4,8),(5,8),(6,8)]⟩
theorem c6 : EFLM30Two.Reserve.Sol k6 := by
  intro Q g sk few; exact Plan.sound g sk few plan6 (by decide +kernel)
def k7 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 4140, 4304]
private def plan7 : Plan := ⟨4304,4397,[4140, 257],[(0,7),(1,7),(2,7),(3,8),(1,8),(4,8),(5,8),(6,8)]⟩
theorem c7 : EFLM30Two.Reserve.Sol k7 := by
  intro Q g sk few; exact Plan.sound g sk few plan7 (by decide +kernel)
def k8 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 588, 688]
private def plan8 : Plan := ⟨688,845,[588, 257],[(0,7),(1,7),(2,7),(3,8),(1,8),(4,8),(5,8),(6,8)]⟩
theorem c8 : EFLM30Two.Reserve.Sol k8 := by
  intro Q g sk few; exact Plan.sound g sk few plan8 (by decide +kernel)
def k9 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 1100, 1200]
private def plan9 : Plan := ⟨1200,1357,[1100, 257],[(0,7),(1,7),(2,7),(3,8),(1,8),(4,8),(5,8),(6,8)]⟩
theorem c9 : EFLM30Two.Reserve.Sol k9 := by
  intro Q g sk few; exact Plan.sound g sk few plan9 (by decide +kernel)
def k10 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 2124, 2224]
private def plan10 : Plan := ⟨2224,2381,[2124, 257],[(0,7),(1,7),(2,7),(3,8),(1,8),(4,8),(5,8),(6,8)]⟩
theorem c10 : EFLM30Two.Reserve.Sol k10 := by
  intro Q g sk few; exact Plan.sound g sk few plan10 (by decide +kernel)
def k11 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 4172, 4272]
private def plan11 : Plan := ⟨4272,4429,[4172, 257],[(0,7),(1,7),(2,7),(3,8),(1,8),(4,8),(5,8),(6,8)]⟩
theorem c11 : EFLM30Two.Reserve.Sol k11 := by
  intro Q g sk few; exact Plan.sound g sk few plan11 (by decide +kernel)
def k12 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 564, 712]
private def plan12 : Plan := ⟨712,821,[564, 257],[(0,7),(1,7),(2,7),(4,8),(1,8),(3,8),(5,8),(6,8)]⟩
theorem c12 : EFLM30Two.Reserve.Sol k12 := by
  intro Q g sk few; exact Plan.sound g sk few plan12 (by decide +kernel)
def k13 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 1076, 1224]
private def plan13 : Plan := ⟨1224,1333,[1076, 257],[(0,7),(1,7),(2,7),(4,8),(1,8),(3,8),(5,8),(6,8)]⟩
theorem c13 : EFLM30Two.Reserve.Sol k13 := by
  intro Q g sk few; exact Plan.sound g sk few plan13 (by decide +kernel)
def k14 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 2100, 2248]
private def plan14 : Plan := ⟨2248,2357,[2100, 257],[(0,7),(1,7),(2,7),(4,8),(1,8),(3,8),(5,8),(6,8)]⟩
theorem c14 : EFLM30Two.Reserve.Sol k14 := by
  intro Q g sk few; exact Plan.sound g sk few plan14 (by decide +kernel)
def k15 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 4148, 4296]
private def plan15 : Plan := ⟨4296,4405,[4148, 257],[(0,7),(1,7),(2,7),(4,8),(1,8),(3,8),(5,8),(6,8)]⟩
theorem c15 : EFLM30Two.Reserve.Sol k15 := by
  intro Q g sk few; exact Plan.sound g sk few plan15 (by decide +kernel)
def k16 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 596, 680]
private def plan16 : Plan := ⟨680,853,[596, 257],[(0,7),(1,7),(2,7),(4,8),(1,8),(3,8),(5,8),(6,8)]⟩
theorem c16 : EFLM30Two.Reserve.Sol k16 := by
  intro Q g sk few; exact Plan.sound g sk few plan16 (by decide +kernel)
def k17 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 1108, 1192]
private def plan17 : Plan := ⟨1192,1365,[1108, 257],[(0,7),(1,7),(2,7),(4,8),(1,8),(3,8),(5,8),(6,8)]⟩
theorem c17 : EFLM30Two.Reserve.Sol k17 := by
  intro Q g sk few; exact Plan.sound g sk few plan17 (by decide +kernel)
def k18 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 2132, 2216]
private def plan18 : Plan := ⟨2216,2389,[2132, 257],[(0,7),(1,7),(2,7),(4,8),(1,8),(3,8),(5,8),(6,8)]⟩
theorem c18 : EFLM30Two.Reserve.Sol k18 := by
  intro Q g sk few; exact Plan.sound g sk few plan18 (by decide +kernel)
def k19 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 4180, 4264]
private def plan19 : Plan := ⟨4264,4437,[4180, 257],[(0,7),(1,7),(2,7),(4,8),(1,8),(3,8),(5,8),(6,8)]⟩
theorem c19 : EFLM30Two.Reserve.Sol k19 := by
  intro Q g sk few; exact Plan.sound g sk few plan19 (by decide +kernel)
def k20 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 612, 664]
private def plan20 : Plan := ⟨664,869,[612, 257],[(0,7),(1,7),(2,7),(5,8),(1,8),(3,8),(4,8),(6,8)]⟩
theorem c20 : EFLM30Two.Reserve.Sol k20 := by
  intro Q g sk few; exact Plan.sound g sk few plan20 (by decide +kernel)
def k21 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 1124, 1176]
private def plan21 : Plan := ⟨1176,1381,[1124, 257],[(0,7),(1,7),(2,7),(5,8),(1,8),(3,8),(4,8),(6,8)]⟩
theorem c21 : EFLM30Two.Reserve.Sol k21 := by
  intro Q g sk few; exact Plan.sound g sk few plan21 (by decide +kernel)
def k22 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 2148, 2200]
private def plan22 : Plan := ⟨2200,2405,[2148, 257],[(0,7),(1,7),(2,7),(5,8),(1,8),(3,8),(4,8),(6,8)]⟩
theorem c22 : EFLM30Two.Reserve.Sol k22 := by
  intro Q g sk few; exact Plan.sound g sk few plan22 (by decide +kernel)
def k23 : List Nat := [129, 130, 132, 257, 258, 264, 272, 288, 320, 4196, 4248]
private def plan23 : Plan := ⟨4248,4453,[4196, 257],[(0,7),(1,7),(2,7),(5,8),(1,8),(3,8),(4,8),(6,8)]⟩
theorem c23 : EFLM30Two.Reserve.Sol k23 := by
  intro Q g sk few; exact Plan.sound g sk few plan23 (by decide +kernel)
def models : List (List Nat) := [k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12,k13,k14,k15,k16,k17,k18,k19,k20,k21,k22,k23]
theorem all_models : ∀ k ∈ models, EFLM30Two.Reserve.Sol k := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,True.intro⟩
end EFLM30Two.P2
