module
public import EFL13.M30Two.Reserve
public import EFL13.M30Two.Transport
@[expose] public section
namespace EFLM30Two.P0
open EFLM30Two.Reserve EFL13Geometry EFL13Completion EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def k0 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 15, 113]
private def plan0 : Plan := ⟨15,371,[113, 258],[(0,7),(0,8),(4,8),(2,8),(3,8),(5,8),(6,8),(7,8)]⟩
theorem c0 : EFLM30Two.Reserve.Sol k0 := by
  intro Q g sk few; exact Plan.sound g sk few plan0 (by decide +kernel)
def k1 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 23, 105]
private def plan1 : Plan := ⟨23,363,[105, 258],[(0,7),(0,8),(3,8),(2,8),(4,8),(5,8),(6,8),(7,8)]⟩
theorem c1 : EFLM30Two.Reserve.Sol k1 := by
  intro Q g sk few; exact Plan.sound g sk few plan1 (by decide +kernel)
def k2 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 39, 89]
private def plan2 : Plan := ⟨39,347,[89, 258],[(0,7),(0,8),(3,8),(2,8),(4,8),(5,8),(6,8),(7,8)]⟩
theorem c2 : EFLM30Two.Reserve.Sol k2 := by
  intro Q g sk few; exact Plan.sound g sk few plan2 (by decide +kernel)
def k3 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 71, 57]
private def plan3 : Plan := ⟨71,315,[57, 258],[(0,7),(0,8),(3,8),(2,8),(4,8),(5,8),(6,8),(7,8)]⟩
theorem c3 : EFLM30Two.Reserve.Sol k3 := by
  intro Q g sk few; exact Plan.sound g sk few plan3 (by decide +kernel)
def k4 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 27, 101]
private def plan4 : Plan := ⟨27,359,[101, 258],[(0,7),(0,8),(2,8),(3,8),(4,8),(5,8),(6,8),(7,8)]⟩
theorem c4 : EFLM30Two.Reserve.Sol k4 := by
  intro Q g sk few; exact Plan.sound g sk few plan4 (by decide +kernel)
def k5 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 43, 85]
private def plan5 : Plan := ⟨43,343,[85, 258],[(0,7),(0,8),(2,8),(3,8),(4,8),(5,8),(6,8),(7,8)]⟩
theorem c5 : EFLM30Two.Reserve.Sol k5 := by
  intro Q g sk few; exact Plan.sound g sk few plan5 (by decide +kernel)
def k6 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 75, 53]
private def plan6 : Plan := ⟨75,311,[53, 258],[(0,7),(0,8),(2,8),(3,8),(4,8),(5,8),(6,8),(7,8)]⟩
theorem c6 : EFLM30Two.Reserve.Sol k6 := by
  intro Q g sk few; exact Plan.sound g sk few plan6 (by decide +kernel)
def k7 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 51, 77]
private def plan7 : Plan := ⟨51,335,[77, 258],[(0,7),(0,8),(2,8),(3,8),(4,8),(5,8),(6,8),(7,8)]⟩
theorem c7 : EFLM30Two.Reserve.Sol k7 := by
  intro Q g sk few; exact Plan.sound g sk few plan7 (by decide +kernel)
def k8 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 83, 45]
private def plan8 : Plan := ⟨83,303,[45, 258],[(0,7),(0,8),(2,8),(3,8),(4,8),(5,8),(6,8),(7,8)]⟩
theorem c8 : EFLM30Two.Reserve.Sol k8 := by
  intro Q g sk few; exact Plan.sound g sk few plan8 (by decide +kernel)
def k9 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 99, 29]
private def plan9 : Plan := ⟨99,287,[29, 258],[(0,7),(0,8),(2,8),(3,8),(4,8),(5,8),(6,8),(7,8)]⟩
theorem c9 : EFLM30Two.Reserve.Sol k9 := by
  intro Q g sk few; exact Plan.sound g sk few plan9 (by decide +kernel)
def k10 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 142, 240]
private def plan10 : Plan := ⟨240,399,[142, 257],[(0,7),(7,8),(1,8),(2,8),(3,8),(4,8),(5,8),(6,8)]⟩
theorem c10 : EFLM30Two.Reserve.Sol k10 := by
  intro Q g sk few; exact Plan.sound g sk few plan10 (by decide +kernel)
def k11 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 526, 624]
theorem c11 : EFLM30Two.Reserve.Sol k11 := by
  intro Q g sk few; exact EFLM30Two.Transport.c0 _ g sk
def k12 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 1038, 1136]
theorem c12 : EFLM30Two.Reserve.Sol k12 := by
  intro Q g sk few; exact EFLM30Two.Transport.c1 _ g sk
def k13 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 2062, 2160]
theorem c13 : EFLM30Two.Reserve.Sol k13 := by
  intro Q g sk few; exact EFLM30Two.Transport.c2 _ g sk
def k14 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 4110, 4208]
theorem c14 : EFLM30Two.Reserve.Sol k14 := by
  intro Q g sk few; exact EFLM30Two.Transport.c3 _ g sk
def k15 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 150, 232]
private def plan15 : Plan := ⟨232,407,[150, 257],[(0,7),(7,8),(1,8),(2,8),(3,8),(4,8),(5,8),(6,8)]⟩
theorem c15 : EFLM30Two.Reserve.Sol k15 := by
  intro Q g sk few; exact Plan.sound g sk few plan15 (by decide +kernel)
def k16 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 534, 616]
theorem c16 : EFLM30Two.Reserve.Sol k16 := by
  intro Q g sk few; exact EFLM30Two.Transport.c4 _ g sk
def k17 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 1046, 1128]
theorem c17 : EFLM30Two.Reserve.Sol k17 := by
  intro Q g sk few; exact EFLM30Two.Transport.c5 _ g sk
def k18 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 2070, 2152]
theorem c18 : EFLM30Two.Reserve.Sol k18 := by
  intro Q g sk few; exact EFLM30Two.Transport.c6 _ g sk
def k19 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 4118, 4200]
theorem c19 : EFLM30Two.Reserve.Sol k19 := by
  intro Q g sk few; exact EFLM30Two.Transport.c7 _ g sk
def k20 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 166, 216]
private def plan20 : Plan := ⟨216,423,[166, 257],[(0,7),(7,8),(1,8),(2,8),(3,8),(4,8),(5,8),(6,8)]⟩
theorem c20 : EFLM30Two.Reserve.Sol k20 := by
  intro Q g sk few; exact Plan.sound g sk few plan20 (by decide +kernel)
def k21 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 550, 600]
theorem c21 : EFLM30Two.Reserve.Sol k21 := by
  intro Q g sk few; exact EFLM30Two.Transport.c8 _ g sk
def k22 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 1062, 1112]
theorem c22 : EFLM30Two.Reserve.Sol k22 := by
  intro Q g sk few; exact EFLM30Two.Transport.c9 _ g sk
def k23 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 2086, 2136]
theorem c23 : EFLM30Two.Reserve.Sol k23 := by
  intro Q g sk few; exact EFLM30Two.Transport.c10 _ g sk
def k24 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 4134, 4184]
theorem c24 : EFLM30Two.Reserve.Sol k24 := by
  intro Q g sk few; exact EFLM30Two.Transport.c11 _ g sk
def k25 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 198, 184]
private def plan25 : Plan := ⟨184,455,[198, 257],[(0,7),(7,8),(1,8),(2,8),(3,8),(4,8),(5,8),(6,8)]⟩
theorem c25 : EFLM30Two.Reserve.Sol k25 := by
  intro Q g sk few; exact Plan.sound g sk few plan25 (by decide +kernel)
def k26 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 582, 568]
theorem c26 : EFLM30Two.Reserve.Sol k26 := by
  intro Q g sk few; exact EFLM30Two.Transport.c12 _ g sk
def k27 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 1094, 1080]
theorem c27 : EFLM30Two.Reserve.Sol k27 := by
  intro Q g sk few; exact EFLM30Two.Transport.c13 _ g sk
def k28 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 2118, 2104]
theorem c28 : EFLM30Two.Reserve.Sol k28 := by
  intro Q g sk few; exact EFLM30Two.Transport.c14 _ g sk
def k29 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 4166, 4152]
theorem c29 : EFLM30Two.Reserve.Sol k29 := by
  intro Q g sk few; exact EFLM30Two.Transport.c15 _ g sk
def k30 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 154, 228]
private def plan30 : Plan := ⟨228,411,[154, 257],[(0,7),(7,8),(1,8),(2,8),(3,8),(4,8),(5,8),(6,8)]⟩
theorem c30 : EFLM30Two.Reserve.Sol k30 := by
  intro Q g sk few; exact Plan.sound g sk few plan30 (by decide +kernel)
def k31 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 538, 612]
theorem c31 : EFLM30Two.Reserve.Sol k31 := by
  intro Q g sk few; exact EFLM30Two.Transport.c16 _ g sk
def k32 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 1050, 1124]
theorem c32 : EFLM30Two.Reserve.Sol k32 := by
  intro Q g sk few; exact EFLM30Two.Transport.c17 _ g sk
def k33 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 2074, 2148]
theorem c33 : EFLM30Two.Reserve.Sol k33 := by
  intro Q g sk few; exact EFLM30Two.Transport.c18 _ g sk
def k34 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 4122, 4196]
theorem c34 : EFLM30Two.Reserve.Sol k34 := by
  intro Q g sk few; exact EFLM30Two.Transport.c19 _ g sk
def k35 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 170, 212]
private def plan35 : Plan := ⟨212,427,[170, 257],[(0,7),(7,8),(1,8),(2,8),(3,8),(4,8),(5,8),(6,8)]⟩
theorem c35 : EFLM30Two.Reserve.Sol k35 := by
  intro Q g sk few; exact Plan.sound g sk few plan35 (by decide +kernel)
def k36 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 554, 596]
theorem c36 : EFLM30Two.Reserve.Sol k36 := by
  intro Q g sk few; exact EFLM30Two.Transport.c20 _ g sk
def k37 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 1066, 1108]
theorem c37 : EFLM30Two.Reserve.Sol k37 := by
  intro Q g sk few; exact EFLM30Two.Transport.c21 _ g sk
def k38 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 2090, 2132]
theorem c38 : EFLM30Two.Reserve.Sol k38 := by
  intro Q g sk few; exact EFLM30Two.Transport.c22 _ g sk
def k39 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 4138, 4180]
theorem c39 : EFLM30Two.Reserve.Sol k39 := by
  intro Q g sk few; exact EFLM30Two.Transport.c23 _ g sk
def k40 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 202, 180]
private def plan40 : Plan := ⟨180,459,[202, 257],[(0,7),(7,8),(1,8),(2,8),(3,8),(4,8),(5,8),(6,8)]⟩
theorem c40 : EFLM30Two.Reserve.Sol k40 := by
  intro Q g sk few; exact Plan.sound g sk few plan40 (by decide +kernel)
def k41 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 586, 564]
theorem c41 : EFLM30Two.Reserve.Sol k41 := by
  intro Q g sk few; exact EFLM30Two.Transport.c24 _ g sk
def k42 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 1098, 1076]
theorem c42 : EFLM30Two.Reserve.Sol k42 := by
  intro Q g sk few; exact EFLM30Two.Transport.c25 _ g sk
def k43 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 2122, 2100]
theorem c43 : EFLM30Two.Reserve.Sol k43 := by
  intro Q g sk few; exact EFLM30Two.Transport.c26 _ g sk
def k44 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 4170, 4148]
theorem c44 : EFLM30Two.Reserve.Sol k44 := by
  intro Q g sk few; exact EFLM30Two.Transport.c27 _ g sk
def k45 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 178, 204]
private def plan45 : Plan := ⟨204,435,[178, 257],[(0,7),(7,8),(1,8),(2,8),(3,8),(4,8),(5,8),(6,8)]⟩
theorem c45 : EFLM30Two.Reserve.Sol k45 := by
  intro Q g sk few; exact Plan.sound g sk few plan45 (by decide +kernel)
def k46 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 562, 588]
theorem c46 : EFLM30Two.Reserve.Sol k46 := by
  intro Q g sk few; exact EFLM30Two.Transport.c28 _ g sk
def k47 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 1074, 1100]
theorem c47 : EFLM30Two.Reserve.Sol k47 := by
  intro Q g sk few; exact EFLM30Two.Transport.c29 _ g sk
def k48 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 2098, 2124]
theorem c48 : EFLM30Two.Reserve.Sol k48 := by
  intro Q g sk few; exact EFLM30Two.Transport.c30 _ g sk
def k49 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 4146, 4172]
theorem c49 : EFLM30Two.Reserve.Sol k49 := by
  intro Q g sk few; exact EFLM30Two.Transport.c31 _ g sk
def k50 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 210, 172]
private def plan50 : Plan := ⟨172,467,[210, 257],[(0,7),(7,8),(1,8),(2,8),(3,8),(4,8),(5,8),(6,8)]⟩
theorem c50 : EFLM30Two.Reserve.Sol k50 := by
  intro Q g sk few; exact Plan.sound g sk few plan50 (by decide +kernel)
def k51 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 594, 556]
theorem c51 : EFLM30Two.Reserve.Sol k51 := by
  intro Q g sk few; exact EFLM30Two.Transport.c32 _ g sk
def k52 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 1106, 1068]
theorem c52 : EFLM30Two.Reserve.Sol k52 := by
  intro Q g sk few; exact EFLM30Two.Transport.c33 _ g sk
def k53 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 2130, 2092]
theorem c53 : EFLM30Two.Reserve.Sol k53 := by
  intro Q g sk few; exact EFLM30Two.Transport.c34 _ g sk
def k54 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 4178, 4140]
theorem c54 : EFLM30Two.Reserve.Sol k54 := by
  intro Q g sk few; exact EFLM30Two.Transport.c35 _ g sk
def k55 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 226, 156]
private def plan55 : Plan := ⟨156,483,[226, 257],[(0,7),(7,8),(1,8),(2,8),(3,8),(4,8),(5,8),(6,8)]⟩
theorem c55 : EFLM30Two.Reserve.Sol k55 := by
  intro Q g sk few; exact Plan.sound g sk few plan55 (by decide +kernel)
def k56 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 610, 540]
theorem c56 : EFLM30Two.Reserve.Sol k56 := by
  intro Q g sk few; exact EFLM30Two.Transport.c36 _ g sk
def k57 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 1122, 1052]
theorem c57 : EFLM30Two.Reserve.Sol k57 := by
  intro Q g sk few; exact EFLM30Two.Transport.c37 _ g sk
def k58 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 2146, 2076]
theorem c58 : EFLM30Two.Reserve.Sol k58 := by
  intro Q g sk few; exact EFLM30Two.Transport.c38 _ g sk
def k59 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 4194, 4124]
theorem c59 : EFLM30Two.Reserve.Sol k59 := by
  intro Q g sk few; exact EFLM30Two.Transport.c39 _ g sk
def models : List (List Nat) := [k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12,k13,k14,k15,k16,k17,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27,k28,k29,k30,k31,k32,k33,k34,k35,k36,k37,k38,k39,k40,k41,k42,k43,k44,k45,k46,k47,k48,k49,k50,k51,k52,k53,k54,k55,k56,k57,k58,k59]
theorem all_models : ∀ k ∈ models, EFLM30Two.Reserve.Sol k := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,True.intro⟩
end EFLM30Two.P0
