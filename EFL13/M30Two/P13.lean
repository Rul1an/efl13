module
public import EFL13.M30Two.Reserve
public import EFL13.M30Two.Transport
@[expose] public section
namespace EFLM30Two.P13
open EFLM30Two.Reserve EFL13Geometry EFL13Completion EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def k0 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 15, 113]
private def plan0 : Plan := ⟨15,627,[113, 514],[(0,7),(0,8),(7,8),(4,9),(2,9),(3,9),(5,9),(6,9)]⟩
theorem c0 : EFLM30Two.Reserve.Sol k0 := by
  intro Q g sk few; exact Plan.sound g sk few plan0 (by decide +kernel)
def k1 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 23, 105]
private def plan1 : Plan := ⟨23,619,[105, 514],[(0,7),(0,8),(7,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c1 : EFLM30Two.Reserve.Sol k1 := by
  intro Q g sk few; exact Plan.sound g sk few plan1 (by decide +kernel)
def k2 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 39, 89]
private def plan2 : Plan := ⟨39,603,[89, 514],[(0,7),(0,8),(7,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c2 : EFLM30Two.Reserve.Sol k2 := by
  intro Q g sk few; exact Plan.sound g sk few plan2 (by decide +kernel)
def k3 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 71, 57]
private def plan3 : Plan := ⟨71,571,[57, 514],[(0,7),(0,8),(7,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c3 : EFLM30Two.Reserve.Sol k3 := by
  intro Q g sk few; exact Plan.sound g sk few plan3 (by decide +kernel)
def k4 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 27, 101]
private def plan4 : Plan := ⟨27,615,[101, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c4 : EFLM30Two.Reserve.Sol k4 := by
  intro Q g sk few; exact Plan.sound g sk few plan4 (by decide +kernel)
def k5 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 43, 85]
private def plan5 : Plan := ⟨43,599,[85, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c5 : EFLM30Two.Reserve.Sol k5 := by
  intro Q g sk few; exact Plan.sound g sk few plan5 (by decide +kernel)
def k6 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 75, 53]
private def plan6 : Plan := ⟨75,567,[53, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c6 : EFLM30Two.Reserve.Sol k6 := by
  intro Q g sk few; exact Plan.sound g sk few plan6 (by decide +kernel)
def k7 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 51, 77]
private def plan7 : Plan := ⟨51,591,[77, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c7 : EFLM30Two.Reserve.Sol k7 := by
  intro Q g sk few; exact Plan.sound g sk few plan7 (by decide +kernel)
def k8 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 83, 45]
private def plan8 : Plan := ⟨83,559,[45, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c8 : EFLM30Two.Reserve.Sol k8 := by
  intro Q g sk few; exact Plan.sound g sk few plan8 (by decide +kernel)
def k9 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 99, 29]
private def plan9 : Plan := ⟨99,543,[29, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c9 : EFLM30Two.Reserve.Sol k9 := by
  intro Q g sk few; exact Plan.sound g sk few plan9 (by decide +kernel)
def k10 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 142, 240]
private def plan10 : Plan := ⟨142,754,[240, 514],[(0,7),(0,8),(7,8),(4,9),(2,9),(3,9),(5,9),(6,9)]⟩
theorem c10 : EFLM30Two.Reserve.Sol k10 := by
  intro Q g sk few; exact Plan.sound g sk few plan10 (by decide +kernel)
def k11 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 270, 368]
private def plan11 : Plan := ⟨270,882,[368, 514],[(0,7),(0,8),(7,8),(4,9),(2,9),(3,9),(5,9),(6,9)]⟩
theorem c11 : EFLM30Two.Reserve.Sol k11 := by
  intro Q g sk few; exact Plan.sound g sk few plan11 (by decide +kernel)
def k12 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 1038, 1136]
private def plan12 : Plan := ⟨1038,1650,[1136, 514],[(0,7),(0,8),(7,8),(4,9),(2,9),(3,9),(5,9),(6,9)]⟩
theorem c12 : EFLM30Two.Reserve.Sol k12 := by
  intro Q g sk few; exact Plan.sound g sk few plan12 (by decide +kernel)
def k13 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 2062, 2160]
private def plan13 : Plan := ⟨2062,2674,[2160, 514],[(0,7),(0,8),(7,8),(4,9),(2,9),(3,9),(5,9),(6,9)]⟩
theorem c13 : EFLM30Two.Reserve.Sol k13 := by
  intro Q g sk few; exact Plan.sound g sk few plan13 (by decide +kernel)
def k14 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 4110, 4208]
private def plan14 : Plan := ⟨4110,4722,[4208, 514],[(0,7),(0,8),(7,8),(4,9),(2,9),(3,9),(5,9),(6,9)]⟩
theorem c14 : EFLM30Two.Reserve.Sol k14 := by
  intro Q g sk few; exact Plan.sound g sk few plan14 (by decide +kernel)
def k15 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 150, 232]
private def plan15 : Plan := ⟨150,746,[232, 514],[(0,7),(0,8),(7,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c15 : EFLM30Two.Reserve.Sol k15 := by
  intro Q g sk few; exact Plan.sound g sk few plan15 (by decide +kernel)
def k16 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 278, 360]
private def plan16 : Plan := ⟨278,874,[360, 514],[(0,7),(0,8),(7,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c16 : EFLM30Two.Reserve.Sol k16 := by
  intro Q g sk few; exact Plan.sound g sk few plan16 (by decide +kernel)
def k17 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 1046, 1128]
private def plan17 : Plan := ⟨1046,1642,[1128, 514],[(0,7),(0,8),(7,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c17 : EFLM30Two.Reserve.Sol k17 := by
  intro Q g sk few; exact Plan.sound g sk few plan17 (by decide +kernel)
def k18 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 2070, 2152]
private def plan18 : Plan := ⟨2070,2666,[2152, 514],[(0,7),(0,8),(7,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c18 : EFLM30Two.Reserve.Sol k18 := by
  intro Q g sk few; exact Plan.sound g sk few plan18 (by decide +kernel)
def k19 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 4118, 4200]
private def plan19 : Plan := ⟨4118,4714,[4200, 514],[(0,7),(0,8),(7,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c19 : EFLM30Two.Reserve.Sol k19 := by
  intro Q g sk few; exact Plan.sound g sk few plan19 (by decide +kernel)
def k20 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 166, 216]
private def plan20 : Plan := ⟨166,730,[216, 514],[(0,7),(0,8),(7,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c20 : EFLM30Two.Reserve.Sol k20 := by
  intro Q g sk few; exact Plan.sound g sk few plan20 (by decide +kernel)
def k21 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 294, 344]
private def plan21 : Plan := ⟨294,858,[344, 514],[(0,7),(0,8),(7,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c21 : EFLM30Two.Reserve.Sol k21 := by
  intro Q g sk few; exact Plan.sound g sk few plan21 (by decide +kernel)
def k22 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 1062, 1112]
private def plan22 : Plan := ⟨1062,1626,[1112, 514],[(0,7),(0,8),(7,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c22 : EFLM30Two.Reserve.Sol k22 := by
  intro Q g sk few; exact Plan.sound g sk few plan22 (by decide +kernel)
def k23 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 2086, 2136]
private def plan23 : Plan := ⟨2086,2650,[2136, 514],[(0,7),(0,8),(7,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c23 : EFLM30Two.Reserve.Sol k23 := by
  intro Q g sk few; exact Plan.sound g sk few plan23 (by decide +kernel)
def k24 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 4134, 4184]
private def plan24 : Plan := ⟨4134,4698,[4184, 514],[(0,7),(0,8),(7,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c24 : EFLM30Two.Reserve.Sol k24 := by
  intro Q g sk few; exact Plan.sound g sk few plan24 (by decide +kernel)
def k25 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 198, 184]
private def plan25 : Plan := ⟨198,698,[184, 514],[(0,7),(0,8),(7,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c25 : EFLM30Two.Reserve.Sol k25 := by
  intro Q g sk few; exact Plan.sound g sk few plan25 (by decide +kernel)
def k26 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 326, 312]
private def plan26 : Plan := ⟨326,826,[312, 514],[(0,7),(0,8),(7,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c26 : EFLM30Two.Reserve.Sol k26 := by
  intro Q g sk few; exact Plan.sound g sk few plan26 (by decide +kernel)
def k27 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 1094, 1080]
private def plan27 : Plan := ⟨1094,1594,[1080, 514],[(0,7),(0,8),(7,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c27 : EFLM30Two.Reserve.Sol k27 := by
  intro Q g sk few; exact Plan.sound g sk few plan27 (by decide +kernel)
def k28 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 2118, 2104]
private def plan28 : Plan := ⟨2118,2618,[2104, 514],[(0,7),(0,8),(7,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c28 : EFLM30Two.Reserve.Sol k28 := by
  intro Q g sk few; exact Plan.sound g sk few plan28 (by decide +kernel)
def k29 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 4166, 4152]
private def plan29 : Plan := ⟨4166,4666,[4152, 514],[(0,7),(0,8),(7,8),(3,9),(2,9),(4,9),(5,9),(6,9)]⟩
theorem c29 : EFLM30Two.Reserve.Sol k29 := by
  intro Q g sk few; exact Plan.sound g sk few plan29 (by decide +kernel)
def k30 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 154, 228]
private def plan30 : Plan := ⟨154,742,[228, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c30 : EFLM30Two.Reserve.Sol k30 := by
  intro Q g sk few; exact Plan.sound g sk few plan30 (by decide +kernel)
def k31 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 282, 356]
private def plan31 : Plan := ⟨282,870,[356, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c31 : EFLM30Two.Reserve.Sol k31 := by
  intro Q g sk few; exact Plan.sound g sk few plan31 (by decide +kernel)
def k32 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 1050, 1124]
private def plan32 : Plan := ⟨1050,1638,[1124, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c32 : EFLM30Two.Reserve.Sol k32 := by
  intro Q g sk few; exact Plan.sound g sk few plan32 (by decide +kernel)
def k33 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 2074, 2148]
private def plan33 : Plan := ⟨2074,2662,[2148, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c33 : EFLM30Two.Reserve.Sol k33 := by
  intro Q g sk few; exact Plan.sound g sk few plan33 (by decide +kernel)
def k34 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 4122, 4196]
private def plan34 : Plan := ⟨4122,4710,[4196, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c34 : EFLM30Two.Reserve.Sol k34 := by
  intro Q g sk few; exact Plan.sound g sk few plan34 (by decide +kernel)
def k35 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 170, 212]
private def plan35 : Plan := ⟨170,726,[212, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c35 : EFLM30Two.Reserve.Sol k35 := by
  intro Q g sk few; exact Plan.sound g sk few plan35 (by decide +kernel)
def k36 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 298, 340]
private def plan36 : Plan := ⟨298,854,[340, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c36 : EFLM30Two.Reserve.Sol k36 := by
  intro Q g sk few; exact Plan.sound g sk few plan36 (by decide +kernel)
def k37 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 1066, 1108]
private def plan37 : Plan := ⟨1066,1622,[1108, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c37 : EFLM30Two.Reserve.Sol k37 := by
  intro Q g sk few; exact Plan.sound g sk few plan37 (by decide +kernel)
def k38 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 2090, 2132]
private def plan38 : Plan := ⟨2090,2646,[2132, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c38 : EFLM30Two.Reserve.Sol k38 := by
  intro Q g sk few; exact Plan.sound g sk few plan38 (by decide +kernel)
def k39 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 4138, 4180]
private def plan39 : Plan := ⟨4138,4694,[4180, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c39 : EFLM30Two.Reserve.Sol k39 := by
  intro Q g sk few; exact Plan.sound g sk few plan39 (by decide +kernel)
def k40 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 202, 180]
private def plan40 : Plan := ⟨202,694,[180, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c40 : EFLM30Two.Reserve.Sol k40 := by
  intro Q g sk few; exact Plan.sound g sk few plan40 (by decide +kernel)
def k41 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 330, 308]
private def plan41 : Plan := ⟨330,822,[308, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c41 : EFLM30Two.Reserve.Sol k41 := by
  intro Q g sk few; exact Plan.sound g sk few plan41 (by decide +kernel)
def k42 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 1098, 1076]
private def plan42 : Plan := ⟨1098,1590,[1076, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c42 : EFLM30Two.Reserve.Sol k42 := by
  intro Q g sk few; exact Plan.sound g sk few plan42 (by decide +kernel)
def k43 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 2122, 2100]
private def plan43 : Plan := ⟨2122,2614,[2100, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c43 : EFLM30Two.Reserve.Sol k43 := by
  intro Q g sk few; exact Plan.sound g sk few plan43 (by decide +kernel)
def k44 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 4170, 4148]
private def plan44 : Plan := ⟨4170,4662,[4148, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c44 : EFLM30Two.Reserve.Sol k44 := by
  intro Q g sk few; exact Plan.sound g sk few plan44 (by decide +kernel)
def k45 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 178, 204]
private def plan45 : Plan := ⟨178,718,[204, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c45 : EFLM30Two.Reserve.Sol k45 := by
  intro Q g sk few; exact Plan.sound g sk few plan45 (by decide +kernel)
def k46 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 306, 332]
private def plan46 : Plan := ⟨306,846,[332, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c46 : EFLM30Two.Reserve.Sol k46 := by
  intro Q g sk few; exact Plan.sound g sk few plan46 (by decide +kernel)
def k47 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 1074, 1100]
private def plan47 : Plan := ⟨1074,1614,[1100, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c47 : EFLM30Two.Reserve.Sol k47 := by
  intro Q g sk few; exact Plan.sound g sk few plan47 (by decide +kernel)
def k48 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 2098, 2124]
private def plan48 : Plan := ⟨2098,2638,[2124, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c48 : EFLM30Two.Reserve.Sol k48 := by
  intro Q g sk few; exact Plan.sound g sk few plan48 (by decide +kernel)
def k49 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 4146, 4172]
private def plan49 : Plan := ⟨4146,4686,[4172, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c49 : EFLM30Two.Reserve.Sol k49 := by
  intro Q g sk few; exact Plan.sound g sk few plan49 (by decide +kernel)
def k50 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 210, 172]
private def plan50 : Plan := ⟨210,686,[172, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c50 : EFLM30Two.Reserve.Sol k50 := by
  intro Q g sk few; exact Plan.sound g sk few plan50 (by decide +kernel)
def k51 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 338, 300]
private def plan51 : Plan := ⟨338,814,[300, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c51 : EFLM30Two.Reserve.Sol k51 := by
  intro Q g sk few; exact Plan.sound g sk few plan51 (by decide +kernel)
def k52 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 1106, 1068]
private def plan52 : Plan := ⟨1106,1582,[1068, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c52 : EFLM30Two.Reserve.Sol k52 := by
  intro Q g sk few; exact Plan.sound g sk few plan52 (by decide +kernel)
def k53 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 2130, 2092]
private def plan53 : Plan := ⟨2130,2606,[2092, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c53 : EFLM30Two.Reserve.Sol k53 := by
  intro Q g sk few; exact Plan.sound g sk few plan53 (by decide +kernel)
def k54 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 4178, 4140]
private def plan54 : Plan := ⟨4178,4654,[4140, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c54 : EFLM30Two.Reserve.Sol k54 := by
  intro Q g sk few; exact Plan.sound g sk few plan54 (by decide +kernel)
def k55 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 226, 156]
private def plan55 : Plan := ⟨226,670,[156, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c55 : EFLM30Two.Reserve.Sol k55 := by
  intro Q g sk few; exact Plan.sound g sk few plan55 (by decide +kernel)
def k56 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 354, 284]
private def plan56 : Plan := ⟨354,798,[284, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c56 : EFLM30Two.Reserve.Sol k56 := by
  intro Q g sk few; exact Plan.sound g sk few plan56 (by decide +kernel)
def k57 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 1122, 1052]
private def plan57 : Plan := ⟨1122,1566,[1052, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c57 : EFLM30Two.Reserve.Sol k57 := by
  intro Q g sk few; exact Plan.sound g sk few plan57 (by decide +kernel)
def k58 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 2146, 2076]
private def plan58 : Plan := ⟨2146,2590,[2076, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c58 : EFLM30Two.Reserve.Sol k58 := by
  intro Q g sk few; exact Plan.sound g sk few plan58 (by decide +kernel)
def k59 : List Nat := [129, 257, 384, 514, 516, 520, 528, 544, 576, 4194, 4124]
private def plan59 : Plan := ⟨4194,4638,[4124, 514],[(0,7),(0,8),(7,8),(2,9),(3,9),(4,9),(5,9),(6,9)]⟩
theorem c59 : EFLM30Two.Reserve.Sol k59 := by
  intro Q g sk few; exact Plan.sound g sk few plan59 (by decide +kernel)
def models : List (List Nat) := [k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12,k13,k14,k15,k16,k17,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27,k28,k29,k30,k31,k32,k33,k34,k35,k36,k37,k38,k39,k40,k41,k42,k43,k44,k45,k46,k47,k48,k49,k50,k51,k52,k53,k54,k55,k56,k57,k58,k59]
theorem all_models : ∀ k ∈ models, EFLM30Two.Reserve.Sol k := by
  simp only [models,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,True.intro⟩
end EFLM30Two.P13
