module
public import EFL13.M30Two.Hard
public import EFL13.M30Two.Impossible
public import EFL13.M31One.Check
public import EFL13.R6.Brug
@[expose] public section
namespace EFLM30Two.Transport
open Finset EFL13Geometry EFL13Completion EFL13RankSixCatalogue
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def Sol (K : List Nat) := ∀ Q : Family, EFLLeeg15.Lineair Q →
  Q.filter (fun L => L.card ≠ 3) = EFLLeeg15.sk K → Colorable Q
theorem lift {K T : List Nat} (p : Equiv.Perm (Fin 13)) (eq : permFamily p (EFLLeeg15.sk K) = EFLLeeg15.sk T)
    (ok : Sol T) : Sol K := by
  intro Q g fixed
  have sp := EFL13R6Brug.space_perm p (show LL.Space Q from ⟨g.size,g.linear,g.cover⟩)
  apply colorable_of_permFamily p
  apply ok _ ⟨sp.size,sp.linear,sp.complete⟩
  rw [EFLM31One.perm_filter p Q (· ≠ 3),fixed,eq]
theorem ok0 : Sol Hard.fixed := fun _ g h => Hard.colorable g h
theorem ok40 : Sol impossibleSkel := fun _ g h => (impossible g h).elim
def s0 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 526, 624]
theorem c0 : Sol s0 := lift ((Equiv.refl (Fin 13))) (by decide +kernel) ok0
def s1 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 1038, 1136]
theorem c1 : Sol s1 := lift (((Equiv.refl (Fin 13)).trans (Equiv.swap 9 10))) (by decide +kernel) ok0
def s2 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 2062, 2160]
theorem c2 : Sol s2 := lift ((((Equiv.refl (Fin 13)).trans (Equiv.swap 9 10)).trans (Equiv.swap 9 11))) (by decide +kernel) ok0
def s3 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 4110, 4208]
theorem c3 : Sol s3 := lift (((((Equiv.refl (Fin 13)).trans (Equiv.swap 9 10)).trans (Equiv.swap 9 11)).trans (Equiv.swap 9 12))) (by decide +kernel) ok0
def s4 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 534, 616]
theorem c4 : Sol s4 := lift (((Equiv.refl (Fin 13)).trans (Equiv.swap 3 4))) (by decide +kernel) ok0
def s5 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 1046, 1128]
theorem c5 : Sol s5 := lift ((((Equiv.refl (Fin 13)).trans (Equiv.swap 3 4)).trans (Equiv.swap 9 10))) (by decide +kernel) ok0
def s6 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 2070, 2152]
theorem c6 : Sol s6 := lift (((((Equiv.refl (Fin 13)).trans (Equiv.swap 3 4)).trans (Equiv.swap 9 10)).trans (Equiv.swap 9 11))) (by decide +kernel) ok0
def s7 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 4118, 4200]
theorem c7 : Sol s7 := lift ((((((Equiv.refl (Fin 13)).trans (Equiv.swap 3 4)).trans (Equiv.swap 9 10)).trans (Equiv.swap 9 11)).trans (Equiv.swap 9 12))) (by decide +kernel) ok0
def s8 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 550, 600]
theorem c8 : Sol s8 := lift ((((Equiv.refl (Fin 13)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5))) (by decide +kernel) ok0
def s9 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 1062, 1112]
theorem c9 : Sol s9 := lift (((((Equiv.refl (Fin 13)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 9 10))) (by decide +kernel) ok0
def s10 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 2086, 2136]
theorem c10 : Sol s10 := lift ((((((Equiv.refl (Fin 13)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 9 10)).trans (Equiv.swap 9 11))) (by decide +kernel) ok0
def s11 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 4134, 4184]
theorem c11 : Sol s11 := lift (((((((Equiv.refl (Fin 13)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 9 10)).trans (Equiv.swap 9 11)).trans (Equiv.swap 9 12))) (by decide +kernel) ok0
def s12 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 582, 568]
theorem c12 : Sol s12 := lift (((((Equiv.refl (Fin 13)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 3 6))) (by decide +kernel) ok0
def s13 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 1094, 1080]
theorem c13 : Sol s13 := lift ((((((Equiv.refl (Fin 13)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 9 10))) (by decide +kernel) ok0
def s14 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 2118, 2104]
theorem c14 : Sol s14 := lift (((((((Equiv.refl (Fin 13)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 9 10)).trans (Equiv.swap 9 11))) (by decide +kernel) ok0
def s15 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 4166, 4152]
theorem c15 : Sol s15 := lift ((((((((Equiv.refl (Fin 13)).trans (Equiv.swap 3 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 9 10)).trans (Equiv.swap 9 11)).trans (Equiv.swap 9 12))) (by decide +kernel) ok0
def s16 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 538, 612]
theorem c16 : Sol s16 := lift ((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2))) (by decide +kernel) ok0
def s17 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 1050, 1124]
theorem c17 : Sol s17 := lift (((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)).trans (Equiv.swap 9 10))) (by decide +kernel) ok0
def s18 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 2074, 2148]
theorem c18 : Sol s18 := lift ((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)).trans (Equiv.swap 9 10)).trans (Equiv.swap 9 11))) (by decide +kernel) ok0
def s19 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 4122, 4196]
theorem c19 : Sol s19 := lift (((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)).trans (Equiv.swap 9 10)).trans (Equiv.swap 9 11)).trans (Equiv.swap 9 12))) (by decide +kernel) ok0
def s20 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 554, 596]
theorem c20 : Sol s20 := lift (((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)).trans (Equiv.swap 3 5))) (by decide +kernel) ok0
def s21 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 1066, 1108]
theorem c21 : Sol s21 := lift ((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)).trans (Equiv.swap 3 5)).trans (Equiv.swap 9 10))) (by decide +kernel) ok0
def s22 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 2090, 2132]
theorem c22 : Sol s22 := lift (((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)).trans (Equiv.swap 3 5)).trans (Equiv.swap 9 10)).trans (Equiv.swap 9 11))) (by decide +kernel) ok0
def s23 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 4138, 4180]
theorem c23 : Sol s23 := lift ((((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)).trans (Equiv.swap 3 5)).trans (Equiv.swap 9 10)).trans (Equiv.swap 9 11)).trans (Equiv.swap 9 12))) (by decide +kernel) ok0
def s24 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 586, 564]
theorem c24 : Sol s24 := lift ((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)).trans (Equiv.swap 3 5)).trans (Equiv.swap 3 6))) (by decide +kernel) ok0
def s25 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 1098, 1076]
theorem c25 : Sol s25 := lift (((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)).trans (Equiv.swap 3 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 9 10))) (by decide +kernel) ok0
def s26 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 2122, 2100]
theorem c26 : Sol s26 := lift ((((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)).trans (Equiv.swap 3 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 9 10)).trans (Equiv.swap 9 11))) (by decide +kernel) ok0
def s27 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 4170, 4148]
theorem c27 : Sol s27 := lift (((((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 2)).trans (Equiv.swap 3 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 9 10)).trans (Equiv.swap 9 11)).trans (Equiv.swap 9 12))) (by decide +kernel) ok0
def s28 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 562, 588]
theorem c28 : Sol s28 := lift ((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5))) (by decide +kernel) ok0
def s29 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 1074, 1100]
theorem c29 : Sol s29 := lift (((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 9 10))) (by decide +kernel) ok0
def s30 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 2098, 2124]
theorem c30 : Sol s30 := lift ((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 9 10)).trans (Equiv.swap 9 11))) (by decide +kernel) ok0
def s31 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 4146, 4172]
theorem c31 : Sol s31 := lift (((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 9 10)).trans (Equiv.swap 9 11)).trans (Equiv.swap 9 12))) (by decide +kernel) ok0
def s32 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 594, 556]
theorem c32 : Sol s32 := lift (((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 3 6))) (by decide +kernel) ok0
def s33 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 1106, 1068]
theorem c33 : Sol s33 := lift ((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 9 10))) (by decide +kernel) ok0
def s34 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 2130, 2092]
theorem c34 : Sol s34 := lift (((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 9 10)).trans (Equiv.swap 9 11))) (by decide +kernel) ok0
def s35 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 4178, 4140]
theorem c35 : Sol s35 := lift ((((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 9 10)).trans (Equiv.swap 9 11)).trans (Equiv.swap 9 12))) (by decide +kernel) ok0
def s36 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 610, 540]
theorem c36 : Sol s36 := lift ((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 2))) (by decide +kernel) ok0
def s37 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 1122, 1052]
theorem c37 : Sol s37 := lift (((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 2)).trans (Equiv.swap 9 10))) (by decide +kernel) ok0
def s38 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 2146, 2076]
theorem c38 : Sol s38 := lift ((((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 2)).trans (Equiv.swap 9 10)).trans (Equiv.swap 9 11))) (by decide +kernel) ok0
def s39 : List Nat := [129, 257, 258, 260, 264, 272, 288, 320, 384, 4194, 4124]
theorem c39 : Sol s39 := lift (((((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 2)).trans (Equiv.swap 9 10)).trans (Equiv.swap 9 11)).trans (Equiv.swap 9 12))) (by decide +kernel) ok0
def s40 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 30, 480]
theorem c40 : Sol s40 := lift ((Equiv.refl (Fin 13))) (by decide +kernel) ok40
def s41 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 46, 464]
theorem c41 : Sol s41 := lift (((Equiv.refl (Fin 13)).trans (Equiv.swap 4 5))) (by decide +kernel) ok40
def s42 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 78, 432]
theorem c42 : Sol s42 := lift ((((Equiv.refl (Fin 13)).trans (Equiv.swap 4 5)).trans (Equiv.swap 4 6))) (by decide +kernel) ok40
def s43 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 142, 368]
theorem c43 : Sol s43 := lift (((((Equiv.refl (Fin 13)).trans (Equiv.swap 4 5)).trans (Equiv.swap 4 6)).trans (Equiv.swap 4 7))) (by decide +kernel) ok40
def s44 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 270, 240]
theorem c44 : Sol s44 := lift ((((((((Equiv.refl (Fin 13)).trans (Equiv.swap 1 5)).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 7)).trans (Equiv.swap 4 1)).trans (Equiv.swap 4 2)).trans (Equiv.swap 4 3))) (by decide +kernel) ok40
def s45 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 54, 456]
theorem c45 : Sol s45 := lift ((((Equiv.refl (Fin 13)).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 3))) (by decide +kernel) ok40
def s46 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 86, 424]
theorem c46 : Sol s46 := lift (((((Equiv.refl (Fin 13)).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 3)).trans (Equiv.swap 4 6))) (by decide +kernel) ok40
def s47 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 150, 360]
theorem c47 : Sol s47 := lift ((((((Equiv.refl (Fin 13)).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 3)).trans (Equiv.swap 4 6)).trans (Equiv.swap 4 7))) (by decide +kernel) ok40
def s48 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 278, 232]
theorem c48 : Sol s48 := lift (((((((Equiv.refl (Fin 13)).trans (Equiv.swap 1 5)).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 1)).trans (Equiv.swap 4 7)).trans (Equiv.swap 3 2))) (by decide +kernel) ok40
def s49 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 102, 408]
theorem c49 : Sol s49 := lift ((((Equiv.refl (Fin 13)).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 6))) (by decide +kernel) ok40
def s50 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 166, 344]
theorem c50 : Sol s50 := lift (((((Equiv.refl (Fin 13)).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 6)).trans (Equiv.swap 4 7))) (by decide +kernel) ok40
def s51 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 294, 216]
theorem c51 : Sol s51 := lift ((((((((Equiv.refl (Fin 13)).trans (Equiv.swap 1 5)).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 1)).trans (Equiv.swap 4 2)).trans (Equiv.swap 3 7)).trans (Equiv.swap 4 3))) (by decide +kernel) ok40
def s52 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 198, 312]
theorem c52 : Sol s52 := lift ((((((Equiv.refl (Fin 13)).trans (Equiv.swap 3 5)).trans (Equiv.swap 4 6)).trans (Equiv.swap 3 7)).trans (Equiv.swap 4 3))) (by decide +kernel) ok40
def s53 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 326, 184]
theorem c53 : Sol s53 := lift (((((((Equiv.refl (Fin 13)).trans (Equiv.swap 1 5)).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 1)).trans (Equiv.swap 4 2)).trans (Equiv.swap 4 7))) (by decide +kernel) ok40
def s54 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 390, 120]
theorem c54 : Sol s54 := lift ((((((Equiv.refl (Fin 13)).trans (Equiv.swap 1 5)).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 1)).trans (Equiv.swap 4 2))) (by decide +kernel) ok40
def s55 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 58, 452]
theorem c55 : Sol s55 := lift (((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3))) (by decide +kernel) ok40
def s56 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 90, 420]
theorem c56 : Sol s56 := lift ((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)).trans (Equiv.swap 4 6))) (by decide +kernel) ok40
def s57 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 154, 356]
theorem c57 : Sol s57 := lift (((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)).trans (Equiv.swap 4 6)).trans (Equiv.swap 4 7))) (by decide +kernel) ok40
def s58 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 282, 228]
theorem c58 : Sol s58 := lift ((((((Equiv.refl (Fin 13)).trans (Equiv.swap 1 5)).trans (Equiv.swap 2 1)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 7))) (by decide +kernel) ok40
def s59 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 106, 404]
theorem c59 : Sol s59 := lift (((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 6))) (by decide +kernel) ok40
def s60 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 170, 340]
theorem c60 : Sol s60 := lift ((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 6)).trans (Equiv.swap 4 7))) (by decide +kernel) ok40
def s61 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 298, 212]
theorem c61 : Sol s61 := lift (((((((Equiv.refl (Fin 13)).trans (Equiv.swap 1 5)).trans (Equiv.swap 2 1)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 4 7))) (by decide +kernel) ok40
def s62 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 202, 308]
theorem c62 : Sol s62 := lift (((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 6)).trans (Equiv.swap 3 7)).trans (Equiv.swap 4 3))) (by decide +kernel) ok40
def s63 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 330, 180]
theorem c63 : Sol s63 := lift ((((((((Equiv.refl (Fin 13)).trans (Equiv.swap 1 5)).trans (Equiv.swap 2 1)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 4 3)).trans (Equiv.swap 4 7))) (by decide +kernel) ok40
def s64 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 394, 116]
theorem c64 : Sol s64 := lift (((((((Equiv.refl (Fin 13)).trans (Equiv.swap 1 5)).trans (Equiv.swap 2 1)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 4 3))) (by decide +kernel) ok40
def s65 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 114, 396]
theorem c65 : Sol s65 := lift ((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 4 3))) (by decide +kernel) ok40
def s66 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 178, 332]
theorem c66 : Sol s66 := lift (((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 4 3)).trans (Equiv.swap 4 7))) (by decide +kernel) ok40
def s67 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 306, 204]
theorem c67 : Sol s67 := lift ((((((((Equiv.refl (Fin 13)).trans (Equiv.swap 1 5)).trans (Equiv.swap 2 1)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 6)).trans (Equiv.swap 3 7)).trans (Equiv.swap 4 3))) (by decide +kernel) ok40
def s68 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 210, 300]
theorem c68 : Sol s68 := lift ((((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 2)).trans (Equiv.swap 4 7))) (by decide +kernel) ok40
def s69 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 338, 172]
theorem c69 : Sol s69 := lift (((((((Equiv.refl (Fin 13)).trans (Equiv.swap 1 5)).trans (Equiv.swap 2 1)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 6)).trans (Equiv.swap 4 7))) (by decide +kernel) ok40
def s70 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 402, 108]
theorem c70 : Sol s70 := lift ((((((Equiv.refl (Fin 13)).trans (Equiv.swap 1 5)).trans (Equiv.swap 2 1)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 6))) (by decide +kernel) ok40
def s71 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 226, 284]
theorem c71 : Sol s71 := lift (((((Equiv.refl (Fin 13)).trans (Equiv.swap 2 5)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 7))) (by decide +kernel) ok40
def s72 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 354, 156]
theorem c72 : Sol s72 := lift ((((((((Equiv.refl (Fin 13)).trans (Equiv.swap 1 5)).trans (Equiv.swap 2 1)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)).trans (Equiv.swap 4 6)).trans (Equiv.swap 4 7))) (by decide +kernel) ok40
def s73 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 418, 92]
theorem c73 : Sol s73 := lift (((((((Equiv.refl (Fin 13)).trans (Equiv.swap 1 5)).trans (Equiv.swap 2 1)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3)).trans (Equiv.swap 4 6))) (by decide +kernel) ok40
def s74 : List Nat := [257, 513, 514, 516, 520, 528, 544, 576, 640, 450, 60]
theorem c74 : Sol s74 := lift ((((((Equiv.refl (Fin 13)).trans (Equiv.swap 1 5)).trans (Equiv.swap 2 1)).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 3))) (by decide +kernel) ok40
def skeletons := [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74]
theorem all75 : ∀ s ∈ skeletons, Sol s := by
  simp only [skeletons,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,True.intro⟩
end EFLM30Two.Transport
