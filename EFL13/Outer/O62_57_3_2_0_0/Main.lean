module
public import EFL13.Outer.OuterFinal
public import EFL13.Outer.O62_57_3_2_0_0.T0
public import EFL13.Outer.O62_57_3_2_0_0.T1
public import EFL13.Outer.O62_57_3_2_0_0.T2
public import EFL13.Outer.O62_57_3_2_0_0.T3
public import EFL13.Outer.O62_57_3_2_0_0.T4
public import EFL13.Outer.O62_57_3_2_0_0.T5
public import EFL13.Outer.O62_57_3_2_0_0.K0_0
public import EFL13.Outer.O62_57_3_2_0_0.K1_0
public import EFL13.Outer.O62_57_3_2_0_0.K2_0
public import EFL13.Outer.O62_57_3_2_0_0.K3_0
public import EFL13.Outer.O62_57_3_2_0_0.K4_0
public import EFL13.Outer.O62_57_3_2_0_0.K4_1
public import EFL13.Outer.O62_57_3_2_0_0.K5_0
@[expose] public section
namespace EFLOuter.O62_57_3_2_0_0
open EFLOuter

open EFL13Geometry

def lens : List ℕ := [4, 4, 3, 3, 3]
def T : ℕ → Tab
  | 0 => T0
  | 1 => T1
  | 2 => T2
  | 3 => T3
  | 4 => T4
  | _ => T5
theorem level0 : T0.all (parentOK T1 4) = true := by
  simp only [T0, k0_0]
theorem level1 : T1.all (parentOK T2 4) = true := by
  simp only [T1, k1_0]
theorem level2 : T2.all (parentOK T3 3) = true := by
  simp only [T2, k2_0]
theorem level3 : T3.all (parentOK T4 3) = true := by
  simp only [T3, k3_0]
theorem level4 : T4.all (parentOK T5 3) = true := by
  simp only [T4, Tab.all, k4_0, k4_1, Bool.and_self]
theorem level5 : T5.all finalOK = true := by
  simp only [T5, k5_0]
theorem levels : ∀ i (h : i < lens.length), (T i).all (parentOK (T (i + 1)) lens[i]) = true := by
  intro i h
  change i < 5 at h
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
  · exact level0
  · exact level1
  · exact level2
  · exact level3
  · exact level4

end EFLOuter.O62_57_3_2_0_0

namespace EFLOuter
open EFL13Geometry

/-- Every linear family of lines of at least two points on thirteen points with the long-line
profile (a3,a4,a5,a6) = (3,2,0,0) and no longer line is thirteen-colourable. -/
theorem color_62_57_3_2 (Q : Finset (Finset (Fin 13))) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (h3 : count Q 3 = 3) (h4 : count Q 4 = 2) (h5 : count Q 5 = 0)
    (h6 : count Q 6 = 0) (cap : ∀ L ∈ Q, L.card ≤ 6) : EFL13Completion.Colorable Q :=
  colour_of_catalogue O62_57_3_2_0_0.lens O62_57_3_2_0_0.T (by decide) rfl O62_57_3_2_0_0.levels O62_57_3_2_0_0.level5 Q size linear
    (counts_of cap (h3.trans (by decide)) (h4.trans (by decide)) (h5.trans (by decide))
      (h6.trans (by decide)) (by decide))

/-- The same statement in the form of the `outer` hypothesis: complete, with 62 lines. -/
theorem color_62_57_3_2_complete (Q : Finset (Finset (Fin 13))) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (_cover : Covers Q) (_h2 : count Q 2 = 57) (h3 : count Q 3 = 3)
    (h4 : count Q 4 = 2) (h5 : count Q 5 = 0) (h6 : count Q 6 = 0)
    (cap : ∀ L ∈ Q, L.card ≤ 6) : EFL13Completion.Colorable Q :=
  color_62_57_3_2 Q size linear h3 h4 h5 h6 cap

#check @color_62_57_3_2
#check @color_62_57_3_2_complete
end EFLOuter
