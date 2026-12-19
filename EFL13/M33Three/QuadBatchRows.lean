module
public import EFL13.M33Three.QuadBatchTypes
public import EFL13.M33Three.QuadFortyFourRow
public import EFL13.M33Three.QuadFortyEightPaschRow
public import EFL13.M33Three.QuadFiftyRow
public import EFL13.M33Three.QuadFiftyTwoCycleRow
public import EFL13.M33Three.QuadFiftyFourPaschRow
public import EFL13.M33Three.QuadSixABRow
@[expose] public section
namespace EFLTwoQuadTypes.Batch
open EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Stars Actual
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def Through (n : Nat) : Prop :=
  ∀ {Q : Family}, (∀ L ∈ Q, 2 ≤ L.card) → (∀ L ∈ Q, L.card ≤ 4) →
    Linear Q → Covers Q → Q.card ≤ n → count Q 4 = 2 → Colorable Q
theorem cover44 (s0 : Set0) (s44 : Set44) : Through 44 := by
  intro Q sz cap lin cov lines two
  apply through_44_boundary sz cap lin cov lines two s0.proof0
  · have sub : (FortyFour.highTargets).all ([[15, 120, 6272, 1664, 448, 164, 129, 130, 136, 144], [15, 120, 6272, 1664, 392, 196, 129, 130, 144, 160], [15, 120, 6272, 1664, 196, 162, 129, 136, 144, 384], [15, 120, 6272, 1156, 642, 193, 136, 144, 160, 384], [15, 120, 6272, 1156, 704, 162, 129, 136, 144, 384], [15, 120, 6272, 1156, 648, 194, 129, 144, 160, 384], [15, 120, 6272, 1156, 194, 161, 136, 144, 384, 640], [15, 120, 6272, 1160, 196, 162, 129, 144, 384, 640], [15, 120, 6272, 196, 162, 145, 136, 384, 640, 1152], [15, 120, 4228, 2178, 1153, 648, 144, 160, 192, 384], [15, 120, 4228, 2178, 1216, 672, 129, 136, 144, 384], [15, 120, 4228, 2178, 1216, 161, 136, 144, 384, 640], [15, 120, 4228, 2178, 1160, 193, 144, 160, 384, 640], [15, 120, 4228, 2240, 1184, 656, 129, 130, 136, 384], [15, 120, 4228, 2240, 1184, 648, 129, 130, 144, 384], [15, 120, 4228, 2240, 1160, 162, 129, 144, 384, 640], [15, 120, 4228, 2240, 162, 145, 136, 384, 640, 1152], [15, 120, 4228, 2184, 194, 161, 144, 384, 640, 1152], [15, 120, 4232, 196, 162, 145, 384, 640, 1152, 2176], [15, 120, 6272, 1664, 392, 196, 162, 129, 144], [15, 120, 6272, 1156, 642, 448, 161, 136, 144], [15, 120, 6272, 1156, 704, 392, 162, 129, 144], [15, 120, 6272, 1156, 704, 162, 145, 136, 384], [15, 120, 6272, 1156, 648, 194, 161, 144, 384], [15, 120, 6272, 1216, 672, 392, 148, 129, 130], [15, 120, 4228, 2178, 1153, 704, 416, 136, 144], [15, 120, 4228, 2178, 1153, 704, 392, 144, 160], [15, 120, 4228, 2178, 1216, 672, 392, 129, 144], [15, 120, 4228, 2178, 1216, 672, 145, 136, 384], [15, 120, 4228, 2240, 1184, 648, 146, 129, 384], [15, 120, 4228, 2240, 1160, 162, 145, 384, 640], [15, 120, 4228, 2178, 1216, 672, 392, 145]] : List (List Nat)).contains = true := by decide +kernel
    intro m hm
    have H := List.contains_iff_mem.mp (List.all_eq_true.mp sub m hm)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at H
    rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s44.proof0
    · exact s44.proof1
    · exact s0.proof1
    · exact s44.proof2
    · exact s44.proof3
    · exact s44.proof4
    · exact s0.proof2
    · exact s0.proof3
    · exact s0.proof4
    · exact s44.proof5
    · exact s44.proof6
    · exact s44.proof7
    · exact s44.proof8
    · exact s44.proof9
    · exact s44.proof10
    · exact s44.proof11
    · exact s0.proof5
    · exact s0.proof6
    · exact s0.proof7
    · exact s0.proof8
    · exact s0.proof9
    · exact s0.proof10
    · exact s0.proof11
    · exact s0.proof12
    · exact s0.proof13
    · exact s0.proof14
    · exact s0.proof15
    · exact s0.proof16
    · exact s0.proof17
    · exact s0.proof18
    · exact s0.proof19
    · exact s0.proof20
  · have sub : (FortyFour.boundaryTargets).all ([[15, 120, 145, 162, 196, 136, 384, 640, 1152, 2176, 4224], [15, 120, 145, 162, 392, 132, 192, 640, 1152, 2176, 4224], [15, 120, 145, 162, 388, 136, 192, 640, 1152, 2176, 4224], [15, 120, 145, 386, 648, 132, 160, 192, 1152, 2176, 4224], [15, 120, 145, 386, 672, 132, 136, 192, 1152, 2176, 4224], [15, 120, 145, 386, 644, 136, 160, 192, 1152, 2176, 4224], [15, 120, 145, 162, 896, 132, 136, 192, 1152, 2176, 4224]] : List (List Nat)).contains = true := by decide +kernel
    intro m hm
    have H := List.contains_iff_mem.mp (List.all_eq_true.mp sub m hm)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at H
    rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s0.proof21
    · exact s44.proof12
    · exact s44.proof13
    · exact s44.proof14
    · exact s44.proof15
    · exact s44.proof16
    · exact s0.proof22
theorem cover48 (s0 : Set0) (s44 : Set44) (s48 : Set48) : Through 48 := by
  intro Q sz cap lin cov lines two
  apply through_48_pasch sz cap lin cov lines two s0.proof0
  · have sub : (remaining36).all ([[15, 120, 6272, 1664, 448, 164, 129, 130, 136, 144], [15, 120, 6272, 1664, 392, 196, 129, 130, 144, 160], [15, 120, 6272, 1664, 196, 162, 129, 136, 144, 384], [15, 120, 6272, 1156, 642, 385, 136, 144, 160, 192], [15, 120, 6272, 1156, 642, 392, 129, 144, 160, 192], [15, 120, 6272, 1156, 642, 193, 136, 144, 160, 384], [15, 120, 6272, 1156, 704, 416, 129, 130, 136, 144], [15, 120, 6272, 1156, 704, 392, 129, 130, 144, 160], [15, 120, 6272, 1156, 704, 162, 129, 136, 144, 384], [15, 120, 6272, 1156, 648, 194, 129, 144, 160, 384], [15, 120, 6272, 1156, 194, 161, 136, 144, 384, 640], [15, 120, 6272, 1160, 196, 162, 129, 144, 384, 640], [15, 120, 6272, 196, 162, 145, 136, 384, 640, 1152], [15, 120, 4228, 2178, 1153, 648, 144, 160, 192, 384], [15, 120, 4228, 2178, 1216, 672, 129, 136, 144, 384], [15, 120, 4228, 2178, 1216, 161, 136, 144, 384, 640], [15, 120, 4228, 2178, 1160, 193, 144, 160, 384, 640], [15, 120, 4228, 2240, 1184, 656, 129, 130, 136, 384], [15, 120, 4228, 2240, 1184, 648, 129, 130, 144, 384], [15, 120, 4228, 2240, 1160, 162, 129, 144, 384, 640], [15, 120, 4228, 2240, 162, 145, 136, 384, 640, 1152], [15, 120, 4228, 2184, 194, 161, 144, 384, 640, 1152], [15, 120, 4232, 196, 162, 145, 384, 640, 1152, 2176], [15, 120, 6272, 1664, 392, 196, 162, 129, 144], [15, 120, 6272, 1156, 642, 448, 161, 136, 144], [15, 120, 6272, 1156, 704, 392, 162, 129, 144], [15, 120, 6272, 1156, 704, 162, 145, 136, 384], [15, 120, 6272, 1156, 648, 194, 161, 144, 384], [15, 120, 6272, 1216, 672, 392, 148, 129, 130], [15, 120, 4228, 2178, 1153, 704, 416, 136, 144], [15, 120, 4228, 2178, 1153, 704, 392, 144, 160], [15, 120, 4228, 2178, 1216, 672, 392, 129, 144], [15, 120, 4228, 2178, 1216, 672, 145, 136, 384], [15, 120, 4228, 2240, 1184, 648, 146, 129, 384], [15, 120, 4228, 2240, 1160, 162, 145, 384, 640], [15, 120, 4228, 2178, 1216, 672, 392, 145]] : List (List Nat)).contains = true := by decide +kernel
    intro m hm
    have H := List.contains_iff_mem.mp (List.all_eq_true.mp sub m hm)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at H
    rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s44.proof0
    · exact s44.proof1
    · exact s0.proof1
    · exact s48.proof0
    · exact s48.proof1
    · exact s44.proof2
    · exact s48.proof2
    · exact s48.proof3
    · exact s44.proof3
    · exact s44.proof4
    · exact s0.proof2
    · exact s0.proof3
    · exact s0.proof4
    · exact s44.proof5
    · exact s44.proof6
    · exact s44.proof7
    · exact s44.proof8
    · exact s44.proof9
    · exact s44.proof10
    · exact s44.proof11
    · exact s0.proof5
    · exact s0.proof6
    · exact s0.proof7
    · exact s0.proof8
    · exact s0.proof9
    · exact s0.proof10
    · exact s0.proof11
    · exact s0.proof12
    · exact s0.proof13
    · exact s0.proof14
    · exact s0.proof15
    · exact s0.proof16
    · exact s0.proof17
    · exact s0.proof18
    · exact s0.proof19
    · exact s0.proof20
  · have sub : (Balanced.low 11).all ([[15, 120, 145, 162, 132, 136, 192, 384, 640, 1152, 2176, 4224], [15, 120, 145, 162, 196, 136, 384, 640, 1152, 2176, 4224], [15, 120, 145, 162, 392, 132, 192, 640, 1152, 2176, 4224], [15, 120, 145, 162, 388, 136, 192, 640, 1152, 2176, 4224], [15, 120, 145, 386, 648, 132, 160, 192, 1152, 2176, 4224], [15, 120, 145, 386, 672, 132, 136, 192, 1152, 2176, 4224], [15, 120, 145, 386, 644, 136, 160, 192, 1152, 2176, 4224], [15, 120, 145, 162, 896, 132, 136, 192, 1152, 2176, 4224], [15, 120, 145, 896, 1160, 130, 132, 160, 192, 2176, 4224], [15, 120, 145, 896, 1154, 132, 136, 160, 192, 2176, 4224]] : List (List Nat)).contains = true := by decide +kernel
    intro m hm
    have H := List.contains_iff_mem.mp (List.all_eq_true.mp sub m hm)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at H
    rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s48.proof4
    · exact s0.proof21
    · exact s44.proof12
    · exact s44.proof13
    · exact s44.proof14
    · exact s44.proof15
    · exact s44.proof16
    · exact s0.proof22
    · exact s48.proof5
    · exact s48.proof6
theorem cover50 (s0 : Set0) (s44 : Set44) (s48 : Set48) (s50 : Set50) : Through 50 := by
  intro Q sz cap lin cov lines two
  apply through_50_boundary sz cap lin cov lines two s0.proof0
  · have sub : (remaining36).all ([[15, 120, 6272, 1664, 448, 164, 129, 130, 136, 144], [15, 120, 6272, 1664, 392, 196, 129, 130, 144, 160], [15, 120, 6272, 1664, 196, 162, 129, 136, 144, 384], [15, 120, 6272, 1156, 642, 385, 136, 144, 160, 192], [15, 120, 6272, 1156, 642, 392, 129, 144, 160, 192], [15, 120, 6272, 1156, 642, 193, 136, 144, 160, 384], [15, 120, 6272, 1156, 704, 416, 129, 130, 136, 144], [15, 120, 6272, 1156, 704, 392, 129, 130, 144, 160], [15, 120, 6272, 1156, 704, 162, 129, 136, 144, 384], [15, 120, 6272, 1156, 648, 194, 129, 144, 160, 384], [15, 120, 6272, 1156, 194, 161, 136, 144, 384, 640], [15, 120, 6272, 1160, 196, 162, 129, 144, 384, 640], [15, 120, 6272, 196, 162, 145, 136, 384, 640, 1152], [15, 120, 4228, 2178, 1153, 648, 144, 160, 192, 384], [15, 120, 4228, 2178, 1216, 672, 129, 136, 144, 384], [15, 120, 4228, 2178, 1216, 161, 136, 144, 384, 640], [15, 120, 4228, 2178, 1160, 193, 144, 160, 384, 640], [15, 120, 4228, 2240, 1184, 656, 129, 130, 136, 384], [15, 120, 4228, 2240, 1184, 648, 129, 130, 144, 384], [15, 120, 4228, 2240, 1160, 162, 129, 144, 384, 640], [15, 120, 4228, 2240, 162, 145, 136, 384, 640, 1152], [15, 120, 4228, 2184, 194, 161, 144, 384, 640, 1152], [15, 120, 4232, 196, 162, 145, 384, 640, 1152, 2176], [15, 120, 6272, 1664, 392, 196, 162, 129, 144], [15, 120, 6272, 1156, 642, 448, 161, 136, 144], [15, 120, 6272, 1156, 704, 392, 162, 129, 144], [15, 120, 6272, 1156, 704, 162, 145, 136, 384], [15, 120, 6272, 1156, 648, 194, 161, 144, 384], [15, 120, 6272, 1216, 672, 392, 148, 129, 130], [15, 120, 4228, 2178, 1153, 704, 416, 136, 144], [15, 120, 4228, 2178, 1153, 704, 392, 144, 160], [15, 120, 4228, 2178, 1216, 672, 392, 129, 144], [15, 120, 4228, 2178, 1216, 672, 145, 136, 384], [15, 120, 4228, 2240, 1184, 648, 146, 129, 384], [15, 120, 4228, 2240, 1160, 162, 145, 384, 640], [15, 120, 4228, 2178, 1216, 672, 392, 145]] : List (List Nat)).contains = true := by decide +kernel
    intro m hm
    have H := List.contains_iff_mem.mp (List.all_eq_true.mp sub m hm)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at H
    rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s44.proof0
    · exact s44.proof1
    · exact s0.proof1
    · exact s48.proof0
    · exact s48.proof1
    · exact s44.proof2
    · exact s48.proof2
    · exact s48.proof3
    · exact s44.proof3
    · exact s44.proof4
    · exact s0.proof2
    · exact s0.proof3
    · exact s0.proof4
    · exact s44.proof5
    · exact s44.proof6
    · exact s44.proof7
    · exact s44.proof8
    · exact s44.proof9
    · exact s44.proof10
    · exact s44.proof11
    · exact s0.proof5
    · exact s0.proof6
    · exact s0.proof7
    · exact s0.proof8
    · exact s0.proof9
    · exact s0.proof10
    · exact s0.proof11
    · exact s0.proof12
    · exact s0.proof13
    · exact s0.proof14
    · exact s0.proof15
    · exact s0.proof16
    · exact s0.proof17
    · exact s0.proof18
    · exact s0.proof19
    · exact s0.proof20
  · have sub : (Fifty.boundaryTargets).all ([[15, 120, 145, 162, 132, 136, 192, 384, 640, 1152, 2176, 4224], [15, 120, 145, 162, 196, 136, 384, 640, 1152, 2176, 4224], [15, 120, 145, 162, 392, 132, 192, 640, 1152, 2176, 4224], [15, 120, 145, 162, 388, 136, 192, 640, 1152, 2176, 4224], [15, 120, 145, 386, 648, 132, 160, 192, 1152, 2176, 4224], [15, 120, 145, 386, 672, 132, 136, 192, 1152, 2176, 4224], [15, 120, 385, 656, 1160, 130, 132, 160, 192, 2176, 4224], [15, 120, 145, 386, 644, 136, 160, 192, 1152, 2176, 4224], [15, 120, 385, 642, 1160, 132, 144, 160, 192, 2176, 4224], [15, 120, 385, 642, 1168, 132, 136, 160, 192, 2176, 4224], [15, 120, 385, 642, 1156, 136, 144, 160, 192, 2176, 4224], [15, 120, 145, 162, 896, 132, 136, 192, 1152, 2176, 4224], [15, 120, 145, 896, 1160, 130, 132, 160, 192, 2176, 4224], [15, 120, 145, 896, 1154, 132, 136, 160, 192, 2176, 4224], [15, 120, 145, 896, 3200, 130, 132, 136, 160, 192, 4224]] : List (List Nat)).contains = true := by decide +kernel
    intro m hm
    have H := List.contains_iff_mem.mp (List.all_eq_true.mp sub m hm)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at H
    rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s48.proof4
    · exact s0.proof21
    · exact s44.proof12
    · exact s44.proof13
    · exact s44.proof14
    · exact s44.proof15
    · exact s50.proof0
    · exact s44.proof16
    · exact s50.proof1
    · exact s50.proof2
    · exact s50.proof3
    · exact s0.proof22
    · exact s48.proof5
    · exact s48.proof6
    · exact s50.proof4
theorem cover52 (s0 : Set0) (s44 : Set44) (s48 : Set48) (s50 : Set50) (s52 : Set52) : Through 52 := by
  intro Q sz cap lin cov lines two
  apply through_52_cycles sz cap lin cov lines two s0.proof0
  · have sub : (remaining36).all ([[15, 120, 6272, 1664, 448, 164, 129, 130, 136, 144], [15, 120, 6272, 1664, 392, 196, 129, 130, 144, 160], [15, 120, 6272, 1664, 196, 162, 129, 136, 144, 384], [15, 120, 6272, 1156, 642, 385, 136, 144, 160, 192], [15, 120, 6272, 1156, 642, 392, 129, 144, 160, 192], [15, 120, 6272, 1156, 642, 193, 136, 144, 160, 384], [15, 120, 6272, 1156, 704, 416, 129, 130, 136, 144], [15, 120, 6272, 1156, 704, 392, 129, 130, 144, 160], [15, 120, 6272, 1156, 704, 162, 129, 136, 144, 384], [15, 120, 6272, 1156, 648, 194, 129, 144, 160, 384], [15, 120, 6272, 1156, 194, 161, 136, 144, 384, 640], [15, 120, 6272, 1160, 196, 162, 129, 144, 384, 640], [15, 120, 6272, 196, 162, 145, 136, 384, 640, 1152], [15, 120, 4228, 2178, 1153, 648, 144, 160, 192, 384], [15, 120, 4228, 2178, 1216, 672, 129, 136, 144, 384], [15, 120, 4228, 2178, 1216, 161, 136, 144, 384, 640], [15, 120, 4228, 2178, 1160, 193, 144, 160, 384, 640], [15, 120, 4228, 2240, 1184, 656, 129, 130, 136, 384], [15, 120, 4228, 2240, 1184, 648, 129, 130, 144, 384], [15, 120, 4228, 2240, 1160, 162, 129, 144, 384, 640], [15, 120, 4228, 2240, 162, 145, 136, 384, 640, 1152], [15, 120, 4228, 2184, 194, 161, 144, 384, 640, 1152], [15, 120, 4232, 196, 162, 145, 384, 640, 1152, 2176], [15, 120, 6272, 1664, 392, 196, 162, 129, 144], [15, 120, 6272, 1156, 642, 448, 161, 136, 144], [15, 120, 6272, 1156, 704, 392, 162, 129, 144], [15, 120, 6272, 1156, 704, 162, 145, 136, 384], [15, 120, 6272, 1156, 648, 194, 161, 144, 384], [15, 120, 6272, 1216, 672, 392, 148, 129, 130], [15, 120, 4228, 2178, 1153, 704, 416, 136, 144], [15, 120, 4228, 2178, 1153, 704, 392, 144, 160], [15, 120, 4228, 2178, 1216, 672, 392, 129, 144], [15, 120, 4228, 2178, 1216, 672, 145, 136, 384], [15, 120, 4228, 2240, 1184, 648, 146, 129, 384], [15, 120, 4228, 2240, 1160, 162, 145, 384, 640], [15, 120, 4228, 2178, 1216, 672, 392, 145]] : List (List Nat)).contains = true := by decide +kernel
    intro m hm
    have H := List.contains_iff_mem.mp (List.all_eq_true.mp sub m hm)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at H
    rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s44.proof0
    · exact s44.proof1
    · exact s0.proof1
    · exact s48.proof0
    · exact s48.proof1
    · exact s44.proof2
    · exact s48.proof2
    · exact s48.proof3
    · exact s44.proof3
    · exact s44.proof4
    · exact s0.proof2
    · exact s0.proof3
    · exact s0.proof4
    · exact s44.proof5
    · exact s44.proof6
    · exact s44.proof7
    · exact s44.proof8
    · exact s44.proof9
    · exact s44.proof10
    · exact s44.proof11
    · exact s0.proof5
    · exact s0.proof6
    · exact s0.proof7
    · exact s0.proof8
    · exact s0.proof9
    · exact s0.proof10
    · exact s0.proof11
    · exact s0.proof12
    · exact s0.proof13
    · exact s0.proof14
    · exact s0.proof15
    · exact s0.proof16
    · exact s0.proof17
    · exact s0.proof18
    · exact s0.proof19
    · exact s0.proof20
  · have sub : (Balanced.low 9).all ([[15, 120, 145, 162, 132, 136, 192, 384, 640, 1152, 2176, 4224], [15, 120, 145, 162, 196, 136, 384, 640, 1152, 2176, 4224], [15, 120, 145, 392, 130, 132, 160, 192, 640, 1152, 2176, 4224], [15, 120, 145, 162, 392, 132, 192, 640, 1152, 2176, 4224], [15, 120, 145, 386, 132, 136, 160, 192, 640, 1152, 2176, 4224], [15, 120, 145, 162, 388, 136, 192, 640, 1152, 2176, 4224], [15, 120, 145, 386, 648, 132, 160, 192, 1152, 2176, 4224], [15, 120, 145, 386, 672, 132, 136, 192, 1152, 2176, 4224], [15, 120, 385, 656, 1160, 130, 132, 160, 192, 2176, 4224], [15, 120, 145, 386, 644, 136, 160, 192, 1152, 2176, 4224], [15, 120, 385, 642, 1160, 132, 144, 160, 192, 2176, 4224], [15, 120, 385, 642, 1168, 132, 136, 160, 192, 2176, 4224], [15, 120, 385, 642, 1156, 136, 144, 160, 192, 2176, 4224], [15, 120, 145, 162, 896, 132, 136, 192, 1152, 2176, 4224], [15, 120, 145, 896, 1160, 130, 132, 160, 192, 2176, 4224], [15, 120, 145, 896, 1154, 132, 136, 160, 192, 2176, 4224], [15, 120, 145, 896, 3200, 130, 132, 136, 160, 192, 4224]] : List (List Nat)).contains = true := by decide +kernel
    intro m hm
    have H := List.contains_iff_mem.mp (List.all_eq_true.mp sub m hm)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at H
    rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s48.proof4
    · exact s0.proof21
    · exact s52.proof0
    · exact s44.proof12
    · exact s52.proof1
    · exact s44.proof13
    · exact s44.proof14
    · exact s44.proof15
    · exact s50.proof0
    · exact s44.proof16
    · exact s50.proof1
    · exact s50.proof2
    · exact s50.proof3
    · exact s0.proof22
    · exact s48.proof5
    · exact s48.proof6
    · exact s50.proof4
theorem cover54 (s0 : Set0) (s44 : Set44) (s48 : Set48) (s50 : Set50) (s52 : Set52) (s54 : Set54) : Through 54 := by
  intro Q sz cap lin cov lines two
  apply through_54_pasch sz cap lin cov lines two s0.proof0
  · have sub : (remaining36).all ([[15, 120, 6272, 1664, 448, 164, 129, 130, 136, 144], [15, 120, 6272, 1664, 392, 196, 129, 130, 144, 160], [15, 120, 6272, 1664, 196, 162, 129, 136, 144, 384], [15, 120, 6272, 1156, 642, 385, 136, 144, 160, 192], [15, 120, 6272, 1156, 642, 392, 129, 144, 160, 192], [15, 120, 6272, 1156, 642, 193, 136, 144, 160, 384], [15, 120, 6272, 1156, 704, 416, 129, 130, 136, 144], [15, 120, 6272, 1156, 704, 392, 129, 130, 144, 160], [15, 120, 6272, 1156, 704, 162, 129, 136, 144, 384], [15, 120, 6272, 1156, 648, 194, 129, 144, 160, 384], [15, 120, 6272, 1156, 194, 161, 136, 144, 384, 640], [15, 120, 6272, 1160, 196, 162, 129, 144, 384, 640], [15, 120, 6272, 196, 162, 145, 136, 384, 640, 1152], [15, 120, 4228, 2178, 1153, 648, 144, 160, 192, 384], [15, 120, 4228, 2178, 1216, 672, 129, 136, 144, 384], [15, 120, 4228, 2178, 1216, 161, 136, 144, 384, 640], [15, 120, 4228, 2178, 1160, 193, 144, 160, 384, 640], [15, 120, 4228, 2240, 1184, 656, 129, 130, 136, 384], [15, 120, 4228, 2240, 1184, 648, 129, 130, 144, 384], [15, 120, 4228, 2240, 1160, 162, 129, 144, 384, 640], [15, 120, 4228, 2240, 162, 145, 136, 384, 640, 1152], [15, 120, 4228, 2184, 194, 161, 144, 384, 640, 1152], [15, 120, 4232, 196, 162, 145, 384, 640, 1152, 2176], [15, 120, 6272, 1664, 392, 196, 162, 129, 144], [15, 120, 6272, 1156, 642, 448, 161, 136, 144], [15, 120, 6272, 1156, 704, 392, 162, 129, 144], [15, 120, 6272, 1156, 704, 162, 145, 136, 384], [15, 120, 6272, 1156, 648, 194, 161, 144, 384], [15, 120, 6272, 1216, 672, 392, 148, 129, 130], [15, 120, 4228, 2178, 1153, 704, 416, 136, 144], [15, 120, 4228, 2178, 1153, 704, 392, 144, 160], [15, 120, 4228, 2178, 1216, 672, 392, 129, 144], [15, 120, 4228, 2178, 1216, 672, 145, 136, 384], [15, 120, 4228, 2240, 1184, 648, 146, 129, 384], [15, 120, 4228, 2240, 1160, 162, 145, 384, 640], [15, 120, 4228, 2178, 1216, 672, 392, 145]] : List (List Nat)).contains = true := by decide +kernel
    intro m hm
    have H := List.contains_iff_mem.mp (List.all_eq_true.mp sub m hm)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at H
    rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s44.proof0
    · exact s44.proof1
    · exact s0.proof1
    · exact s48.proof0
    · exact s48.proof1
    · exact s44.proof2
    · exact s48.proof2
    · exact s48.proof3
    · exact s44.proof3
    · exact s44.proof4
    · exact s0.proof2
    · exact s0.proof3
    · exact s0.proof4
    · exact s44.proof5
    · exact s44.proof6
    · exact s44.proof7
    · exact s44.proof8
    · exact s44.proof9
    · exact s44.proof10
    · exact s44.proof11
    · exact s0.proof5
    · exact s0.proof6
    · exact s0.proof7
    · exact s0.proof8
    · exact s0.proof9
    · exact s0.proof10
    · exact s0.proof11
    · exact s0.proof12
    · exact s0.proof13
    · exact s0.proof14
    · exact s0.proof15
    · exact s0.proof16
    · exact s0.proof17
    · exact s0.proof18
    · exact s0.proof19
    · exact s0.proof20
  · have sub : (Balanced.low 8).all ([[15, 120, 145, 162, 132, 136, 192, 384, 640, 1152, 2176, 4224], [15, 120, 145, 162, 196, 136, 384, 640, 1152, 2176, 4224], [15, 120, 145, 392, 130, 132, 160, 192, 640, 1152, 2176, 4224], [15, 120, 145, 162, 392, 132, 192, 640, 1152, 2176, 4224], [15, 120, 145, 386, 132, 136, 160, 192, 640, 1152, 2176, 4224], [15, 120, 145, 162, 388, 136, 192, 640, 1152, 2176, 4224], [15, 120, 145, 386, 648, 132, 160, 192, 1152, 2176, 4224], [15, 120, 145, 386, 672, 132, 136, 192, 1152, 2176, 4224], [15, 120, 385, 656, 1160, 130, 132, 160, 192, 2176, 4224], [15, 120, 145, 386, 644, 136, 160, 192, 1152, 2176, 4224], [15, 120, 385, 642, 1160, 132, 144, 160, 192, 2176, 4224], [15, 120, 385, 642, 1168, 132, 136, 160, 192, 2176, 4224], [15, 120, 385, 642, 1156, 136, 144, 160, 192, 2176, 4224], [15, 120, 145, 896, 130, 132, 136, 160, 192, 1152, 2176, 4224], [15, 120, 145, 162, 896, 132, 136, 192, 1152, 2176, 4224], [15, 120, 145, 896, 1160, 130, 132, 160, 192, 2176, 4224], [15, 120, 145, 896, 1154, 132, 136, 160, 192, 2176, 4224], [15, 120, 896, 1153, 2184, 130, 132, 144, 160, 192, 4224], [15, 120, 896, 1153, 2192, 130, 132, 136, 160, 192, 4224], [15, 120, 896, 1153, 2178, 132, 136, 144, 160, 192, 4224], [15, 120, 145, 896, 3200, 130, 132, 136, 160, 192, 4224]] : List (List Nat)).contains = true := by decide +kernel
    intro m hm
    have H := List.contains_iff_mem.mp (List.all_eq_true.mp sub m hm)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at H
    rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s48.proof4
    · exact s0.proof21
    · exact s52.proof0
    · exact s44.proof12
    · exact s52.proof1
    · exact s44.proof13
    · exact s44.proof14
    · exact s44.proof15
    · exact s50.proof0
    · exact s44.proof16
    · exact s50.proof1
    · exact s50.proof2
    · exact s50.proof3
    · exact s54.proof0
    · exact s0.proof22
    · exact s48.proof5
    · exact s48.proof6
    · exact s54.proof1
    · exact s54.proof2
    · exact s54.proof3
    · exact s50.proof4
theorem cover56 (s0 : Set0) (s44 : Set44) (s48 : Set48) (s50 : Set50) (s52 : Set52) (s54 : Set54) (s56 : Set56) : Through 56 := by
  intro Q sz cap lin cov lines two
  apply through_56_boundary sz cap lin cov lines two s0.proof0
  · have sub : (remaining36).all ([[15, 120, 6272, 1664, 448, 164, 129, 130, 136, 144], [15, 120, 6272, 1664, 392, 196, 129, 130, 144, 160], [15, 120, 6272, 1664, 196, 162, 129, 136, 144, 384], [15, 120, 6272, 1156, 642, 385, 136, 144, 160, 192], [15, 120, 6272, 1156, 642, 392, 129, 144, 160, 192], [15, 120, 6272, 1156, 642, 193, 136, 144, 160, 384], [15, 120, 6272, 1156, 704, 416, 129, 130, 136, 144], [15, 120, 6272, 1156, 704, 392, 129, 130, 144, 160], [15, 120, 6272, 1156, 704, 162, 129, 136, 144, 384], [15, 120, 6272, 1156, 648, 194, 129, 144, 160, 384], [15, 120, 6272, 1156, 194, 161, 136, 144, 384, 640], [15, 120, 6272, 1160, 196, 162, 129, 144, 384, 640], [15, 120, 6272, 196, 162, 145, 136, 384, 640, 1152], [15, 120, 4228, 2178, 1153, 648, 144, 160, 192, 384], [15, 120, 4228, 2178, 1216, 672, 129, 136, 144, 384], [15, 120, 4228, 2178, 1216, 161, 136, 144, 384, 640], [15, 120, 4228, 2178, 1160, 193, 144, 160, 384, 640], [15, 120, 4228, 2240, 1184, 656, 129, 130, 136, 384], [15, 120, 4228, 2240, 1184, 648, 129, 130, 144, 384], [15, 120, 4228, 2240, 1160, 162, 129, 144, 384, 640], [15, 120, 4228, 2240, 162, 145, 136, 384, 640, 1152], [15, 120, 4228, 2184, 194, 161, 144, 384, 640, 1152], [15, 120, 4232, 196, 162, 145, 384, 640, 1152, 2176], [15, 120, 6272, 1664, 392, 196, 162, 129, 144], [15, 120, 6272, 1156, 642, 448, 161, 136, 144], [15, 120, 6272, 1156, 704, 392, 162, 129, 144], [15, 120, 6272, 1156, 704, 162, 145, 136, 384], [15, 120, 6272, 1156, 648, 194, 161, 144, 384], [15, 120, 6272, 1216, 672, 392, 148, 129, 130], [15, 120, 4228, 2178, 1153, 704, 416, 136, 144], [15, 120, 4228, 2178, 1153, 704, 392, 144, 160], [15, 120, 4228, 2178, 1216, 672, 392, 129, 144], [15, 120, 4228, 2178, 1216, 672, 145, 136, 384], [15, 120, 4228, 2240, 1184, 648, 146, 129, 384], [15, 120, 4228, 2240, 1160, 162, 145, 384, 640], [15, 120, 4228, 2178, 1216, 672, 392, 145]] : List (List Nat)).contains = true := by decide +kernel
    intro m hm
    have H := List.contains_iff_mem.mp (List.all_eq_true.mp sub m hm)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at H
    rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s44.proof0
    · exact s44.proof1
    · exact s0.proof1
    · exact s48.proof0
    · exact s48.proof1
    · exact s44.proof2
    · exact s48.proof2
    · exact s48.proof3
    · exact s44.proof3
    · exact s44.proof4
    · exact s0.proof2
    · exact s0.proof3
    · exact s0.proof4
    · exact s44.proof5
    · exact s44.proof6
    · exact s44.proof7
    · exact s44.proof8
    · exact s44.proof9
    · exact s44.proof10
    · exact s44.proof11
    · exact s0.proof5
    · exact s0.proof6
    · exact s0.proof7
    · exact s0.proof8
    · exact s0.proof9
    · exact s0.proof10
    · exact s0.proof11
    · exact s0.proof12
    · exact s0.proof13
    · exact s0.proof14
    · exact s0.proof15
    · exact s0.proof16
    · exact s0.proof17
    · exact s0.proof18
    · exact s0.proof19
    · exact s0.proof20
  · have sub : (Sparse.boundaryTargets).all ([[15, 120, 145, 162, 132, 136, 192, 384, 640, 1152, 2176, 4224], [15, 120, 145, 162, 196, 136, 384, 640, 1152, 2176, 4224], [15, 120, 145, 392, 130, 132, 160, 192, 640, 1152, 2176, 4224], [15, 120, 145, 162, 392, 132, 192, 640, 1152, 2176, 4224], [15, 120, 145, 386, 132, 136, 160, 192, 640, 1152, 2176, 4224], [15, 120, 145, 162, 388, 136, 192, 640, 1152, 2176, 4224], [15, 120, 385, 648, 130, 132, 144, 160, 192, 1152, 2176, 4224], [15, 120, 145, 386, 648, 132, 160, 192, 1152, 2176, 4224], [15, 120, 385, 656, 130, 132, 136, 160, 192, 1152, 2176, 4224], [15, 120, 145, 386, 672, 132, 136, 192, 1152, 2176, 4224], [15, 120, 385, 656, 1160, 130, 132, 160, 192, 2176, 4224], [15, 120, 385, 642, 132, 136, 144, 160, 192, 1152, 2176, 4224], [15, 120, 145, 386, 644, 136, 160, 192, 1152, 2176, 4224], [15, 120, 385, 642, 1160, 132, 144, 160, 192, 2176, 4224], [15, 120, 385, 642, 1168, 132, 136, 160, 192, 2176, 4224], [15, 120, 385, 642, 1156, 136, 144, 160, 192, 2176, 4224], [15, 120, 145, 896, 130, 132, 136, 160, 192, 1152, 2176, 4224], [15, 120, 145, 162, 896, 132, 136, 192, 1152, 2176, 4224], [15, 120, 145, 896, 1160, 130, 132, 160, 192, 2176, 4224], [15, 120, 145, 896, 1154, 132, 136, 160, 192, 2176, 4224], [15, 120, 896, 1153, 2184, 130, 132, 144, 160, 192, 4224], [15, 120, 896, 1153, 2192, 130, 132, 136, 160, 192, 4224], [15, 120, 896, 1153, 2178, 132, 136, 144, 160, 192, 4224], [15, 120, 145, 896, 3200, 130, 132, 136, 160, 192, 4224], [15, 120, 896, 3200, 4232, 129, 130, 132, 144, 160, 192], [15, 120, 896, 3200, 4225, 130, 132, 136, 144, 160, 192]] : List (List Nat)).contains = true := by decide +kernel
    intro m hm
    have H := List.contains_iff_mem.mp (List.all_eq_true.mp sub m hm)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at H
    rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s48.proof4
    · exact s0.proof21
    · exact s52.proof0
    · exact s44.proof12
    · exact s52.proof1
    · exact s44.proof13
    · exact s56.proof0
    · exact s44.proof14
    · exact s56.proof1
    · exact s44.proof15
    · exact s50.proof0
    · exact s56.proof2
    · exact s44.proof16
    · exact s50.proof1
    · exact s50.proof2
    · exact s50.proof3
    · exact s54.proof0
    · exact s0.proof22
    · exact s48.proof5
    · exact s48.proof6
    · exact s54.proof1
    · exact s54.proof2
    · exact s54.proof3
    · exact s50.proof4
    · exact s56.proof3
    · exact s56.proof4
end EFLTwoQuadTypes.Batch
