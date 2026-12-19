module
public import EFL13.M33Three.ReciprocalTwoBatchWide17
public import EFL13.M33Three.ReciprocalStage3
public import EFL13.M33Three.ReciprocalTwoBatchSix544X0
public import EFL13.M33Three.ReciprocalTwoBatchSix544X1
public import EFL13.M33Three.ReciprocalTwoBatchSix544X2
public import EFL13.M33Three.ReciprocalTwoBatchSix544X3
public import EFL13.M33Three.ReciprocalTwoBatchSix544X4
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
open EFL13Geometry EFL13Completion Finset Outside NineSplit
theorem panelLow544 : SepPanel lev3 4 3 3 := by
  intro r m
  simp only [lev3,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl
  · exact Six544X0.solved
  · exact Six544X1.solved
  · exact Six544X2.solved
  · exact Six544X3.solved
  · exact Six544X4.solved

theorem low544 {Q : Family} {T : Line} {a b c : Fin 13}
    (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (da : 5 ≤ degree Q a) (db : degree Q b = 4) (dc : degree Q c = 4)
    (hs : (Outside.away Q T).card = 3) : Colorable Q := by
  have sa := (rowLaw60 q h.mem (show a ∈ T by simp [h.shape])).2
  have sb := (rowLaw60 q h.mem (show b ∈ T by simp [h.shape])).2
  have sc := (rowLaw60 q h.mem (show c ∈ T by simp [h.shape])).2
  exact finishSep q cap h da (by omega) (by omega) stage3 panelLow544 hs (by omega) (by omega)
end EFL13M33Three.QuadNine.Walk10
