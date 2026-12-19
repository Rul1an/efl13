module
public import EFL13.M33Three.ReciprocalTwoBatchDual553X0
public import EFL13.M33Three.ReciprocalTwoBatchDual553X1
public import EFL13.M33Three.ReciprocalTwoBatchDual553X2
public import EFL13.M33Three.ReciprocalTwoBatchDual553X3
public import EFL13.M33Three.ReciprocalTwoBatchDual553X4
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
open EFL13Geometry EFL13Completion Finset Outside NineSplit
theorem bank553 : ∀ r ∈ lev3, Wide.Entry 4 r := by
  intro r m
  simp only [lev3,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl
  · exact Dual553X0.proved
  · exact Dual553X1.proved
  · exact Dual553X2.proved
  · exact Dual553X3.proved
  · exact Dual553X4.proved

theorem low553 {Q : Family} {T : Line} {a b c : Fin 13}
    (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (da : degree Q a = 5) (db : degree Q b = 5) (dc : degree Q c = 3)
    (hs : (Outside.away Q T).card = 3) : Colorable Q :=
  Wide.solve stage3 bank553 q cap h da db dc (by decide) hs
end EFL13M33Three.QuadNine.Walk10
