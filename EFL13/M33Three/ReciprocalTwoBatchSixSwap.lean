module
public import EFL13.M33Three.ReciprocalTwoBatchSevenSwap
public import EFL13.M33Three.ReciprocalTwoBatchAgain433
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit

structure SixSwapPanels : Prop where
  y4 : Panel332 lev4
  y5 : Panel332 lev5
  y6 : Panel332 lev6
  w4 : Panel322 lev4
  w5 : Panel322 lev5
  w6 : Panel322 lev6

theorem sixSwap {Q : Family} (p : SixSwapPanels) (lin : Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 3)
    (lo : 14 ≤ count Q 3) (hi : count Q 3 ≤ 16) : Colorable Q :=
  sevenSwap ⟨again433,p.y4,p.y5,p.y6,p.w4,p.w5,p.w6⟩ lin sz cap lo hi

theorem swap46only {Q : Family}
    (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (z : count Q 3 = 16)
    (y4 : Panel332 lev4) (y5 : Panel332 lev5) (y6 : Panel332 lev6) : Colorable Q :=
  Swap46.six lin sz cap z again433 y4 y5 y6

end EFL13M33Three.QuadNine.Walk10
