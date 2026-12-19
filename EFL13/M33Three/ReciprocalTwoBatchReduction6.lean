module
public import EFL13.M33Three.ReciprocalReserveBoth
public import EFL13.M33Three.ReciprocalTwoBatch5End
public import EFL13.M33Three.ReciprocalTwoBatch6End
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset
structure SharedFour : Prop where
  p433 : Panel lev7 4 3 3
  p443 : Panel lev6 4 4 3
  p444 : Panel lev5 4 4 4
  p544 : Panel lev4 5 4 4

theorem reduceFour (p : SharedFour) : SharedPanels :=
  ⟨p.p433,p.p443,panelTwo6,panelTwo5,p.p444,p.p544⟩

theorem rowsSharedFour {Q : Family} (p : SharedFour) (lin : Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 5)
    (row : (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈
      [(40,21,19,0,0),(42,24,18,0,0)]) : Colorable Q :=
  rowsShared (reduceFour p) lin sz cap row
end EFL13M33Three.QuadNine.Walk10
