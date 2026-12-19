module
public import EFL13.M33Three.SevenCut
public import EFL13.M33Three.SevenAll
public import EFL13.M33Three.SevenPhysical
public import EFL13.M33Three.SevenSolve
public import EFL13.M33Three.SevenPaint00
public import EFL13.M33Three.SevenPaint01
public import EFL13.M33Three.SevenPaint02
public import EFL13.M33Three.SevenPaint03
public import EFL13.M33Three.SevenPaint04
public import EFL13.M33Three.SevenPaint05
public import EFL13.M33Three.SevenPaint06
public import EFL13.M33Three.SevenPaint07
public import EFL13.M33Three.SevenPaint08
public import EFL13.M33Three.SevenPaint09
public import EFL13.M33Three.SevenPaint10
public import EFL13.M33Three.SevenPaint11
public import EFL13.M33Three.SevenPaint12
public import EFL13.M33Three.SevenPaint13
public import EFL13.M33Three.SevenPaint14
public import EFL13.M33Three.SevenPaint15
public import EFL13.M33Three.SevenPaint16
public import EFL13.M33Three.SevenPaint17
public import EFL13.M33Three.SevenPaint18
public import EFL13.M33Three.SevenPaint19
public import EFL13.M33Three.SevenPaint20
public import EFL13.M33Three.SevenPaint21
@[expose] public section
namespace EFL13M33Three.Seven
open EFL13Geometry EFL13Completion Outside Outside.Regular
theorem paint : ∀ s ∈ layer7, Solves s := by
  intro s hs
  simp only [layer7,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Case0.colour
  · exact Case1.colour
  · exact Case2.colour
  · exact Case3.colour
  · exact Case4.colour
  · exact Case5.colour
  · exact Case6.colour
  · exact Case7.colour
  · exact Case8.colour
  · exact Case9.colour
  · exact Case10.colour
  · exact Case11.colour
  · exact Case12.colour
  · exact Case13.colour
  · exact Case14.colour
  · exact Case15.colour
  · exact Case16.colour
  · exact Case17.colour
  · exact Case18.colour
  · exact Case19.colour
  · exact Case20.colour
  · exact Case21.colour
theorem exclude {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (no : ¬ Colorable Q) :
    ∀ a, degree Q a ≠ 6 := no_six norm7 paint lin t sz cap no
end EFL13M33Three.Seven
