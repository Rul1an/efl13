module
public import EFL13.M33Three.SixStarStep
public import EFL13.M33Three.SixStarCheck0_0
public import EFL13.M33Three.SixStarCheck1_0
public import EFL13.M33Three.SixStarCheck2_0
public import EFL13.M33Three.SixStarCheck3_0
public import EFL13.M33Three.SixStarCheck3_1
public import EFL13.M33Three.SixStarCheck3_2
public import EFL13.M33Three.SixStarCheck3_3
public import EFL13.M33Three.SixStarCheck4_0
public import EFL13.M33Three.SixStarCheck4_1
public import EFL13.M33Three.SixStarCheck4_2
public import EFL13.M33Three.SixStarCheck4_3
public import EFL13.M33Three.SixStarCheck4_4
public import EFL13.M33Three.SixStarCheck4_5
public import EFL13.M33Three.SixStarCheck4_6
public import EFL13.M33Three.SixStarCheck4_7
public import EFL13.M33Three.SixStarCheck4_8
public import EFL13.M33Three.SixStarCheck4_9
public import EFL13.M33Three.SixStarCheck4_10
public import EFL13.M33Three.SixStarCheck4_11
public import EFL13.M33Three.SixStarCheck4_12
public import EFL13.M33Three.SixStarCheck4_13
public import EFL13.M33Three.SixStarCheck4_14
public import EFL13.M33Three.SixStarCheck4_15
@[expose] public section
namespace SixTripleStar
open EFLOuter
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFL13Geometry EFL13Completion
theorem c0 : t0.all (parentOK t1 3) = true := h0_0
theorem c1 : t1.all (parentOK t2 3) = true := h1_0
theorem c2 : t2.all (parentOK t3 3) = true := h2_0
theorem c3 : t3.all (parentOK t4 3) = true := by
  simp only [t3,Tab.all,h3_0,h3_1,h3_2,h3_3,Bool.and_self]
theorem c4 : t4.all finalOK = true := by
  simp only [t4,Tab.all,h4_0,h4_1,h4_2,h4_3,h4_4,h4_5,h4_6,h4_7,h4_8,h4_9,h4_10,h4_11,h4_12,h4_13,h4_14,h4_15,Bool.and_self]
theorem placed_six {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cnt : ∀ k, 3 ≤ k → count Q k = lens.count k)
    (start : Placed Q lens 6 226717406910180155924487) : Colorable Q := from_checks c0 c1 c2 c3 c4 sz lin cnt start
end SixTripleStar
