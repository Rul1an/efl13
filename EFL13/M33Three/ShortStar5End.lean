module
public import EFL13.M33Three.ShortPhysical
public import EFL13.M33Three.SevenAll
public import EFL13.M33Three.Pivot64End
public import EFL13.M33Three.ShortStar5K00
public import EFL13.M33Three.ShortStar5K01
public import EFL13.M33Three.ShortStar5K02
public import EFL13.M33Three.ShortStar5K03
public import EFL13.M33Three.ShortStar5K04
public import EFL13.M33Three.ShortStar5K05
public import EFL13.M33Three.ShortStar5K06
public import EFL13.M33Three.ShortStar5K07
public import EFL13.M33Three.ShortStar5K08
public import EFL13.M33Three.ShortStar5K09
public import EFL13.M33Three.ShortStar5K10
public import EFL13.M33Three.ShortStar5K11
public import EFL13.M33Three.ShortStar5K12
public import EFL13.M33Three.ShortStar5K13
public import EFL13.M33Three.ShortStar5K14
public import EFL13.M33Three.ShortStar5K15
public import EFL13.M33Three.ShortStar5K16
public import EFL13.M33Three.ShortStar5K17
public import EFL13.M33Three.ShortStar5K18
@[expose] public section
namespace EFL13M33Three.Seven.Short5
open EFL13Geometry EFL13Completion Outside Outside.Regular
theorem paint : ∀ s ∈ layer5, Solves s := by
  intro s hs
  simp only [layer5,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Short5K0.colour
  · exact Short5K1.colour
  · exact Short5K2.colour
  · exact Short5K3.colour
  · exact Short5K4.colour
  · exact Short5K5.colour
  · exact Short5K6.colour
  · exact Short5K7.colour
  · exact Short5K8.colour
  · exact Short5K9.colour
  · exact Short5K10.colour
  · exact Short5K11.colour
  · exact Short5K12.colour
  · exact Short5K13.colour
  · exact Short5K14.colour
  · exact Short5K15.colour
  · exact Short5K16.colour
  · exact Short5K17.colour
  · exact Short5K18.colour
theorem colour {Q : Family} (lin : Linear Q) (t : count Q 3 = 11)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a : Fin 13} (da : degree Q a = 6) : Colorable Q := by
  by_contra no
  have other := fun x (ne : a ≠ x) => RealPivot.others lin (by omega) (by omega) sz cap no da ne
  exact no (physicalAny (g:=5) lin t sz cap da other norm5 paint)
end EFL13M33Three.Seven.Short5
