module
public import EFL13.M33Three.ShortPhysical
public import EFL13.M33Three.SevenAll
public import EFL13.M33Three.Pivot64End
public import EFL13.M33Three.ShortStar6K00
public import EFL13.M33Three.ShortStar6K01
public import EFL13.M33Three.ShortStar6K02
public import EFL13.M33Three.ShortStar6K03
public import EFL13.M33Three.ShortStar6K04
public import EFL13.M33Three.ShortStar6K05
public import EFL13.M33Three.ShortStar6K06
public import EFL13.M33Three.ShortStar6K07
public import EFL13.M33Three.ShortStar6K08
public import EFL13.M33Three.ShortStar6K09
public import EFL13.M33Three.ShortStar6K10
public import EFL13.M33Three.ShortStar6K11
public import EFL13.M33Three.ShortStar6K12
public import EFL13.M33Three.ShortStar6K13
public import EFL13.M33Three.ShortStar6K14
public import EFL13.M33Three.ShortStar6K15
public import EFL13.M33Three.ShortStar6K16
public import EFL13.M33Three.ShortStar6K17
public import EFL13.M33Three.ShortStar6K18
public import EFL13.M33Three.ShortStar6K19
public import EFL13.M33Three.ShortStar6K20
public import EFL13.M33Three.ShortStar6K21
public import EFL13.M33Three.ShortStar6K22
public import EFL13.M33Three.ShortStar6K23
public import EFL13.M33Three.ShortStar6K24
public import EFL13.M33Three.ShortStar6K25
public import EFL13.M33Three.ShortStar6K26
public import EFL13.M33Three.ShortStar6K27
public import EFL13.M33Three.ShortStar6K28
public import EFL13.M33Three.ShortStar6K29
public import EFL13.M33Three.ShortStar6K30
public import EFL13.M33Three.ShortStar6K31
public import EFL13.M33Three.ShortStar6K32
@[expose] public section
namespace EFL13M33Three.Seven.Short6
open EFL13Geometry EFL13Completion Outside Outside.Regular
theorem paint : ∀ s ∈ layer6, Solves s := by
  intro s hs
  simp only [layer6,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Short6K0.colour
  · exact Short6K1.colour
  · exact Short6K2.colour
  · exact Short6K3.colour
  · exact Short6K4.colour
  · exact Short6K5.colour
  · exact Short6K6.colour
  · exact Short6K7.colour
  · exact Short6K8.colour
  · exact Short6K9.colour
  · exact Short6K10.colour
  · exact Short6K11.colour
  · exact Short6K12.colour
  · exact Short6K13.colour
  · exact Short6K14.colour
  · exact Short6K15.colour
  · exact Short6K16.colour
  · exact Short6K17.colour
  · exact Short6K18.colour
  · exact Short6K19.colour
  · exact Short6K20.colour
  · exact Short6K21.colour
  · exact Short6K22.colour
  · exact Short6K23.colour
  · exact Short6K24.colour
  · exact Short6K25.colour
  · exact Short6K26.colour
  · exact Short6K27.colour
  · exact Short6K28.colour
  · exact Short6K29.colour
  · exact Short6K30.colour
  · exact Short6K31.colour
  · exact Short6K32.colour
theorem colour {Q : Family} (lin : Linear Q) (t : count Q 3 = 12)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a : Fin 13} (da : degree Q a = 6) : Colorable Q := by
  by_contra no
  have other := fun x (ne : a ≠ x) => RealPivot.others lin (by omega) (by omega) sz cap no da ne
  exact no (physicalAny (g:=6) lin t sz cap da other norm6 paint)
end EFL13M33Three.Seven.Short6
