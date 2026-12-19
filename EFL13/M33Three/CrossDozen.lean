module
public import EFL13.M33Three.Cross43Normal
public import EFL13.M33Three.Cross54Catalog
public import EFL13.M33Three.Cross3Tables
@[expose] public section
namespace EFL13M33Three.Cross.Norm
open EFL13Geometry EFL13Completion Grid
/-- Linear pair/triple families on thirteen points with exactly twelve triples. -/
theorem dozen {Q : Family} (lin : Linear Q) (lo : ∀ L ∈ Q, 2 ≤ L.card)
    (hi : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 12) : Colorable Q :=
  twelveFromTables Frame.support54 Frame.supplyDual Frame.supplyCore lin lo hi t
end EFL13M33Three.Cross.Norm
