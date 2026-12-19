module
public import EFL13.M33Three.TenTwoRows
public import EFL13.M33Three.TenTwoGrowth.D4N0
public import EFL13.M33Three.TenTwoGrowth.D4N1
public import EFL13.M33Three.TenTwoGrowth.D4N2
public import EFL13.M33Three.TenTwoGrowth.D4N3
public import EFL13.M33Three.TenTwoGrowth.D5N0
public import EFL13.M33Three.TenTwoGrowth.D5N1
public import EFL13.M33Three.TenTwoGrowth.D5N2
public import EFL13.M33Three.TenTwoGrowth.D5N3
public import EFL13.M33Three.TenTwoGrowth.D5N4
public import EFL13.M33Three.TenTwoGrowth.End4_4
public import EFL13.M33Three.TenTwoGrowth.End5_3
public import EFL13.M33Three.TenTwoGrowth.End5_4
public import EFL13.M33Three.TenTwoGrowth.End5_5

@[expose] public section
namespace EFL13M33Three.TenTwoGrowth
open EFL13Geometry EFL13Completion Outside TenTwo
private theorem tables : Tables := ⟨stepD4N0,stepD4N1,stepD4N2,stepD4N3,stepD5N0,stepD5N1,stepD5N2,stepD5N3,stepD5N4,coversEnd5_5,coversEnd5_4,coversEnd5_3,coversEnd4_4⟩

theorem ten_unlinked_colourable {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (apart : ¬ Linked Q 2) : Colorable Q :=
  ten_unlinked_from_two lin t sz cap apart (two_colourable tables lin t sz cap apart)
end EFL13M33Three.TenTwoGrowth
