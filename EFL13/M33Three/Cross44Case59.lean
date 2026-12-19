module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData59
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case59
set_option maxHeartbeats 0
set_option maxRecDepth 16384
crossRows 59 381 326 47 8209 10273 12353 14465 16641 18945 20490 22562 24642 26754 28930 31234 32780 34836 36932 39044 41220 43524 45080 47144 49224 51336 53512 55816 57392 59472 61584 63760 66064 67680 69792 71968 74272 75968 78144 80448 84352 86656 90880
theorem accepted : matrix 326 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 326 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case59
