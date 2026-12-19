module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData41
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case41
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 41 360 321 47 8201 10273 12353 14465 16641 18945 20486 22562 24642 26754 28930 31234 32780 34836 36900 38980 41092 43268 45572 47128 49192 51272 53384 55560 57864 59440 61520 63632 65808 68112 71968 74272 78144 80448 84352 86656 90880
theorem accepted : matrix 321 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 321 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case41
